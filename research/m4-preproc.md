# M4 preprocessing — specialization, boxing/uncurrying, binary ints

Date: 2026-07-19.
Scope: milestone M4 of the HOL4 Refute project — the three
preprocessing passes deliberately deferred from M3 (M3-D3,
PLAN_M3.md §2): (a) constant specialization, (b) boxing/uncurrying
(`fun_box`/`pair_box`), (c) binarization of nat/int (`binary_ints`,
`bits`) — followed end to end through preprocessing, translation,
scope enumeration, Kodkod emission, model reconstruction, theory
scaffolding, and config surface.

Method: full or targeted reads of the Isabelle2025-2 snapshots in
`.agent-files/source/` (`nitpick_preproc.ML`, `nitpick_hol.ML`,
`nitpick_nut.ML`, `nitpick_rep.ML`, `nitpick_scope.ML`,
`nitpick_kodkod.ML`, `nitpick_peephole.ML`, `nitpick_model.ML`,
`nitpick_mono.ML`, `nitpick.ML`, `nitpick_commands.ML`,
`nitpick_util.ML`, `kodkod.ML`, `Nitpick.thy`) and of the current
M3-complete implementation in `src/HolRefute/`. All line numbers are
exact against these snapshots. Baseline (treated as verified):
`research/m3-preproc.md` (cited as [m3-preproc]); this report
completes its M3-vs-M4 classification (§9 there) for passes A4, C1,
C2, C3.

## Contents

1. [Pipeline placement](#1-pipeline-placement)
2. [Specialization](#2-specialization)
3. [Boxing and uncurrying](#3-boxing-and-uncurrying)
4. [Binary integers](#4-binary-integers)
5. [Theory scaffolding (Nitpick.thy)](#5-theory-scaffolding-nitpickthy)
6. [Config surface](#6-config-surface)
7. [HOL4 port implications](#7-hol4-port-implications)
8. [Open design questions (owner-decision candidates)](#8-open-design-questions-owner-decision-candidates)
9. [Things not verified](#9-things-not-verified)

---

## 1. Pipeline placement

Recap of `preprocess_formulas` (nitpick_preproc.ML 1240–1289) with
the M4 passes highlighted. Stage A on the goal (1244–1249):

    neg_t |> unfold_defs_in_term |> close_form
          |> skolemize_term_and_more hol_ctxt 3
          |> specialize_consts_in_term hol_ctxt false 0      (* M4 *)
          |> axioms_for_term hol_ctxt assm_ts

Specialization is a **Stage A / Stage B** pass, not part of
`do_middle`: it runs once on the skolemized goal (1248, `def =
false`, `depth = 0`) and again on **every collected axiom** inside
`add_axiom` (900, at the axiom-recursion depth, after unfolding and
depth-`~1` skolemization at 894–895). The congruence axioms it
requires are appended to the returned `def_ts` at 1037, computed
from the `seen` accumulator of `axioms_for_term`. So the M4 change
to the M3 port is *inside* `axioms_for_term` and just before it —
the M3 pass order is otherwise untouched.

Decision points after axiom collection (1250–1257):

    val binarize =                                        (* §4.1 *)
      case binary_ints of
        SOME false => false
      | _ => forall (may_use_binary_ints false) nondef_ts andalso
             forall (may_use_binary_ints true) def_ts andalso
             (binary_ints = SOME true orelse
              exists should_use_binary_ints (nondef_ts @ def_ts))
    val box = exists (not_equal (SOME false) o snd) boxes  (* §3 *)

`boxes` always contains a leading global entry `(NONE, NONE)` under
the default `box = smart` (nitpick_commands.ML 226–228, 39–41;
`lookup_assigns` prepends `(NONE, converted-default)` and
`parse_bool_option` maps `"smart"` to `NONE`), so `box` is **true by
default** and false only under global `box = false` with no
per-type positive override.

The uncurry table is built from the **pre-`do_middle`** formulas
(1258–1260, only when `box`). `do_middle` (1261–1264):

    fun do_middle def =
      binarize ? binarize_nat_and_int_in_term
      #> box ? uncurry_term table
      #> box ? box_fun_and_pair_in_term hol_ctxt def

Order matters: binarization first (uncurrying/boxing then see `word`
types, and sel typing composes as `binarize ? binarize_type o
box_type InSel`, nitpick_hol.ML 930–932); uncurrying before boxing
(boxing is what gives the freshly created argument tuples their own
cardinality — `pair_box` in `InPair` position, §3.2).

Application order (1278–1285): `nondef_ts |> map (do_middle false)`;
`need_ts` built from the `needs` option via `unfold_defs_in_term #>
do_middle false` (1279–1283); then `nondef_ts |> map (do_tail
false)` and `def_ts |> map (do_middle true #> do_tail true)`. The
`def` flag matters to boxing only (equality orientation and
`Var`-in-def typing, §3.3); binarization and uncurrying ignore it.

The result tuple regains its sixth element: `(nondef_ts, def_ts,
need_ts, got_all_mono_user_axioms, no_poly_user_axioms, binarize)`
(1287–1288). The M3 port dropped `binarize` from the return
(`Refute_ModelFinder_Preproc.sml` 1350–1360 returns a 4-tuple;
PLAN_M3 §8) — M4 restores it and re-threads the flag to every
consumer listed in §4.3.

The two `do_tail` sub-cases that were dead in M3 come alive:
`destroy_pulled_out_constrs`'s `PairBox (fst ?v) (snd ?v) = ?v ⟿
True` case (418–422) and `find_bound_assign`'s FunBox-selector
recognition, which rewrites `sel0$FunBox (Bound j) = t` to
`Bound j = FunBox t` for the one-point rule (487–494).

## 2. Specialization

Purpose: defunctionalize — for a defined function constant applied
to arguments that are *static* across its own recursion and *cheap*
(ground or nearly so), mint a copy of the constant with those
arguments baked into its defining equations. The specialized copy
has lower arity and, crucially, no higher-order argument to
enumerate, which shrinks the Kodkod relation for it.

### 2.1 Gate and candidate filter

`specialize_consts_in_term hol_ctxt def depth t` (720–795) is the
identity unless the `specialize` option holds (default true,
nitpick_commands.ML 53) and `depth <= special_max_depth = 20`
(711–712, 723) — `depth` is the `axioms_for_term` recursion depth
(add_axiom 900 passes its own depth; goal call passes 0 at 1248), so
the cap prevents runaway specialize-axiom-of-specialized-constant
recursion; the separate `axioms_max_depth = 255` (881) still governs
axiom collection itself.

A candidate occurrence `Const (x as (s, T))` applied to `args`
(729–737) must satisfy, in order:

- not in `blacklist` — in a def, the constant currently being
  defined (`term_under_def t`, 727–728) is never specialized inside
  its own definition;
- `not (null args)`;
- not already specialized (`String.isPrefix special_prefix s`);
- `not (is_built_in_const x)`;
- `is_equational_fun hol_ctxt x` (simp/psimp/inductive) **or** a
  defined constant that is not a class operation, constructor, or
  choice-spec function (734–737).

### 2.2 Which argument positions are fixed

Two independent analyses are intersected (739–747):

**Eligible args** (739–741): positions whose actual argument passes
`is_special_eligible_arg true Ts` (nitpick_hol.ML 1111–1120). Let
`bad_Ts` = types of the argument's schematic Vars plus enclosing
bound variables it mentions. Ground arguments (`bad_Ts = []`) are
always eligible. Otherwise, in strict mode, the *product* of
`typical_card_of_type` (`bounded_card_of_type 16777217 4 []`, 1105–
1106) over `bad_Ts` must be `<` the typical card of the argument's
own type — i.e. enumerating the argument's free context is cheaper
than treating the argument as an opaque value. (The non-strict
variant — max instead of product, `<=` — is used only by `s_let`
inlining, 1127–1130.)

**Static params** (`static_args_in_term`, 669–695): scans the
constant's own equational axioms (`old_axs =
equational_fun_axioms x |> map (destroy_existential_equalities)`,
743–744 — the one-point rule is applied first so argument-position
analysis is not confused by ∃-bound equations). `fun_calls` collects
the argument lists of every call of `x` (including ersatz-renamed
occurrences via `ersatz_table`, 676–678); `call_sets` transposes
them into the set of distinct terms appearing at each position.
Position `j` is static iff:

- its set is a single `Var` that is the parameter identity-mapped
  through the recursion (the `AList.lookup indexed_sets set = SOME
  j` check at 690 — the variable's own set index equals `j`), giving
  `(j, NONE)`; or
- its set is a single ground `Const`/`Free` `t` — every call passes
  literally `t` — giving `(j, SOME t)` (692–693).

For multiple axioms, positions are intersected
(`static_args_in_terms`, 697–699). `fixed_js =
overlapping_indices static_params eligible_args` (701–706, 746):
position `j` is fixed iff it is static and eligible, and — when the
static analysis pinned a specific term `t1` — the actual argument
equals `t1` (`the_default t2 t1 = t2`, 706). Both `eligible_args`
and `fixed_js` nonempty, else no-op (742, 747).

### 2.3 Minting, naming, caching

For fixed positions (748–786):

- `fixed_args` = the actual arguments at `fixed_js`; `vars` = their
  schematic Vars (sorted); `bound_js` = enclosing de Bruijn indices
  they mention (748–753).
- The specialized constant receives *extra* leading arguments for
  that context: `extra_args = map Var vars @ map Bound bound_js @
  live_args` (754–756), with type `extra_Ts @ (binder_types minus
  fixed) ---> body_type T` (776–778).
- In the axiom copy, each mentioned bound variable is replaced by a
  fresh Var named `bound_var_prefix ^ subscript = "b<i>"` at a fresh
  maxidx (`var_for_bound_no`, 757–762; substituted into the fixed
  args at 763–766 to make `fixed_args_in_axiom`).
- Name: `special_prefix_for j ^ s` where `special_prefix_for j =
  "Nitpick.sp" ^ j ^ "$"` (708; `special_prefix = nitpick_prefix ^
  "sp"`, nitpick_hol.ML 311; `nitpick_prefix = "Nitpick."`,
  nitpick_util.ML 89; `name_sep = "$"`, nitpick_hol.ML 298) and
  `j = length (!special_funs) + 1` (776).
- Cache: the `special_funs` ref maps `(x, fixed_js,
  fixed_args_in_axiom)` — compared by `special_fun_aconv` (716–718,
  aconv on the fixed args) — to `x'`; a hit reuses the existing
  constant (768–770), a miss pushes the new entry (782–784).
- New axioms: `specialize_fun_axiom x x' fixed_js fixed_args
  extra_args` maps each old axiom (652–667): Var indices in the
  axiom are shifted above the fixed args' maxidx (654–656);
  `fixed_params` = the axiom's formal parameters at the fixed
  positions (657, via `params_in_equation`, 647–650); every call
  `x ā` becomes `x' (extra_args @ ā minus fixed)` (661–662); every
  other occurrence of a fixed formal parameter is replaced by the
  corresponding fixed argument (663–666).
- The new axioms are registered with `add_simps simp_table s'`
  (785; nitpick_hol.ML 1959–1961 — the reason `simp_table` is a
  `ref`), so when `axioms_for_term` later reaches `x'` it is an
  `is_equational_fun` and its (specialized) axioms are collected and
  recursively scanned/specialized (add_axiom 900–902).

The rewritten occurrence in the source formula is `list_comb
(Const x', extra_args)` (770, 786). Nested specialization of a
specialized constant's axioms can fix further arguments — the cache
key on `(x, js, args)` keeps copies shared.

### 2.4 Congruence axioms

`special_congruence_axioms hol_ctxt seen` (824–848), called at 1037
with the seen-constant accumulator and appended to **def_ts**.
Purpose: distinct specializations `sp_i c ≈ x ⋯ c ⋯` and
`sp_j d ≈ x ⋯ d ⋯` of the same `x` are unrelated Kodkod relations;
without linking axioms a model could interpret them inconsistently
with `x` (and each other) at overlapping arguments, which would be
unsound *for definitional completeness* — the equations constrain
each copy only at its own patterns.

- Grouping (826–832): `!special_funs` grouped by original constant
  `x`; groups whose `x` is `is_equational_fun_surely_complete`
  (nitpick_hol.ML 2367–2371: exactly one equation whose LHS
  arguments are all distinct Vars — a total, pattern-free
  definition) are dropped (830): their equations already pin every
  point. If `Const x` itself occurs in the problem (`member ts`),
  the trivial triple `([], [], x)` joins the group (831–832) so the
  original is linked to its specializations too.
- Pass 1 (837–844): each triple `z = (js, ts, x')` is linked to the
  most *general* triple strictly more specific than it
  (`is_more_specific z' z` at 834–836: different constant, fewer
  fixed positions, and `js' ~~ ts'` a subset of `js ~~ ts`;
  candidates sorted by `generality = ~(length js)`). Triples with no
  such partner are `skipped`.
- Pass 2 (845–847): skipped triples are linked pairwise (quadratic).
- Axiom shape (`special_congruence_axiom T z1 z2`, 801–822): for
  each argument position up to `max_j`, if both triples fix it,
  emit a premise `t1 ≡ t2`; if one fixes it, pass the fixed term as
  an argument to the other; if neither, invent a shared Var
  `cong_var_prefix ^ subscript = "c<j>"` (799, 813–815). Conclusion:
  `x1 (bounds1 @ args1) ≡ x2 (bounds2 @ args2)` where `bounds` are
  the triples' own Var contexts (`special_bounds`,
  nitpick_hol.ML 1321–1322). Trivial/duplicate premises filtered
  (818).

### 2.5 Downstream consumers and display

Grep-verified: `special` does not occur in `nitpick_nut.ML`,
`nitpick_rep.ML`, `nitpick_scope.ML`, or `nitpick_kodkod.ML`
(re-confirmed for this report; [m3-preproc §2.4] agrees). Specialized
constants ride the pipeline as ordinary equational constants. The
only consumers of the artifacts:

- `nitpick_model.ML` 753–788 (`user_friendly_const`, special
  branch): looks up `(s, unarize_unbox_etc_type T)` in
  `!special_funs` (757 — note the *unboxed* type, since boxing may
  have retyped the constant after specialization), then rebuilds a
  display term `λ(special_bounds ts @ missing-arg vars). x' applied
  to the fixed terms and fresh `arg_var_prefix` vars for unfixed
  positions` (759–786), with format repair
  (`repair_special_format`, 743–746, 776–784).
- `const_format` (680–698): any renamed constant (`original_name s
  <> s`, 689–690) collapses to a single argument group.
- Display location: specialized constants are
  non-skolem/non-eval/non-sel constants, printed in the "Constant"
  block only under `show_consts` (model 1013–1028); hidden
  otherwise. There is no dedicated hiding — the name mangling is
  undone and the term shown as a partial application of the
  original constant.

### 2.6 Hazards (verified behaviors worth pinning in the port)

- **Both goal and axioms must be specialized through one
  `special_funs` state** — the formula rewrite (770) and the axiom
  set (785) must agree on `x'`.
- **Specialization precedes axiom collection structurally**:
  `axioms_for_term` sees `sp`-constants in the goal and pulls their
  (already-specialized) equations from `simp_table`; the congruence
  pass then needs the final `!special_funs` and `seen` (1037).
- **Schematic Vars**: specialized axioms and congruence axioms
  contain fresh Vars (`b<i>`, `c<j>`, plus shifted axiom Vars);
  these are closed by `do_tail`'s trailing `close_form` (1276)
  before the nut translation, which rejects Vars (nitpick_nut.ML
  612). In HOL4 these become reserved free variables that the M3
  `close_form`'s `closable` predicate must accept (§7.3).
- **`is_equational_fun_surely_complete`** consults
  `equational_fun_axioms`, which for the *original* constant may
  itself trigger table population — order-independent because
  `simp_table` additions are cumulative.

## 3. Boxing and uncurrying

Purpose: function and product types in "argument-like" positions
get replaced by the datatypes `('a,'b) fun_box` (constructor
`FunBox :: ('a=>'b) => ('a,'b) fun_box`) and `('a,'b) pair_box`
(`PairBox :: 'a => 'b => ('a,'b) pair_box`) so that the scope
enumerator can assign them a *small independent cardinality* instead
of the full `|ran|^|dom|` / `|a|·|b|` product. This is an
*approximation*: a boxed type with card `k` represents only `k` of
the possible functions/pairs — sound in the three-valued setting
because boxed datatypes are SUA-approximated like any datatype
(unrepresented values are `unknown`), and it is the main reason M3
higher-order goals are slow [m3-preproc §4.3].

### 3.1 Uncurrying

Runs only under `box` (1260–1263). `add_to_uncurry_table` (68–80)
records for every constant the **minimum** number of arguments it is
applied to anywhere in the problem (`Termtab.map_default (t, 65536)
(Integer.min (length args))`), skipping built-ins, nonfree
constructors, selectors, and `Sigma` (74–75). Keyed on the whole
`Const` term, so different type instances count separately.

`uncurry_term table t` (85–120): for a constant with table entry
`n >= 2`, compute `j` = the prefix that stays curried: the number of
leading `bool` arguments (`find_index (not_equal bool_T) arg_Ts`,
98–100 — bool arguments are cheap and boxing them would hurt), or
`1` if the first argument is an iterator type (96–97 — the unrolling
iterator argument of unrolled inductive predicates, an M4-inductive
interaction: the iterator must stay a separate curried argument).
If `n - j >= 2`, arguments `j+1 .. n` are collapsed into one
flat tuple (`mk_flat_tuple`, 113) and the constant is renamed:

    uncurry_prefix_for k j ^ s  =  "Nitpick.unc" ^ k ^ "@" ^ j
                                   ^ "$" ^ s          (82–83, 111)

with type `before_arg_Ts ---> tuple_T --> rest_T` (111–112). Its
definitional equations are *not* rewritten — the renamed constant is
opaque to the tables; uncurrying happens after axiom collection, and
each formula (goal and axioms) is uncurried consistently, so the
uncurried constant is effectively a fresh function symbol whose
axioms are the uncurried forms of the originals appearing in
`def_ts`.

Display: `user_friendly_const` (model 789–804) decodes
`unc<k>@<j>$`, reconstructs the curried type via
`dest_n_tuple_type`, and recurses on the original name (a
`step_prefix` constant short-circuits at 794–795 — inductive-pred
interaction).

### 3.2 The boxing policy (`box_type`, nitpick_hol.ML 864–906)

`box_type hol_ctxt boxy T` walks `T` with a position marker `boxy ∈
{InConstr, InSel, InExpr, InPair, InFunLHS, InFunRHS1, InFunRHS2}`:

- A `fun` type is *replaced by* `('a,'b) fun_box` iff `boxy ∉
  {InConstr, InSel}` and `should_box_type` (889–893); component
  types are then boxed with `InFunLHS`/`InFunRHS1`. Otherwise it
  stays `fun` and recurses with `in_fun_lhs_for boxy`
  (InConstr→InSel, else InFunLHS) / `in_fun_rhs_for boxy`
  (864–870, 894–896).
- A `prod` type becomes `pair_box` (components boxed with `InSel`)
  iff `boxy ∉ {InConstr, InSel}` and `should_box_type` (897–900);
  otherwise stays `prod` with components boxed at `InPair` (except
  in constructor/selector context, which propagates, 901–905).
- All other types unchanged (906).

`should_box_type` (883–886): the user's per-type `box` override wins
(`triple_lookup (type_match thy) boxes (Type z)`; `type_match`
unboxes both sides first, 461, so overrides written on `'a => 'b`
also govern already-boxed occurrences); otherwise
`is_boxing_worth_it` (872–882):

- `fun` type: worth boxing iff in `InPair` or `InFunLHS` position
  and the body type is not boolean (876 — predicates stay native
  because Kodkod relations *are* predicates).
- `prod` type: worth boxing iff in `InPair`, `InFunRHS1`,
  `InFunRHS2`, or in `InExpr`/`InFunLHS` position when some
  component would itself box (877–881).
- Everything else: no.

Net effect with defaults: **functions passed as arguments to other
functions (or stored in pairs) get boxed unless bool-valued;
products nested inside pairs or returned by functions get boxed.**
Top-level curried arguments and predicate/set types never box.

### 3.3 The term pass (`box_fun_and_pair_in_term`, preproc 124–275)

A polarity-tracking retyping traversal (`do_term`, initial `Pos`):

- **Quantifiers** (158–170): the bound variable's type is boxed
  (`InFunLHS`) at `Neut` polarity or when the quantifier is a
  positive existential (`is_positive_existential`, 23–25); negative
  universals keep the unboxed type. Rationale: a boxed ∀ would be
  checked over the (incomplete) boxed domain only, which is unsound
  in the falsifying direction; a boxed positive ∃ only strengthens
  the goal being refuted — sound for counterexamples; `Neut`
  (inside equalities of props) is boxed because both polarities are
  approximated symmetrically there.
- **Equalities** (`do_equals`, 171–179): both sides are converted at
  `Neut`; the equation is coerced to one common type — in defs the
  LHS type (the defined constant's), otherwise whichever side's
  type is smaller by `size_of_typ` (175) — via `coerce_term` (§3.4).
- **Descriptors** `The`/`Eps`/`safe_The` (27–28, 180–183, 214–215):
  retyped `(T1 --> bool) --> T1` with `T1` boxed `InFunLHS`.
- **`converse`/`trancl`** (217–219): `box_relational_operator_type`
  (126–130) boxes only the *pair components* of the relation type
  (`InPair`), keeping the set structure native.
- **Quotient-normal constants** (220–223, M4-quotient interaction):
  `T' --> T'` with `T'` boxed `InFunLHS`.
- **Constructors** box with `InConstr`, selectors and typedef
  rep-functions with `InSel` (227–230) — both of which *suppress*
  boxing at the outer level (890, 898) but map component positions
  to `InSel` so that a constructor whose argument is itself a boxed
  type instance is typed consistently.
- **Other constants**: `box_type InExpr` (231–232). **Frees**:
  `InExpr` (268). **Vars**: in defs, `box_var_in_def` (141–157)
  scans the definition's LHS applications with
  `add_boxed_types_for_var` (131–140) to type the Var exactly as
  its use sites demand (a Var used once gets that type, else
  unboxed); outside defs `InExpr` (269–271).
- **Applications** (233–267): operator and operand are converted at
  `Neut`; if the operator's converted type is `fun_box`, the
  application first projects out the function with the 0th selector
  of `FunBox` (`select_nth_constr_arg ... (FunBox, ...) t 0`,
  246–249, 263–266) — i.e. boxed functions are *unboxed at every
  call site*; the operand is coerced to the operator's (possibly
  boxed) domain type (241, 258). The `t1 $ Abs` case (233–250)
  exists to keep the abstraction's binder type in sync.

### 3.4 `coerce_term` (nitpick_hol.ML 1265–1315)

Structural adapter between a type and its boxed variant:

- fun-type target from fun-type source: eta-expand, coerce bound
  occurrences (`coerce_bound_0_in_term`) and body recursively; if
  the target constructor is `fun_box`, wrap in `FunBox` via
  `construct_value` (1281–1292).
- `fun_box`/`pair_box`/`prod` source: `constr_expand` (1246–1263)
  exposes the constructor form (applying `FunBox`/`PairBox`
  selectors if needed), then rebuilds at the target constructor
  (`Pair` vs `PairBox`, recursing on components; `FunBox` unwraps to
  `fun` and recurses) (1293–1312).
- anything else: raise `TYPE` (1313–1315).

`construct_value` (1231–1244) cancels `C (sel0 t) … (selN t)` back
to `t`, so round-trip coercions collapse.

### 3.5 Boxed types downstream

`fun_box`/`pair_box` are **ordinary datatypes** past preprocessing:

- Constructor discovery: `Ctr_Sugar.ctr_sugar_of` finds
  `FunBox`/`PairBox` for the box types (nitpick_hol.ML 978–980) —
  they are real datatypes declared in Nitpick.thy (§5).
- Recognizers: `FunBox`/`PairBox` sit in `is_nonfree_constr`'s
  explicit list (834–837) — necessary because the generic path
  unarizes the constructor type first (838), which erases the box
  types; `is_free_constr` then holds (844–848), so
  `select_nth_constr_arg` treats them as free constructors
  (1219–1229).
- Selectors are the generic fabricated `sel0$FunBox` etc.; sel
  typing composes `box_type InSel`
  (`binarized_and_boxed_nth_sel_for_constr`, 930–932), and
  `binarized_and_boxed_constr_for_sel` (1008–1014) maps back.
- **Scope**: box types appear in `all_Ts` (ground types include
  them as `Type (_, Ts)` datatypes, 2396–2414) and get card rows
  like any datatype. User card overrides written on fun/pair types
  are transferred to matching boxed datatypes by
  `repair_cards_assigns_wrt_boxing_etc` (nitpick_scope.ML 496–504)
  through the unboxing `type_match` (461) — `card "'a => 'b" = 2`
  therefore controls `fun_box` cardinalities. SUA axioms, delta/
  epsilon layout, and acyclicity treat them generically
  (`data_type_spec_from_scope_descriptor`, 445–476).
- **nut/rep/kodkod**: zero textual dependence — grep re-verified:
  no `FunBox`/`PairBox`/`fun_box`/`pair_box`/`box` in
  `nitpick_rep.ML` at all, none in `nitpick_nut.ML`/
  `nitpick_kodkod.ML` beyond the generic datatype machinery. Boxed
  values are datatype atoms with a function-typed (resp. two)
  selector value.
- **Shallow finitization hook** (M4-finitize interaction):
  `is_shallow_data_type_finitizable` special-cases
  `Type (fun_box, _)` to `is_type_kind_of_monotonic` (nitpick.ML
  376–377) — boxed function types are finitized iff monotonic.
- **Mono**: `nitpick_mono.ML` consumes boxed constructor/selector
  types via `binarized_and_boxed_data_type_constrs` (240) and
  `binarized_and_boxed_constr_for_sel` (310–311); the calculus
  itself is box-agnostic (types taken as given).

### 3.6 Unboxing at model reconstruction

- `unarize_unbox_etc_term` (nitpick_model.ML 193–213): `FunBox $ t1
  ⟿ t1`; `PairBox $ t1 $ t2 ⟿ Pair`; all types mapped by
  `unarize_unbox_etc_type` (nitpick_hol.ML 422–430: `fun_box ⟿
  fun`, `pair_box ⟿ prod`, `unsigned_bit word ⟿ nat`,
  `signed_bit word ⟿ int`, recursive elsewhere). Applied to every
  reconstructed term (668) and, via
  `uniterize_unarize_unbox_etc_type`, to every displayed type.
- Boxed datatypes are listed in the `show_types` "Type" block tagged
  `[boxed]` (model 972–978).
- `special_funs` lookups and `formats`/`type_match` lookups all key
  on unboxed types (757; 461).

## 4. Binary integers

Purpose: replace the unary atom-per-number encoding of `nat`/`int`
(cards from the `card` rows, tabulated `+`/`*`/`<` relations) by a
two's-complement encoding: a number is a **set of bit atoms**, and
arithmetic uses Kodkod's *native integer expressions* over an
`int_bounds` declaration that assigns each bit atom a power of two.
This scales to magnitudes ~2^31 instead of ~card.

### 4.1 The decision (`binarize`)

Preproc 1250–1256 (§1). Sub-predicates:

- `binary_int_threshold = 3` (35).
- `may_use_binary_ints def t` (37–51) — a *blocker*: walks the
  formula tracking a `def` flag that stays true only on the LHS of
  equations in definitional axioms (Pure/HOL eq: `aux def t1 andalso
  aux false t2`, 39–41; implications reset to false on the premise).
  Fails iff a blocked constant occurs: `Suc` **in a def-LHS
  position** (pattern-matching on `Suc` cannot be expressed on bit
  sets; `Suc` elsewhere is fine — it translates to `+1`, kodkod
  949–950), or any of `Abs_Frac`, `Rep_Frac`, `nat_gcd`, `nat_lcm`,
  `Frac`, `norm_frac` anywhere (44–48) — the frac/gcd machinery is
  unary-only (tabulated `gcd_rel`/`lcm_rel`/`norm_frac_rel`,
  kodkod 1012–1017).
- `should_use_binary_ints t` (52–64) — the *trigger* for `smart`:
  `times`/`Rings.divide` at an integer type (56–57), or a
  `numeral_prefix` constant of absolute value > 3 (58–61; numerals
  were normalized to `Nitpick.num$<j>` constants by
  `unfold_defs_in_term`, nitpick_hol.ML 1666–1696).

Semantics: `binary_ints = SOME false` forces unary;
`SOME true` forces binary *if permitted* — blockers still win, with
a verbose notice "The option \"binary_ints\" will be ignored because
of the presence of rationals, reals, \"Suc\", \"gcd\", or \"lcm\" in
the problem" (nitpick.ML 387–394); `NONE` (smart) binarizes iff
permitted and triggered.

### 4.2 The pass and the `word` types

`binarize_nat_and_int_in_type` (nitpick_hol.ML 908–913): the pure
type map `nat ⟿ unsigned_bit word`, `int ⟿ signed_bit word`,
recursive through all type constructors;
`binarize_nat_and_int_in_term = map_types` of it. No term structure
changes — constants keep their names at retyped instances (legal in
Isabelle's loosely-typed internal terms; the central HOL4 problem,
§7.2).

The types (Nitpick.thy 17–23, §5): `datatype (dead 'a) word =
Word "'a set"` plus empty `typedecl`s `unsigned_bit`,
`signed_bit`. `word` is *not* in `is_interpreted_type`
(nitpick_hol.ML 598–601), so `data_type_constrs` finds `Word` via
Ctr_Sugar and word types are ordinary single-constructor datatypes
whose one selector has type `'a word => 'a set`. `Word` never
occurs in formulas — only the sel/discr machinery and the model
decoder touch it. Recognizers: `is_bit_type`, `is_word_type`,
`is_integer_like_type` (510–515).

### 4.3 `binarize` threading and the scope dimension

The flag returned by preproc (1288) reaches:

- `formulas_monotonic` (nitpick.ML 361; mono 124–125, 240,
  310–311) — constructor/sel lookups binarized.
- `ground_types_in_terms` (385; hol 2396–2420): recursion goes
  through `binarized_and_boxed_data_type_constrs`, so `unsigned_bit
  word` pulls in `unsigned_bit set` → `unsigned_bit` — the **bit
  types enter `all_Ts`** and thus the scope blocks. Both are
  `is_number_type`/`is_bit_type` hence fundamentally monotonic
  (nitpick.ML 356–359).
- `all_scopes` (887) and the scope record (`scope.binarize`,
  nitpick_scope.ML 32, 83–90).
- `declarative_axioms_for_data_types` (543; kodkod 1881–1895) and
  every sel/constr lookup in kodkod/model (`binarized_and_boxed_*`).
- sel typing in nut (`choose_rep_for_nth_sel_for_constr`, nut
  682–694) and model (548–550).

Scope rows (`block_for_type`, nitpick_scope.ML 251–273):

    unsigned_bit      card = min(max_bits, max(1, bits))     (254–255)
    signed_bit        card = that + 1                        (256–257)
    unsigned_bit word card = the nat card row                (258–259)
    signed_bit word   card = the int card row                (260–261)

with `max_bits = 31` — "Kodkod limit" (249). So **`bits` is realized
as the cardinality of the bit types** (the signed bit type has one
extra atom — the sign bit), while the *word* types keep the nat/int
card rows as the number of distinct representable values in the
scope. The concrete `bits` value of a scope is recovered as
`card signed_bit - 1`, else `card unsigned_bit`, else `0`
(`scope_from_descriptor`, 485–488) — `bits = 0` in the scope record
means "unary mode". Bit types are `is_asymmetric_non_data_type`
(97–98) so they get no dedicated offset block (skipped in
`offset_table_for_card_assigns`, 380–383, landing at the shared
default offset). Word types are always "deep" (`is_data_type_deep`,
nitpick.ML 382–384) and always concrete (`is_concrete`,
scope 459), and complete/`is_complete_type` explicitly excludes
integer-like and bit types (110–119). The scope printer shows
`bits = k` in the miscellaneous block and hides the bit/iterator
card rows (141–176).

### 4.4 The nut layer

- Numeral: `Cst (Num j, T, _)` at a word type keeps rep
  `best_opt_set_rep_for_type` and becomes `Unrep` unless
  `is_twos_complement_representable bits j` (nut 834–837; peephole
  143–144: `~2^bits <= j < 2^bits`).
- `of_nat :: unsigned_bit word => signed_bit word` maps to
  `Cst NatToInt` (nut 592–596), as the nat/int original does.
- Arithmetic reps: `Add/Subtract/Multiply/Divide` get `Func (R1,
  Func (R1, Opt R1))` at word types — `total` holds only for nat
  `Subtract`/`Divide`/`Gcd` (nut 863–870), and
  `NatToInt`/`IntToNat` are never total at word types (875–879) —
  overflow partiality is expressed through `Opt`.
- Word sel renaming: the single selector of `Word` is a
  `ConstName` whose domain is a word type; `rename_n_ary_var` maps
  it to the **reserved relation indices**
  `unsigned_bit_word_sel_rel = (2, ~2)` /
  `signed_bit_word_sel_rel = (2, ~3)` (nut 1141–1152; peephole
  108–110) instead of a fresh index. These are excluded from
  built-in-relation bound synthesis (kodkod 141–150), so their
  bounds come from the *generic* `bound_for_sel_rel` path like any
  datatype selector — the reserved indices exist so the translation
  can name the relation without carrying the name table around
  (kodkod 740–744).
- Word sels force a non-opt rep (`is_word_type (body_type T)` in
  nut 686–692) — the bit-set selector must be total.

### 4.5 Kodkod translation — exactly which integer mechanism

**Unary mode (`bits = 0`)**: arithmetic is tabulated relations
(`nat_add_rel` (3,~1), `int_add_rel`, …, `nat_less_rel`,
`int_less_rel`, `gcd_rel`, `lcm_rel`, `norm_frac_rel` — peephole
113–125) whose tuple sets are precomputed
(`tabulate_int_op2` etc., kodkod 199–260) and emitted as bounds
(`bounds_and_axioms_for_built_in_rels_in_formulas`, called at
nitpick.ML 549–551); `int_bounds = sequential_int_bounds univ_card`
= one `(NONE, [[0],[1],…])` bound assigning atom `j` the integer
`j` (kodkod 130, nitpick 564) — needed only so `Cardinality`
comparisons (`KK.LE (KK.Cardinality r, KK.Num max)`, kodkod
1806–1808) and similar `Num` literals are meaningful;
`bit_width = 16` in the settings (nitpick 521).

**Binary mode (`bits > 0`)**: `int_bounds = pow_of_two_int_bounds
bits main_j0` (nitpick 564–565; kodkod 132–139): `bits + 1`
consecutive atoms starting at `main_j0` get integer values `1, 2,
4, …, 2^(bits-1), -2^bits` — the last is the sign-bit value, giving
exact two's complement over the `signed_bit` atoms and plain binary
over the first `bits` (unsigned) atoms. `bit_width = bits + 1`
(521); `univ_card` is forced to cover `main_j0 + bits + 1` (546–548).
The value of a word atom `w` is

    KK.SetSum (w join word_sel_rel)          (kodkod 740–746)

(`int_expr_from_atom`; SetSum = Kodkod `sum`, serialized
kodkod.ML 798); the inverse builds a comprehension whose bit set
equals `KK.Bits i` (`atom_from_int_expr`, 748–752; `Bits[...]`
serialized at 763). Operations (`to_r`, kodkod 935–1048):

- `Num j` at word type: `atom_from_int_expr … (KK.Num j)` (935–937).
- `Suc` (unsigned): unary op `+1`, no guard (949–950).
- `Add`: unsigned no guard; signed guard
  `0 <= i1 XOR i2 ==> 0 <= i2 XOR i3` (operands same sign implies
  result same sign — overflow exclusion) (956–963).
- `Subtract`: unsigned truncates at 0 via `IntIf (LE (i1, i2), 0,
  Sub)`; signed guard `i1 XOR i2 < 0 ==> i2 XOR i3 < 0` (968–977).
- `Multiply`: guard `i2 = 0 ∨ (i3 div i2 = i1 [∧ signed: 0 <=
  BitAnd(i1,i2,i3)])`, operation `Mult` (982–991).
- `Divide`: unsigned `IntIf (i2 = 0, 0, Div)`; signed implements
  floor division by cases with guard `0 <= BitAnd(i1,i2,i3)`
  (994–1011).
- `NatToInt` at words: identity unary op; `IntToNat`: clamp
  `IntIf (i <= 0, 0, i)` (1028–1029, 1046–1048).
- `Less` at word types: the generic fallback branch computes
  `KK.LT` on the two `SetSum`s inside a `kk_rel_if` guarding
  optional operands (1148–1170).

All word ops are compiled by `to_bit_word_unary_op` /
`to_bit_word_binary_op` (1378–1406): a comprehension over the
result-rep atom schema whose body is `KK.FormulaLet` binding
**integer registers** `AssignIntReg (j, SetSum(arg_j))` and
asserting `IntEq (IntReg n, oper …)` plus the optional guard.
`IntReg`/`AssignIntReg`/`FormulaLet` are the Kodkodi register
facility (kodkod.ML 111, 121, 288, 807, 830). When the guard fails
or the result exceeds the representable range there is *no*
satisfying result atom — the comprehension is empty, which under the
`Opt` reps of §4.4 is the three-valued `unknown`: **overflow is
undefinedness, never wraparound** (there is no `signed_take_bit`-
style reduction anywhere in the translation; the `signed_take_bit`
hypothesis in the task brief is falsified).

Guards against nonsense scopes:

- `check_bits` (kodkod 83–95, called at nitpick 558): every
  `KK.Num k` literal in the final formula must be representable in
  `bits`, else `TOO_SMALL` → the scope is *skipped* with "Limit
  reached: \"bits\" value k too small for problem" (nitpick
  589–594).
- `sel_axioms_for_constr` (kodkod 1792–1819): an explicit `max`
  constraint needs `Cardinality <= Num max`; if `epsilon - delta`
  is not representable, `TOO_SMALL` "too small for \"max\""
  (1806–1812).
- `datatype_sym_break` axioms also take `bits` (kodkod 1881–1893,
  1871–1879 signature threading).

### 4.6 Model decoding

`reconstruct_term` (model 368–381, 568–571): an atom of a word type
is decoded by fetching its selector tuples (`arg_jsss` from the sel
relation), then

    value_of_bits: fold over bit-atom indices js (offset-corrected
    by ofs(unsigned_bit)):  Σ 2^j,  except j = bits contributes
    -2^bits                                   (374–381)

and rebuilt as a `nat`/`int` numeral via `HOLogic.mk_number`
(568–571) — the `Word` constructor never appears in output.
`unarize_unbox_etc_type` erases the word types from all displayed
types (hol 426–427). The `show_types` block lists nat/int as
pseudo-datatypes via `integer_data_type` (model 984–991).

## 5. Theory scaffolding (Nitpick.thy)

Verified declarations (Nitpick.thy):

- 17: `datatype (plugins only: extraction) (dead 'a, dead 'b)
  fun_box = FunBox "'a => 'b"`
- 18: `… pair_box = PairBox 'a 'b`
- 19: `datatype (plugins only: extraction) (dead 'a) word =
  Word "'a set"`
- 22–23: `typedecl unsigned_bit` / `typedecl signed_bit`
- 230–235: all of these are `hide_const`/`hide_type` (open) —
  invisible to users, addressed by full name internally.
- 82–115 ("help the specialize optimization" + binarize-enabling
  restatements): `The_psimp`/`Eps_psimp` [nitpick_psimp] (87–95),
  `case_unit_unfold` (97–103), **`case_nat_unfold`** rewriting
  `case_nat x f n ≡ if n = 0 then x else f (n - 1)` with
  `nat.case` removed from nitpick_simp (105–110), and
  `size_list_simp` restating list size without `Suc` patterns
  (112–115). These Suc-free restatements are what keep
  `may_use_binary_ints` true for everyday list/nat goals — the
  datatype package's native `nat.case`/size equations would
  otherwise block binarization (§4.1) via their `Suc` def-LHS
  patterns.
- 122–137: `nat_gcd`/`nat_lcm` + [nitpick_unfold] redirects for
  `gcd`/`lcm` — deliberate unary-only ersatz (§4.1 blockers).

## 6. Config surface

Defaults (nitpick_commands.ML 36–71): `bits` "1-10" (39), `box`
"smart" (41), `binary_ints` "smart" (51), `specialize` "true" (53),
`destroy_constrs` "true" (52). Negated aliases (73–94):
`dont_box`, `unary_ints` (= `binary_ints` false), `dont_specialize`.
Per-type `box` overrides parse as `box <type>` prefixed raw params
(101–103), collected by `lookup_bool_option_assigns
read_type_polymorphic "box"` (228) into `boxes : (typ option * bool
option) list` with the global entry first; `bits` is a plain int
seq, **global only, no per-type rows** (226: `lookup_int_seq "bits"
1`); `binary_ints : bool option` (243); `specialize : bool` (245).

Lookup semantics (`triple_lookup`, nitpick_util.ML 207–211): exact
key match first, then `double_lookup` (`type_match` modulo
unboxing/unarization, hol 461) — so `box "'a => 'b"` and
`card "'a * 'b"` overrides apply to boxed instances, and
`repair_cards_assigns_wrt_boxing_etc` (scope 496–504) additionally
rewrites fun/pair-keyed card rows onto the matching mono types.

Hints and messages these features add (none are in the
`genuine_means_genuine` "Try again with …" list, nitpick.ML
653–679, which covers only user_axioms/wf/finitize/total_consts/
bisim_depth — `specialize`, `box`, and `binary_ints` never degrade
the verdict):

- "The option \"binary_ints\" will be ignored …" (387–394, §4.1).
- "Limit reached: \"bits\" value … too small for problem; skipping
  scope" (589–594 via kodkod 83–95) and "… too small for \"max\""
  (kodkod 1810–1812).
- "Skipping n scopes. (Consider using \"mono\" or
  \"merge_type_vars\" to prevent this.)" (890–894) — more frequent
  without boxing since fun/pair scopes explode the product.
- The scope line printed with a model shows `bits = k` (scope
  169–171) and boxed types print "[boxed]" under `show_types`
  (model 976–978).

## 7. HOL4 port implications

### 7.1 Current implementation state (verified in src/HolRefute)

- Config fields exist and are M4-guarded: `specialize : bool`,
  `box : (hol_type option * bool option) list`, `binary_ints :
  bool option`, `bits : int list` (Refute_Core.sml 96–99) with M3
  defaults `false / [(NONE, SOME false)] / SOME false / [0]`
  (177–180) and `validate_mf_config` raising "not implemented until
  M4" on any change (500–512; selftest.sml 3926–3927). **M4 flips
  the defaults to Isabelle's** (`true / [(NONE, NONE)] / NONE /
  [1..10]`) and deletes the guards.
- `Refute_ModelFinder_Names` already reserves `special_prefix =
  "refute$sp"` and `uncurry_prefix = "refute$unc"`
  (Refute_ModelFinder_HOL.sml 20–21), and `mf_context` already
  carries `special_funs : special_fun list ref` with the exact
  Isabelle triple shape (`(term * int list * term list) * term`,
  209, 252) and `simp_table : const_table ref` (246) ready for
  `add_simps`. Reserved-prefix free variables already translate to
  `ConstName` at the nut layer (Refute_ModelFinder_Nut.sml
  724–734), including applied occurrences (via `do_apply`).
- Peephole reserves the word/bit/gcd/frac relation indices for
  API stability (Refute_ModelFinder_Peephole.sml 29, 44, 57,
  122–162); kodkod/nut carry commented M4-dead branches at the word
  sites (Refute_ModelFinder_Kodkod.sml 2044, 2104, 2129, 2317;
  Refute_ModelFinder_Nut.sml 826, 1043, 1492). `Refute_Forl`
  already implements the full FORL int machinery (int_bounds,
  IntReg, SetSum, Bits — 24 grep hits), so no serializer work is
  needed for binary ints.
- `refuteScript.sml` part 3 has `unknown`/`is_unknown`/`safe_The`/
  `card'` but **no** funbox/pairbox/word/bit declarations (grep
  verified); PLAN §3.4 reserves them for part 4. The `refute`
  theory ancestry already includes `words` (refuteScript.sml 1–3) —
  see §8 Q2 on the `word` name clash.
- The preproc returns a 4-tuple (binarize dropped,
  Refute_ModelFinder_Preproc.sml 1350–1360); M4 restores the flag
  and its threading (§4.3), plus the scope-record field
  (`Refute_ModelFinder_Scope`), `block_for_type` bit rows, and the
  `bits`/`ofs` plumbing into kodkod.

### 7.2 The monomorphic-constant retyping problem (central)

Isabelle's binarize (`map_types`) and boxing (retyping `Const (s,
T)` at will, preproc 213–232) fabricate constant instances outside
the constant's declared type scheme — `Const ("Suc", word => word)`,
`Const ("MAP", ('a,'b) fun_box => …)`. Isabelle tolerates arbitrary
name×type pairs in internal terms; **the HOL4 kernel does not**:
`mk_const`/`inst` refuse non-instances of the signature type, and
most affected constants (`SUC`, `arithmetic$+`, `NUMERAL`, `BIT1`,
list `LENGTH`'s num range, …) are monomorphic in exactly the
positions binarize retypes. So neither pass can be a type map over
kernel terms. The M3-D5 reserved-free-variable discipline is the
prepared escape hatch: a retyped constant occurrence becomes a
reserved free variable carrying the original name (the nut layer
already dispatches those as `ConstName`), exactly as fabricated
sels/discrs do today. Consequences:

- the binarize/box passes become term traversals that (i) retype
  genuinely polymorphic applications by instantiation where the new
  type *is* an instance, and (ii) replace the rest by
  `mk_reserved_var (name, binarized/boxed type)`;
- name-keyed table lookups (`arithmetic_cst`, def/simp tables,
  `is_constr`) must accept the reserved-var encoding of a constant
  name — mostly already true via `MFN.original_name`;
- `FunBox`/`PairBox` construction sites (`coerce_term`) can use the
  *real* polymorphic constructors from refuteTheory (§7.4), since
  their types are genuinely parametric;
- HOL4's `Word` constructor likewise real; it never occurs in
  formulas anyway (§4.2).

See §8 Q1 for the design alternatives.

### 7.3 Specialization vs the Names module / goal shadowing

In Isabelle, specialized constants are `Const`s and cannot collide
with goal frees. In the HOL4 port they are reserved free variables
`refute$sp<j>$<orig>`; the M3 variant-renaming pass (M3-D5) already
renames goal variables carrying the reserved prefix at entry, so
shadowing is handled once, centrally. Two extensions are needed:

- specialization/congruence introduce *schematic* variables
  (Isabelle `Var`s: shifted axiom Vars, `b<i>` bound stand-ins,
  `c<j>` congruence vars, plus `arg_var_prefix` display vars). The
  M3 preproc models schematic Vars as reserved value variables and
  `close_form` closes exactly those
  (Refute_ModelFinder_Preproc.sml 55–75, 290–300 — `closable
  variable = is_value_var variable`). The closable set must be
  extended to the new reserved families, or all specialization-made
  variables must reuse the value-var namespace.
- `user_friendly_const`'s special branch abstracts over
  `special_bounds ts` (Vars) with `abs_var` — in HOL4, plain
  abstraction over the reserved frees.

### 7.4 Numerals, SUC, and the binarize trigger

- M3 deviated from Isabelle's numeral normalization (PLAN_M3 minor
  decision 24): literals stay as `NUMERAL`/`BIT1`/`BIT2`/`ZERO`
  syntax through preprocessing and are recognized at the nut layer
  (`numSyntax.dest_numeral` / `intSyntax.int_of_term` → `Cst (Num
  j)`). Therefore `should_use_binary_ints` cannot look for
  `numeral_prefix` constants; it must scan for literal subterms via
  `numSyntax`/`intSyntax` and compare `|j| > 3`. Equally,
  binarization must *not* type-map the numeral scaffolding
  constants; the whole literal becomes one reserved numeral
  variable at the word type (M3's `refute$num$<j>` family, HOL 8),
  or is left for the nut layer to retype — aligning with wherever
  Q1 lands.
- `may_use_binary_ints`'s Suc-on-def-LHS blocker will fire far more
  often in HOL4 than in Isabelle: HOL4 primitive recursion over
  `num` produces `SUC`-pattern equations pervasively
  (`f (SUC n) = …`). Isabelle avoids this for the common cases by
  shipping Suc-free restatements (§5: `case_nat_unfold`,
  `size_list_simp`). The M3 refuteScript already has the num-case
  unfold analog (PLAN_M3 §12); M4 should audit which `refute_simp`
  entries feed `def_ts` for common list/arith constants and restate
  them Suc-free, or accept that smart-mode binarization rarely
  fires (§8 Q3).
- HOL4 advantage: nat vs int operators are distinct constants
  (`arithmetic$+` vs `integer$int_add`, already name-dispatched in
  Refute_ModelFinder_Nut.sml 660–695), so no type-based
  disambiguation is needed after binarize — the constant name alone
  determines the unsigned/signed op family.
- HOL4 `int` (integerTheory) is interpreted exactly like Isabelle's
  (M3 already treats `integer$int` as built-in with tabulated
  relations, Refute_ModelFinder_HOL.sml 402–450, 768–780); the
  quotient construction is never consulted. `binarize` maps it to
  the signed word type precisely as upstream; `int_of_num`/`Num`
  become `NatToInt`/`IntToNat` (already mapped, Nut 688–695), whose
  word-typed variants are the M4 kodkod cases (§4.5).
- `Suc` at word type: the HOL4 analog is `num$SUC` occurrences in
  nondef positions retyped by binarize — becomes `Cst Suc` at word,
  handled by the `Add 1` path (kodkod 949–950).

### 7.5 refuteScript part 4

Static additions (all invisible to users, mirroring Nitpick.thy):

- `Datatype` `funbox = FunBox ('a -> 'b)` and
  `pairbox = PairBox 'a 'b` — TypeBase entries give the M3 datatype
  machinery constructors/case automatically; the fabricated sels
  (`refute$sel0$FunBox` …) come from the existing Names machinery,
  not the theory.
- bit typedecls (`new_type` 0-ary `unsigned_bit`, `signed_bit`) and
  the word datatype over a set argument (name per §8 Q2) — the
  constructor argument type is `α -> bool` (HOL4 sets are
  functions), which matches the Isabelle selector type
  `'a word => 'a set` and the `Func (Atom, Formula)` sel rep.
- No characteristic theorems are needed (the SUA machinery
  axiomatizes them per scope), but TypeBase registration must be
  export-visible for `data_type_constrs` parity.
- Suc-free restatement lemmas for the binarize trigger set (§7.4)
  into `refute_simp`/`refute_unfold`.

### 7.6 Misc port notes

- The `is_iterator_type` uncurry special case (preproc 96–97)
  matters only once inductive-pred unrolling (a sibling M4 area)
  lands; the uncurry pass must be written with the hook present.
- `nitpick.ML` 376's `fun_box` shallow-finitization case belongs to
  the finitize option (M4/finitize); harmless to include from the
  start since `finitizes` defaults keep it dead.
- The `special_funs` display lookup keys on unboxed types (model
  757): the port's `user_friendly_const` must unarize/unbox before
  the alist find, or specialization display breaks whenever boxing
  retypes a specialized constant.
- `datatype_sym_break` and sel-axiom generation take `bits` (kodkod
  1792–1893): the M3 port's corresponding functions currently take
  no bits argument or a hardwired 0 — signature change, mechanical.
- The M3 "no `binarize` parameter" simplification in scope/nut/
  model signatures (PLAN_M3 §9) must be reverted; every
  `data_type_constrs`/`nth_sel_for_constr` call site goes through
  the `binarized_and_boxed_*` wrappers again (hol 930–932,
  1000–1014).

## 8. Open design questions (owner-decision candidates)

1. **Mechanism for kernel-illegal retyped constants (binarize/box).**
   (a) *Reserved-variable replacement in preproc* (recommended):
   both passes rewrite affected constant occurrences to reserved
   free variables named after the original constant, extending
   M3-D5; downstream is already reserved-var-clean, and the pass
   remains a faithful 1:1 port of the Isabelle traversal. Cons:
   every constant-recognition site must consistently use
   `original_name`; terms become less readable in traces.
   (b) *Nut-layer type translation*: keep kernel terms unmodified
   and apply binarize/box as a translation on the nut IR (retyping
   `Cst`/`ConstName` nodes). Pros: no kernel fights, single site.
   Cons: diverges structurally from upstream (boxing decisions are
   polarity- and equation-context-dependent — reproducing
   `do_equals` coercions and `box_var_in_def` on nuts is a rewrite,
   not a port), and preproc passes after do_middle (destroy/
   one-point rules with their PairBox/FunBox cases) expect boxed
   *terms*. (c) *Real theory constants* for each affected family
   (e.g. `refute$wsuc`, `refute$wadd`): unbounded constant zoo,
   violates the no-spurious-theory-content spirit even though
   static. Evidence: §7.2; recommend (a).

2. **Name of the binary-int word type.** `words` is an ancestor of
   refuteTheory (refuteScript.sml 3), so a `refute$word` Tyop would
   parse-clash with `words$word` in any interactive use of the
   theory. Options: (a) distinct Tyop, e.g. `bitword`
   (recommended — zero collision, the name never surfaces in
   models since decoding erases it, §4.6); (b) keep `word` for
   1:1 fidelity and rely on `{Thy = "refute"}` qualification —
   cosmetic parse ambiguity for users of refuteTheory. Pure naming;
   no algorithmic impact.

3. **Binarize smart-trigger strength in HOL4.** Given §7.4's
   SUC-pattern prevalence, options: (a) port the decision predicate
   verbatim and ship Suc-free restatements for the common
   list/arith equations (Isabelle's own approach, §5) —
   recommended; (b) port verbatim and accept that smart mode rarely
   fires (binary ints become effectively opt-in via
   `binary_ints := SOME true`, which still respects blockers);
   (c) weaken the blocker (e.g. allow Suc-LHS by translating the
   pattern to a `0 <` guard) — diverges from upstream semantics,
   rejected by the no-novel-pipeline principle. The acceptance
   corpus (Nitpick_Examples' binary-int cases) decides how much of
   (a) is needed.

4. **Reserved-variable namespace for specialization's schematic
   vars** (§7.3): (a) reuse the M3 value-var family for the shifted
   axiom Vars and add `refute$b<i>$`/`refute$c<j>$` families for
   bound/cong stand-ins, extending `close_form`'s closable set
   accordingly (recommended — keeps each Isabelle prefix's role
   distinguishable for display/debugging); (b) funnel everything
   through the value-var family (simpler closable set, loses
   provenance). Small; needs deciding before the congruence pass is
   written.

5. **Uncurrying scope.** Isabelle couples uncurrying to `box`
   (1260–1263). M3 already recorded the option of decoupling
   ([m3-preproc Q5], rejected for M3). For M4 the coupling should
   be kept verbatim (uncurrying without boxing yields un-boxed
   tuple arguments — pure arity reduction, an untested upstream
   configuration). Reaffirm, or revisit only if Kodkod arity limits
   bite on unboxed problems.

6. **Congruence-axiom cost control.** Pass 2 is quadratic in the
   skipped specializations of one constant; upstream has no cap.
   Options: (a) port as-is (recommended; `special_max_depth` and
   the eligible/static filters bound the population in practice);
   (b) add a cap with an `Unknown` degradation. No evidence of
   upstream pathology; (b) would be a novel semantics.

7. **`box` per-type override surface.** Isabelle's `boxes` rows are
   typed by parsed type patterns with `type_match` modulo
   unbox/unarize (461). The M3 config already stores
   `(hol_type option * bool option) list` (Refute_Core.sml 97). The
   port needs a HOL4 `type_match` with the same unboxing behavior
   and the `repair_cards_assigns_wrt_boxing_etc` transfer (scope
   496–504) so `card` on fun/pair types governs boxed scopes —
   without it, boxing silently ignores user card rows (observable
   behavioral parity point, worth a dedicated selftest).

## 9. Things not verified

- Runtime behavior — everything above is static source analysis; no
  Isabelle session was run. In particular the practical hit-rate of
  `should_use_binary_ints` and the boxing win on the M4 acceptance
  corpus are expectations, not measurements.
- `nitpick_mono.ML` internals beyond the binarize/box threading
  sites cited (124–125, 240, 310–311) — the calculus is a sibling
  M4 subject.
- Kodkodi's runtime acceptance of `int_bounds`/`IntReg`/`Bits` in
  the exact serialized forms — M3's serializer tests cover the
  syntax, but no binary-int problem has been executed end to end.
- The precise behavior of `Term.inst` vs each affected HOL4
  constant family (§7.2) was reasoned from kernel typing rules, not
  exercised per constant; the claim "most affected constants are
  monomorphic" is spot-checked (`SUC`, `NUMERAL`, `arithmetic$+`,
  `LENGTH`) rather than exhaustive.
- Whether any `Nitpick_Examples` case *requires* specialization or
  boxing for its verdict rather than for speed (same caveat as
  [m3-preproc §12]).
