# nitpick_preproc.ML — pass-by-pass analysis for the M3/M4 split

Date: 2026-07-16.
Scope: milestone M3 (Kodkod core) of the HOL4 Refute project;
decomposition of Nitpick's HOL preprocessor into an M3 core
(`Refute_ModelFinder_Preproc`) and M4 completion, per PLAN.md §2.2 item 2 and
§4 M3/M4.

Method: full read of `.agent-files/source/nitpick_preproc.ML` (1291
lines); targeted reads of the preprocessing-related parts of
`nitpick_hol.ML` (unfolding, axiom tables, boxing, choice specs,
close_form) and `nitpick.ML` (call site, verdict logic); greps of
`nitpick_nut.ML`, `nitpick_rep.ML`, `nitpick_kodkod.ML`,
`nitpick_scope.ML`, `nitpick_mono.ML`, `nitpick_model.ML` for every
artifact a deferrable pass produces (`FunBox`, `PairBox`, `fun_box`,
`pair_box`, `special_prefix`, `skolem_prefix`, `uncurry_prefix`,
`eval_prefix`, `binarize`). All line numbers are exact against the
snapshots in `.agent-files/source/`. Baseline (treated as verified):
`.agent-files/research/nitpick-implementation.md`.

## Contents

1. [Entry point and pipeline order](#1-entry-point-and-pipeline-order)
2. [Stage A: goal-level term passes](#2-stage-a-goal-level-term-passes)
3. [Stage B: axiom collection](#3-stage-b-axiom-collection-axioms_for_term)
4. [Stage C: `do_middle` (binarize / uncurry / box)](#4-stage-c-do_middle-binarize--uncurry--box)
5. [Stage D: `do_tail` (destroy passes, quantifier massaging)](#5-stage-d-do_tail)
6. [Skolemization in detail](#6-skolemization-in-detail)
7. [Genuine/potential verdict plumbing](#7-genuinepotential-verdict-plumbing)
8. [Invariants assumed by the nut translation](#8-invariants-assumed-by-the-nut-translation)
9. [M3/M4 classification per pass](#9-m3m4-classification-per-pass)
10. [Recommended M3 pass list](#10-recommended-m3-pass-list)
11. [Open design questions (owner-decision candidates)](#11-open-design-questions-owner-decision-candidates)
12. [Things not verified](#12-things-not-verified)

---

## 1. Entry point and pipeline order

Signature (`nitpick_preproc.ML` 11–13):

    val preprocess_formulas :
      hol_context -> term list -> term
      -> term list * term list * term list * bool * bool * bool

Inputs: `hol_ctxt` (all tables and options), `assm_ts` (the
non-definitional assumptions of the goal), `neg_t` (the negated
conjecture, built in `nitpick.ML` 254–255 as `orig_t ==> False` when
`falsify`). Output: `(nondef_ts, def_ts, need_ts,
got_all_mono_user_axioms, no_poly_user_axioms, binarize)`.
`hd nondef_ts` is the preprocessed negated conjecture
(`axioms_for_term` returns `neg_t :: nondefs`, line 1040; consumed as
such in `nitpick.ML` 318–324). Call site: `nitpick.ML` 301–303.

`preprocess_formulas` (1240–1289) runs four stages:

Stage A — on the goal only (1244–1249):

    neg_t |> unfold_defs_in_term hol_ctxt      (nitpick_hol.ML 1662–1871)
          |> close_form                        (nitpick_hol.ML 944–955)
          |> skolemize_term_and_more hol_ctxt max_skolem_depth   (543–643; depth = 3, line 1238)
          |> specialize_consts_in_term hol_ctxt false 0          (720–795)
          |> axioms_for_term hol_ctxt assm_ts                    (883–1040)

Stage B — `axioms_for_term` walks the resulting formula, collecting
`(nondef_ts, def_ts)` and the two verdict booleans. Each collected
axiom is itself unfolded, skolemized (with depth `~1`; see §6) and
specialized inside `add_axiom` (894–900).

Decision points (1250–1257): `binarize` is computed from the
`binary_ints` option plus `may_use_binary_ints` (37–51) /
`should_use_binary_ints` (52–64); `box` is true iff any entry of the
`boxes` option is not `SOME false` (1257) — true under the default
`box = smart` (`nitpick_commands.ML` 41).

Stage C — `do_middle def` (1261–1264), applied to every formula:

    binarize ? binarize_nat_and_int_in_term    (nitpick_hol.ML 908–913)
    #> box ? uncurry_term table                (85–120; table built at 1258–1260)
    #> box ? box_fun_and_pair_in_term hol_ctxt def   (124–275)

Stage D — `do_tail def` (1265–1277), applied to every formula:

    destroy_set_Collect                                    (279–285)
    #> destroy_constrs ? (pull_out_universal_constrs hol_ctxt def   (326–358)
                          #> pull_out_existential_constrs hol_ctxt) (363–391)
    #> destroy_pulled_out_constrs hol_ctxt def destroy_constrs      (393–448)
    #> curry_assms                                         (452–455)
    #> destroy_universal_equalities                        (457–475)
    #> destroy_existential_equalities hol_ctxt             (517–536)
    #> simplify_constrs_and_sels ctxt                      (1044–1087)
    #> distribute_quantifiers                              (1091–1125)
    #> push_quantifiers_inward                             (1143–1234)
    #> close_form
    #> Term.map_abs_vars shortest_name

Application order (1278–1285): `nondef_ts` get `do_middle false`, then
`need_ts` are built (`needs` option, unfolded + `do_middle`; inference
is an unimplemented FIXME, line 1283), then `nondef_ts` get
`do_tail false`, and `def_ts` get `do_middle true #> do_tail true`.
The `def` flag changes equality orientation/coercion behavior in
boxing (141–157, 175) and blocks pull-out under `==>` in defs (334).

Inter-stage dependencies:

- Specialization must precede axiom collection: `axioms_for_term`
  appends `special_congruence_axioms` computed from the `special_funs`
  ref (1037), and `add_axiom` specializes each collected axiom (900).
- `do_middle` must precede `do_tail`: `destroy_pulled_out_constrs`
  and `find_bound_assign` have `PairBox`/`FunBox` cases (418–422,
  487–494) that only fire on boxed terms, and the uncurry table is
  built from the *pre*-`do_tail` formulas (1258–1260).
- The final `close_form` (1276) is needed because pull-out passes and
  specialization introduce schematic `Var`s (289–292, 749–786) that
  `destroy_universal_equalities` may not eliminate; the nut translation
  raises `TERM` on any remaining `Var` (`nitpick_nut.ML` 612).

## 2. Stage A: goal-level term passes

### 2.1 `unfold_defs_in_term` (nitpick_hol.ML 1662–1871)

Not in nitpick_preproc.ML, but the pipeline's first and least optional
pass. On every constant occurrence it:

- normalizes numerals to `numeral_prefix`-named constants (1666–1696);
- rewrites `refl_on top`, non-dependent `Sigma`, ground `distinct`,
  ground-condition `If`, and inlines `Let` by beta (1697–1720);
- consults `ersatz_table` substitutions (1743–1745);
- eliminates case combinators via `optimized_case_def` (1757–1769,
  eta-expanding under-applied ones);
- rejects stale codatatype constructors (1773–1775);
- translates quotient abs/rep (1776–1794) and typedef `Rep` into
  selector applications (1828–1848);
- expands record getters/updates via `optimized_record_get/update`
  (1795–1806);
- leaves equational functions and choice-spec functions folded
  (1849–1851) — they are axiomatized later instead;
- unfolds other defined constants from `def_tables` up to
  `unfold_max_depth = 255` (1653, 1854), except non-`nitpick_unfold`
  definitions whose RHS exceeds `def_inline_threshold_for_booleans =
  60` / `..._non_booleans = 20` (1659–1660, 1861–1863); `wfrec'` is
  always beta-unfolded (1859–1860);
- beta-normalizes the result (`s_beta_norm`, 1869).

Required for M3: yes (HOL4 analog: case constants, records-as-
datatypes, numerals, definition unfolding). The quotient and frac
branches disappear or move to M4.

### 2.2 `close_form` (nitpick_hol.ML 944–955)

Universally closes schematic `Var`s with `Pure.all`, placing each
quantifier at the outermost premise that mentions the variable
(`aux` walks `Pure.imp` spines, 950–953). Trivial to port (HOL4:
close over free variables chosen as "schematic"). Required.

### 2.3 `skolemize_term_and_more` — see §6.

### 2.4 `specialize_consts_in_term` (720–795)

Gated by the `specialize` option (723; default `true`,
`nitpick_commands.ML` 53) and capped at `special_max_depth = 20`
(712). For each application of a defined/equational constant `x` that
is not special, built-in, a constructor, a class operation, or a
choice-spec function (730–737):

1. compute `eligible_args` — arguments whose free vars/bounds are
   "cheap" per `is_special_eligible_arg true` (740–741;
   `nitpick_hol.ML` 1111–1120 compares products of typical
   cardinalities);
2. compute `static_params` — argument positions that every recursive
   call inside the constant's own equational axioms passes through
   unchanged (`static_args_in_term(s)`, 669–699);
3. `fixed_js` = intersection (746); if nonempty, mint a specialized
   constant `nitpick.sp<j>.<name>` (`special_prefix_for`, 708) whose
   axioms are the old axioms with the fixed arguments substituted
   (`specialize_fun_axiom`, 652–667), cache it in the `special_funs`
   ref (782–784) and register the new axioms in `simp_table`
   (`add_simps`, 785; `nitpick_hol.ML` 1959–1961).

`special_congruence_axioms` (824–848) then emits congruence axioms
`args-equal ==> sp_i(..) == sp_j(..)` between differently-specialized
versions of the same constant (`special_congruence_axiom`, 801–822),
skipping constants whose equational spec is surely complete (830;
`nitpick_hol.ML` 2367–2371). These are appended to `def_ts` at 1037.

Consumers of the artifacts: only `nitpick_model.ML` 753–788
(reconstructing user-friendly names from the `special_funs` ref) and
preproc itself. `special_prefix` does not occur in `nitpick_nut.ML`,
`nitpick_rep.ML`, or `nitpick_kodkod.ML` (grep). Deferrable: yes —
`specialize = false` is a supported Isabelle configuration that makes
the pass the identity (723).

## 3. Stage B: axiom collection (`axioms_for_term`, 883–1040)

State: `accumulator = seen constants/frees × (defs × nondefs)`
(891 comment at 890–891). Depth cap `axioms_max_depth = 255` (881,
921–925), guarding cyclic axiom dependencies.

### 3.1 Assumption splitting (852–868, 888–890)

`assm_ts` are partitioned: an assumption of shape `Free f = t` (via
`Pure.eq` or HOL `=`, with `f` not occurring in `t`;
`defined_free_by_assumption`, 852–861) that is the *unique* such
definition of `f` among the assumptions
(`assumption_exclusively_defines_free`, 863–868) is treated as a
definitional axiom for that free variable, added lazily when the free
is first encountered (984–986). All other assumptions are added as
nondef axioms up front (1034).

### 3.2 `add_axiom` normalization (892–911)

Every collected axiom is `unfold_defs_in_term`-ed and skolemized with
depth `~1` (894–895, with the source comment `(* FIXME: why ~1? *)`)
— i.e. no skolem constants are introduced (the guard
`length js <= skolem_depth` at 566 can never hold), but the pass's
side effect of replacing non-wf inductive-predicate constants
(609–633) still applies. Trivial equations are dropped (878, 897).
The axiom is then specialized with the current `depth` (900) and
recursively scanned (`add_axioms_for_term (depth + 1)`, 902).
Classification helpers: `add_maybe_def_axiom` treats implication-free
props as defs (907–909); `add_eq_axiom` treats an equation as
definitional iff its LHS is a constructor pattern
(`is_constr_pattern_formula`, 910–912; `nitpick_hol.ML` 1492–1506).

### 3.3 Per-constant dispatch (913–979)

For a constant `x = (s, T)` not seen and not built-in:

- class constants (`is_of_class_const`): add the `of_class` axiom and
  the class def (926–937) — **Isabelle-only, disappears in HOL4**;
- constructors: nothing (938–939);
- descriptors `The`/`Eps`/`safe_The` renamings: their equational
  axioms as nondefs (940–942);
- equational functions (simp/psimp/inductive;
  `is_equational_fun` = `is_raw_equational_fun orf is_inductive_pred`,
  `nitpick_hol.ML` 1566–1572): `equational_fun_axioms`
  (`nitpick_hol.ML` 2353–2365: simps, else psimps, else the
  fixpoint-derived equation for inductive predicates, else the raw
  definition equationalized) via `add_eq_axiom` (943–945);
- choice-spec functions (`is_choice_spec_fun`, `nitpick_hol.ML`
  1547–1560, fed by the `nitpick_choice_spec` attribute — Isabelle's
  `specification` command): their (nondefinitional!) spec properties
  (946–948);
- typedef `Abs_`/`Rep_` functions: user nondef axioms plus (for funky
  typedefs / `nat`) def-table entries, plus for `Rep`: its mate and
  the `Abs_inverse`/`Rep_inverse` axioms (949–968; `nitpick_hol.ML`
  1963–1972);
- otherwise, if the constant has a definition: its equational axioms
  (971–974); if not: all user axioms mentioning it from
  `nondef_table`, unless `user_axioms = SOME false` (975–978).

### 3.4 Per-type dispatch (992–1026)

`add_axioms_for_type` recurses through `fun`/`prod`/`set`; for
`TFree`/`TVar` it adds monomorphized class axioms for the sort
(`add_axioms_for_sort`, 1012–1026) — **Isabelle-only**; for other
type constructors it adds pure-typedef membership axioms
(`optimized_typedef_axioms`, 1003–1004; `nitpick_hol.ML` 1974–1996),
quotient axioms (1005–1006, M4), and codatatype bisimulation axioms
when `max_bisim_depth >= 0` (1007–1009, M4; `max_bisim_depth` is `~1`
when no `bisim_depth` option is given — `nitpick.ML` 269 folds
`Integer.max` over `bisim_depths` with base `~1`).

### 3.5 Verdict booleans (1027–1040) — exact conditions

- `nondefs` (a `hol_context` field) = `all_nondefs_of ctxt subst`
  (`nitpick.ML` 272; `nitpick_hol.ML` 1353–1358: `Spec_Rules` entries
  with *unknown* rough classification, excluding built-in theories —
  i.e. axiomatizations) minus choice-spec axioms (`nitpick.ML`
  278–279).
- Partition (1027–1028): `mono_nondefs` = those with no hidden
  polymorphism (`null o Term.hidden_polymorphism`, i.e. no schematic
  type variables in the proposition), `poly_nondefs` = the rest.
- If `user_axioms = SOME true`, *all* `mono_nondefs` are added as
  nondef axioms (1036); otherwise only those reachable through
  constants (975–978), and only if `user_axioms <> SOME false`.
- `got_all_mono_user_axioms = (user_axioms = SOME true orelse
  null mono_nondefs)` (1038–1039).
- `no_poly_user_axioms = null poly_nondefs` (1040).

Also folded in here: `evals` become `eval_prefix`-named definitional
equations (875–876, 1029–1030, 1035), displayed as "Evaluated term"
in models (`nitpick_model.ML` 832–835, 1015–1025).

What is Isabelle-specific and disappears in HOL4: sorts/classes
(926–937, 999–1000, 1012–1026 — HOL4 has no type classes), the
`Spec_Rules` classification (HOL4 analog must be designed: theory
axioms via `Theory.axioms_of`-equivalent), hidden polymorphism as the
poly test (with a monomorphic problem per PLAN §3.5,
`no_poly_user_axioms` needs a HOL4 reinterpretation — a polymorphic
*axiom* instantiated at only some instances is still a soundness gap),
quotient types, `Ctr_Sugar` as the constructor source (965–990 —
replace with HOL4 `TypeBase`).

## 4. Stage C: `do_middle` (binarize / uncurry / box)

### 4.1 Binarization (30–64, 1250–1256; hol 908–913)

Decision (1250–1256): `binary_ints = SOME false` forces false;
otherwise binarize iff all formulas pass `may_use_binary_ints`
(37–51: no `Suc` on def LHS positions, no `Abs_Frac`/`Rep_Frac`/
`nat_gcd`/`nat_lcm`/`Frac`/`norm_frac`) and either the user forced
`SOME true` or some formula triggers `should_use_binary_ints` (52–64:
`times`/`divide` at integer type, or a numeral beyond
`binary_int_threshold = 3` (35)). The pass itself is a pure type map
`nat ↦ unsigned_bit word`, `int ↦ signed_bit word`
(`nitpick_hol.ML` 908–913).

Who tests `binarize` downstream: the flag is returned (1288) and
threaded to `formulas_monotonic` (`nitpick.ML` 361),
`ground_types_in_terms` (385), `declarative_axioms_for_data_types`
(543), the scope record (575, 887; `nitpick_scope.ML` 32, 85,
251–371), and selector typing
(`binarized_and_boxed_nth_sel_for_constr`, `nitpick_nut.ML` 682–685;
`nitpick_hol.ML` 930–932, 1000–1011). In every consumer it is a
boolean guard `binarize ? binarize_nat_and_int_in_type`; **`false` is
the trivial path**. Cleanly skippable for M3 (unary only): confirmed.
M3 port should hard-wire `binarize = false` in the result tuple.

### 4.2 Uncurrying (66–120)

Runs only when `box` (1260–1263). `add_to_uncurry_table` (68–80)
records, for every non-built-in, non-constructor, non-selector,
non-`Sigma` constant, the *minimum* number of arguments it is applied
to anywhere in the problem. `uncurry_term` (85–120) then, for each
constant applied to `n >= 2` arguments beyond a prefix of `j` bool
arguments (or `j = 1` for iterator types, 96–100), replaces
`c a1 … an` by `nitpick.unc<n-j>@<j>.c (a1 … a_j) (tuple a_{j+1} … a_n)`
(82–83, 110–114). Purpose: give boxing a pair to box, and reduce
Kodkod relation arity mismatches. Display-side consumer:
`nitpick_model.ML` 789–804 undoes the name mangling. Deferrable with
boxing (it is inseparable from `box` in the pipeline).

### 4.3 Boxing (122–275)

`box_fun_and_pair_in_term` retypes the formula, replacing selected
`fun`/`prod` types by the datatypes `('a,'b) fun_box` / `('a,'b)
pair_box` with constructors `FunBox`/`PairBox` (from `Nitpick.thy`),
so they get their own (small) cardinality. Policy is in
`nitpick_hol.ML`: `is_boxing_worth_it` (872–882: function types in
pair/LHS positions with non-bool body; products in pair/RHS
positions), `should_box_type` (883–886: user `box` option wins),
`box_type` (887–906). The pass:

- boxes quantified-variable types at `Neut` polarity or positive
  existentials (`do_quantifier`, 158–170) — negative universals are
  left unboxed;
- coerces both sides of equations to the smaller type
  (`do_equals`, 171–179; `def` orients toward the LHS type) via
  `coerce_term` (`nitpick_hol.ML` 1274–1315), which inserts
  `FunBox`/`PairBox` constructions and selections;
- retypes descriptors, `converse`/`trancl`, quotient-normal
  constants, constructors (InConstr), selectors/rep-functions (InSel),
  frees, and Vars (in defs, by scanning usage:
  `box_var_in_def`, 141–157);
- at every application whose operator has a boxed function type, it
  unboxes by applying the 0th selector of `FunBox` (233–267).

Can it be cleanly skipped? Yes:

- The whole stage is behind `box` (1257, 1260–1264); `box false`
  (every type mapped to `SOME false`) is a supported user option
  (`nitpick_commands.ML` 41, 74).
- Grep evidence: `FunBox`/`PairBox` do **not** occur in
  `nitpick_nut.ML`, `nitpick_rep.ML`, or `nitpick_kodkod.ML`. They
  occur in `nitpick_hol.ML` only as members of `is_nonfree_constr`'s
  special list (834–837) and inside `coerce_term` (1289, 1309), and in
  `nitpick_model.ML` only in `unarize_unbox_etc_term` (193–196).
  The types `fun_box`/`pair_box` occur only in `nitpick.ML` 376
  (a shallow-finitization test), `nitpick_hol.ML` 422–425, 550,
  892–900, 1295–1296, and nowhere in nut/rep/kodkod (grep).
  Downstream, boxed values ride the *generic* datatype machinery
  (`data_type_constrs` via `Ctr_Sugar`, `nitpick_hol.ML` 965–990),
  so nothing assumes boxes exist — they are just two more datatypes
  when present, absent otherwise.
- Within preproc itself, the only box-conditional logic elsewhere is
  the `PairBox` special case in `destroy_pulled_out_constrs`
  (418–422) and the `FunBox` selector case in `find_bound_assign`
  (487–494) — both dead code when boxing never runs.

Consequences of skipping (M3): higher-order quantification is handled
exactly (no approximation) but scopes for function/pair types are the
full `|dom|^|ran|`-style products, so some problems get slower or hit
`Kodkod`-arity/universe limits earlier; monotonicity-based scope
pruning (M4) is where boxing pays off. This matches PLAN §4 M4
("specialization + boxing complete").

## 5. Stage D: `do_tail`

### 5.1 `destroy_set_Collect` (279–285)

Rewrites `t1 ∈ Collect t2` to `t2 t1`, recursively. Cheap; note the
nut translation independently handles `Collect` (identity,
`nitpick_nut.ML` 521) and `Set.member` (as application, 520), so this
is a simplification, not a hard requirement. Keep in M3 (trivial).

### 5.2 Constructor pull-out (289–391)

Goal: name every "heavy" constructor application with a fresh
variable so 5.3 can turn it into discriminator/selector constraints.
`has_heavy_bounds_or_vars` (294–299): the application contains ≥ 2
distinct Vars/bounds, or one of function/set/pair type.
`pull_out_constr_comb` (301–318) replaces a fully-applied constructor
combination `C t̄` (non-fun/set result type, no loose bounds above the
current binder `level`) with a fresh `Var` named
`nitpick.v<n>` (`val_var_prefix`, 289; `fresh_value_var`, 291–292),
remembering it in `seen`.

- `pull_out_universal_constrs hol_ctxt def t` (326–358): operates on
  the top-level `==>`/`==`/`=`/`-->` skeleton (not under `Ex`), then
  prepends the equations `?v_i == C t̄_i` as premises
  (`equations_for_pulled_out_constrs`, 320–324; `Logic.list_implies`,
  356–357). In defs, RHS of equations and `==>` bodies are exempt
  (334, 350–351).
- `pull_out_existential_constrs` (363–391): inside `∃x. φ[C t̄]`
  produces `∃x v̄. (⋀ v_i = C t̄_i) ∧ φ[v̄]` (368–377, using
  `mk_exists`, 360–361).

### 5.3 `destroy_pulled_out_constrs hol_ctxt axiom strong` (393–448)

`axiom` = is this a def; `strong` = the `destroy_constrs` option
(passed at 1269; default true, `nitpick_commands.ML` 52). Walks
equations under `==`/`=`/`==>`/`-->`; for an equation `t1 = C t̄`
(trying both orientations, 443) where `C` is a constructor, `Pair`,
or `Suc` at `nat` and fully applied (423–430):

    t1 = C u_0 … u_{n-1}
      ⟿  let l = t1 in
            discr_C l ∧ (u_0 = sel_C_0 l) ∧ … ∧ (u_{n-1} = sel_C_{n-1} l)

via `s_let` (433–437; `nitpick_hol.ML` 1127–1134 inlines the let when
cheap or the bound term is cheap), `discriminate_value` and
`select_nth_constr_arg`; the selector equations are recursively
destroyed (`sel_eq`, 445–447). Example (`nat list`):

    xs = Cons y ys   ⟿   nonempty xs ∧ y = hd xs ∧ ys = tl xs

(concretely, discriminator `nitpick.discr.Cons` and selectors
`nitpick.sel0.Cons`/`nitpick.sel1.Cons`). Special cases: in axioms,
`t = ?v` with `?v` occurring once becomes `True` (413–415, garbage
collection of unused pulled-out values); the `PairBox (fst ?v) (snd
?v)` identity becomes `True` (417–422). With `strong = false` the
rewrite fires only when *both* sides are constructor patterns
(410–411) — so even `destroy_constrs = false` keeps definitional
pattern-matching equations in discr/sel form. The `careful` flag
(premise positions in axioms) protects induction-like axiom premises
from being destroyed (398–405, 431–432: LHS Vars must be
`nitpick.v`-prefixed).

Dependency: assumes 5.2 pulled heavy constructor terms out (it only
does something useful on equations, and the `val_var_prefix` test at
432 refers to 5.2's variables); runs unconditionally even when 5.2 is
disabled (1269).

### 5.4 `curry_assms` (452–455)

`(A ∧ B) ==> C ⟿ A ==> B ==> C`. Prepares 5.5, which walks only
`Pure.imp` spines.

### 5.5 `destroy_universal_equalities` (457–475)

In a premise spine, a premise `?z = t'` (either `==` or HOL `=`,
either orientation; 463–467) with `?z` not occurring in earlier
premises nor in `t'` is eliminated by substituting `t'` for `?z` in
the conclusion (469–474). This consumes the equations introduced by
5.2 at the universal level.

### 5.6 `destroy_existential_equalities` (517–536)

`gather` collects maximal `∃`-clusters (530–535); `kill` (519–528)
searches the conjuncts for an assignment `Bound j = t` with no
occurrence of `Bound j` in `t` (`find_bound_assign`, 477–502, which
also recognizes the boxed form `FunBox-sel (Bound j) = t` and
re-wraps `t` in `FunBox`, 487–494), substitutes it away
(`subst_one_bound`, 504–515) and drops the quantifier;
`SOME (_, [])` — the equation was the only conjunct — yields `True`
(522). This consumes 5.2's existential equations and one-point rules
generally.

### 5.7 `simplify_constrs_and_sels` (1044–1087)

Peephole: `Rep_Frac (Abs_Frac t)` and vice versa cancel (1050–1055,
M4/frac only); `C (sel_C_0 t) … (sel_C_{n-1} t) ⟿ t` (1057–1070);
`sel_C_k (C t_0 … t_n) ⟿ t_k` for free constructors without pair-typed
arguments (1071–1080). Cleans up redundancy created by 5.3/5.6.

### 5.8 `distribute_quantifiers` (1091–1125)

`∀x.(φ∧ψ) ⟿ (∀x.φ)∧(∀x.ψ)`; `∀x.¬φ ⟿ ¬(∃x.φ)`; `∃x.(φ∨ψ)` splits;
`∃x.(φ⟶ψ) ⟿ (∀x.φ) ⟶ (∃x.ψ)`; `∃x.¬φ ⟿ ¬(∀x.φ)`; vacuous quantifiers
dropped (1102–1104, 1119–1121).

### 5.9 `push_quantifiers_inward` (1143–1234)

For each maximal same-quantifier cluster over an n-ary connective
(`strip_any_connective`), chooses a variable ordering minimizing the
estimated Kodkod cost (product of `typical_card_of_type` for
variables scoped over each subformula): exhaustive over all
permutations for clusters ≤ `quantifier_cluster_threshold = 7`
(1141, 1194–1198), otherwise a greedy heuristic credited to Claessen
& Sörensson's MODEL 2003 paper (1137–1140, 1183–1193). Rebuilds the
term quantifying each variable only over the conjuncts/disjuncts that
use it (`build`, 1212–1230). Pure optimization; semantics-preserving.
Depends on 5.8 having distributed quantifiers to expose clusters.

## 6. Skolemization in detail

`skolemize_term_and_more hol_ctxt skolem_depth` (543–643), called
with `max_skolem_depth = 3` (1238) on the goal and `~1` on collected
axioms (895).

Algorithm (`aux ss Ts js skolemizable polar t`, 547): a polarity-
tracking descent (`Pos` initially, 643; flipped under `Not`, `implies`
LHS, `Pure.imp` LHS — 586–588, 594–595, 604–606; `Neut` for arguments
of applications, 636–638). State: `ss`/`Ts` = names/types of
enclosing *unskolemized* quantifiers, `js` = de Bruijn indices of
those quantifiers, `skolemizable` = false once inside an application
argument (637) or after crossing a higher-order-typed binder
(580–581).

At a quantifier (`do_quantifier`, 549–581):

- vacuous binder: dropped (550–551);
- a *positive existential* — `is_positive_existential polar quant_s`
  (23–25): `Ex` at `Pos`, or `All`/`Pure.all` at `Neg` — with
  `skolemizable` and `length js <= skolem_depth` (i.e. at most 3
  enclosing universals): replaced by a skolem constant

      sko_s = skolem_prefix_for (length js) j ^ abs_s
            = "nitpick.sk<k>@<j>." ^ abs_s            (540–541)

  where `k` = number of enclosing universals it depends on, `j` =
  running index `length (!skolems) + 1` (554), and `abs_s` is the
  bound variable's name. The pair `(sko_s, ss)` — the names of the
  enclosing universals — is pushed onto the `skolems` ref (559). The
  body is beta-applied to `sko_t = sko_s $ Bound … Bound` (560–561);
  with dependencies, the substitution is shared via
  `Let sko_t (λx. body)` (565–569).
- otherwise the quantifier is kept and `js` is extended (576–581).

The "and_more" part (609–633): a non-wf, non-equational inductive
predicate constant is replaced according to polarity — positive
occurrences by the unrolled predicate
(`unrolled_inductive_pred_const`, `nitpick_hol.ML` 2288ff), negative
occurrences by a `nitpick.lbfp.`/`nitpick.ubfp.` constant
(fixpoint-bounding approximation), `Neut` occurrences by a
conjunction/disjunction of both (622–632). This branch is M4
(inductive predicate unrolling / star trick); in M3 scope
(wf-recursive functions only) `is_well_founded_inductive_pred` (612)
or simply the absence of raw inductive predicates keeps it dead.

Display of skolems in models (verified in `nitpick_model.ML`):
`const_format` decodes `sk<k>@<j>` to format `[k, arity-k]`
(683–688); `user_friendly_const` looks the constant up in the
`skolems` ref and rebuilds a lambda over the enclosing universals'
names, so `nitpick.sk1@2.y` with `ss = ["x"]` displays as
`λx. y` (821–831). Model output puts skolems in their own "Skolem
constant" block, gated by `show_skolems` (1013–1014, 1024). In the
nut/rep layer, `is_skolem_name` (`nitpick_nut.ML` 328–331, testing
any `name_sep` component for the prefix) forces a *non-opt* (total)
representation for skolem constants (`nitpick_nut.ML` 661–665) —
a soundness point the port must keep: skolem witnesses must be total.

Required for M3: yes (minus the inductive-pred branch). Genuine
verdicts on goals with positive existentials depend on it, and the
`sound` problem construction assumes existentials at the top were
skolemized away where possible.

## 7. Genuine/potential verdict plumbing

- `axioms_for_term` computes `got_all_mono_user_axioms` and
  `no_poly_user_axioms` (1038–1040; exact conditions in §3.5).
- `nitpick.ML` 304–305: `got_all_user_axioms` = conjunction.
- `nitpick.ML` 628–631:

      genuine_means_genuine =
        got_all_user_axioms andalso none_true wfs andalso
        sound_finitizes andalso total_consts <> SOME true andalso
        codatatypes_ok

  A SAT model from a *sound* problem is reported "genuine" if
  `genuine_means_genuine`, else "quasi genuine" (634–643) with a
  retry hint listing which knob broke soundness, including
  `user_axioms "true"` when `not got_all_mono_user_axioms`
  (653–679); models from *unsound* problems are "potentially
  spurious" (637, and the sound/unsound pairing at 451–592,
  712–771).

For M3, the preprocessor must therefore return the two booleans; with
monomorphic input (PLAN §3.5) `no_poly_user_axioms` is a design
decision (§11 Q4), and `got_all_mono_user_axioms` needs a HOL4 notion
of "user axioms" (theory axioms that are not definitions).

## 8. Invariants assumed by the nut translation

Verified against `nut_from_term` (`nitpick_nut.ML` 423–620):

- **No schematic Vars** — `(Var _, []) => raise TERM` (612). Ensured
  by `close_form` at 1246 and again at 1276. Hard invariant.
- **Unfolding happened** — nut has no cases for case combinators,
  record get/update, `Let`-as-definition, un-normalized numerals
  (600–601 expects `numeral_prefix` constants), quotient abs/rep, or
  `wfrec`; such constants would fall through to `ConstName` (609) and
  be *unconstrained* (spurious models). Hard invariant in practice.
- **Constructors need NOT be fully applied** — `do_construct`
  eta-expands (463–471). Quantifiers/`Let` applied to non-`Abs`
  arguments are eta-expanded too (476–477, 492–497, 512–513).
  Nested/argument-position abstractions are fine (`Lambda` nut,
  615–617). So eta/beta normalization is a quality concern, not a
  correctness invariant; the pipeline's beta-normalization lives in
  `s_betapply(s)`/`s_beta_norm` used by unfold (1869), uncurry (88),
  skolemization (566, 637) etc.
- **Set comprehensions/membership** are handled natively (520–521),
  so 5.1 is an optimization.
- **Function-typed equalities** at formula positions are expanded by
  nut itself into ∀-quantified pointwise equations (430–448); defs
  (`DefEq`) are kept whole. The preprocessor does not need to
  extensionalize the goal (only simp rules, via `equationalize_term`,
  `nitpick_hol.ML` 1875–1907).
- **Prop skeleton**: `Pure.all/imp/conjunction/Trueprop` all handled
  (474–483); `curry_assms`' output shape is convenient, not required.
- `hd nondef_ts` must be the negated conjecture (`nitpick.ML`
  318–324 prints it as such; the sound/unsound machinery treats
  `tl nondef_ts` as axioms).

## 9. M3/M4 classification per pass

| # | Pass (lines) | M3? | Rationale / consumers |
|---|---|---|---|
| A1 | `unfold_defs_in_term` (hol 1662–1871) | **M3 (required)** | nut has no case/record/def machinery (§8); HOL4 version drops quotient/frac branches |
| A2 | `close_form` (hol 944–955) | **M3 (required)** | nut rejects Vars (nut 612) |
| A3 | `skolemize_term_and_more` (543–643) minus 609–633 | **M3 (required)** | genuine verdicts on ∃-goals; skolem display (model 683–688, 821–831); total rep (nut 661) |
| A3' | inductive-pred unroll/lbfp/ubfp branch (609–633) | M4 | needs `unrolled_inductive_pred_const`, iterator types, `star_linear_preds` |
| A4 | `specialize_consts_in_term` (720–795) + `special_congruence_axioms` (801–848) | M4 | `specialize=false` is the identity (723); no consumer in nut/rep/kodkod (grep §4.3); only model display 753–788 |
| B | `axioms_for_term` (883–1040) minus class/sort (926–937, 1012–1026), quot (1005–1006), bisim (1007–1009) | **M3 (required)** | produces def/nondef split + verdict booleans; classes/sorts vanish in HOL4 |
| B' | choice-spec handling (946–948; hol 1541–1564) | decide (§11 Q1) | HOL4 `new_specification` is common; without it such constants get their spec via the generic nondef path only if surfaced as user axioms |
| C1 | binarization (30–64, 1250–1256) | M4 | boolean-gated everywhere (§4.1); M3 returns `binarize=false` |
| C2 | uncurrying (66–120) | M4 (with boxing) | only runs when `box` (1260–1263); display-only consumer (model 789–804) |
| C3 | boxing (124–275) | M4 | `box=false` supported; zero grep hits in nut/rep/kodkod (§4.3) |
| D1 | `destroy_set_Collect` (279–285) | M3 (keep, trivial) | optimization; nut handles Collect anyway |
| D2 | pull-out constrs (289–391) | **M3 (required)** | core of the SUA/selector encoding for datatypes; gated by `destroy_constrs` (default true) |
| D3 | `destroy_pulled_out_constrs` (393–448) | **M3 (required)** | discr/sel rewriting; definitional pattern equations depend on it even when `destroy_constrs=false` (1269, 410–411) |
| D4 | `curry_assms` (452–455) | **M3** | feeds D5 |
| D5 | `destroy_universal_equalities` (457–475) | **M3** | consumes D2's Var equations |
| D6 | `destroy_existential_equalities` (517–536) | **M3** | consumes D2's ∃ equations (one-point rule); drop the FunBox case (487–494) until M4 |
| D7 | `simplify_constrs_and_sels` (1044–1087) | **M3** | cleanup for D3/D6 output; drop frac cases (1050–1055) |
| D8 | `distribute_quantifiers` (1091–1125) | **M3** | exposes clusters for D9 |
| D9 | `push_quantifiers_inward` (1143–1234) | **M3** | major Kodkod-cost lever; self-contained |
| D10 | final `close_form` + `map_abs_vars` (1276–1277) | **M3 (required)** | Var invariant (§8) |
| — | `needs`/`need_ts` (1279–1283) | M4 (or never) | `needs` defaults NONE; inference unimplemented (FIXME 1283) |
| — | `evals` (875–876, 1029–1035) | optional, cheap | nice for demos; model 832–835 |

## 10. Recommended M3 pass list

Exactly Isabelle's pipeline under the supported configuration
`specialize=false, box=false (all types), binary_ints=false,
needs=NONE, evals=[], max_bisim_depth=~1, wfs all-true-or-proved,
no raw inductive predicates` — every deferral corresponds to an
existing option value or empty input, so the subset is a
configuration of the original tool, not a novel pipeline:

1. `unfold_defs_in_term` (HOL4: TypeBase case constants, records as
   datatypes, numerals, `nitpick_unfold`-style def table, ersatz
   table analog, inline thresholds 60/20, depth cap 255).
2. `close_form`.
3. `skolemize_term_and_more` with depth 3; the constant branch
   reduced to "wf-recursive constants pass through"; keep the
   `skolems` ref protocol (name `sk<k>@<j><sep><name>`, enclosing-
   universal name list) so model display and `is_skolem_name`
   totality work.
4. `axioms_for_term` with: def/nondef assumption split (852–868);
   `add_axiom` = unfold + skolemize(no-consts) + trivial-eq filter
   (skip the specialize step); per-constant dispatch reduced to
   {constructor, descriptor, equational fun, typedef abs/rep,
   defined, undefined-user-axioms}; per-type dispatch reduced to
   {fun/prod/set recursion, pure-typedef membership axiom}; depth cap
   255; compute `got_all_mono_user_axioms`/`no_poly_user_axioms` per
   §3.5 with the HOL4 reinterpretation from §11 Q4.
5. `do_middle` = identity; return `binarize = false`.
6. `do_tail` = D1–D10 in the exact order of 1265–1277, with the
   frac/`FunBox`/`PairBox` sub-cases omitted.

What each deferred pass requires when it lands in M4:

- specialization: `special_funs` ref, `add_simps` mutation of
  `simp_table`, congruence axioms appended to `def_ts` (1037),
  `nitpick_model` name reconstruction (753–788).
- boxing+uncurrying: `fun_box`/`pair_box` datatypes and
  `FunBox`/`PairBox` constructors in the support theory (Nitpick.thy
  analog), `coerce_term`, `box_type` policy, unboxing in model
  reconstruction (model 193–196), the `PairBox`/`FunBox` cases in D3
  and D6 (418–422, 487–494), shallow-finitization test
  (`nitpick.ML` 376).
- binarization: `word`/`unsigned_bit`/`signed_bit` theory support,
  `binarize` threading through scope/nut/mono (§4.1).
- inductive predicates: skolemize branch 609–633, wf cache
  (hol 2107–2165), unrolled/base/step constants (hol 2260–2320),
  iterator types, model display 805–816.
- codatatype bisim: `codatatype_bisim_axioms` (1007–1009),
  `bisim_depth` option, `codatatypes_ok` verdict input
  (`nitpick.ML` 631).

Coherence evidence: (a) every skip point is an existing option gate
(723; 1250–1257; 1260–1264) or empty-input degenerate case (1007
`max_bisim_depth >= 0`; 1279–1283 `needs`); (b) greps show no
downstream module requires the skipped passes' artifacts (§4.1, §4.3,
§2.4); (c) the retained do_tail chain has no reference to any skipped
pass except the dead boxed-term sub-cases noted above.

## 11. Open design questions (owner-decision candidates)

1. **Choice specs in M3 or M4?** Isabelle routes `specification`
   constants around unfolding (hol 1849–1851) and axiomatizes them
   from `nitpick_choice_spec` (946–948). HOL4's `new_specification`
   is pervasive (even `hd`/`tl`-style constants can be spec-defined).
   Options: (a) M3 treats spec constants via the generic
   user-axiom path (soundness preserved — spec axioms are nondef, so
   models remain sound but verdicts may degrade to potential);
   (b) port the choice-spec table in M3. Recommend (a) for M3 with
   the table in M4, but this affects the acceptance corpus.
2. **Axiom-side skolemize depth `~1`** (895, source FIXME): replicate
   the exact behavior (no skolem constants in axioms) or use 0? The
   observable difference is only via the inductive-pred branch (M4)
   and `s_conj`/`s_disj` simplification; recommend replicating `~1`.
3. **`destroy_constrs` as a user option** in M3, or hard-wired true?
   The `strong=false` path (410–411) must still exist internally if
   the option is kept (D3 runs unconditionally).
4. **HOL4 semantics of the verdict booleans.** With monomorphic input
   (PLAN §3.5), what plays the role of `poly_nondefs` — polymorphic
   theory axioms whose relevant instances may be missed by
   monomorphization? And what enumerates "user axioms" (HOL4 has no
   Spec_Rules; candidates: `Theory.axioms` of the ancestry minus
   definitional axioms)? This directly gates `genuine` vs
   `quasi genuine` per §7 and the no-spurious-verdicts memory rule.
5. **Uncurrying without boxing?** Isabelle couples them (both behind
   `box`). If M3 Kodkod arities become a problem for wide curried
   functions, uncurrying alone could be pulled into M3 — but that
   diverges from a supported Isabelle configuration. Recommend: keep
   coupled, defer both.
6. **`evals` support in M3?** Cheap (one equation per term, 875–876)
   and useful for demo acceptance; needs the `eval_prefix` display
   path (model 832–835) and the nut/kodkod eval hook
   (`is_eval_name`, nut 333–335, kodkod 819).
7. **Records:** Isabelle special-cases record get/update in unfolding
   (1795–1806) because its records are not plain datatypes. HOL4
   records *are* datatypes with auto-defined accessors/fupds —
   decide whether plain definitional unfolding of
   accessor/fupd constants suffices (likely yes) or whether an
   `optimized_record_get/update` analog is needed for nested-record
   performance.
8. **`Suc`/`Pair` in D3** (429–430): the discr/sel rewriting treats
   `Suc` and `Pair` as constructors. For HOL4's unary-nat encoding
   the analog constant set must be fixed early (interacts with the
   scope/rep design for `num`).

## 12. Things not verified

- Runtime behavior (no Isabelle session was run); everything above is
  static source analysis.
- `nitpick_mono.ML` internals: asserted only via grep that it does not
  mention `FunBox`/`PairBox`/`special_prefix` textually
  (its mtype calculus takes the *types* as given, including boxed
  ones, but M4 owns that interaction).
- The exact effect of skipping boxing on Kodkod solve times for the
  M3 acceptance corpus (performance claim in §4.3 is reasoning, not
  measurement).
- `optimized_record_get/update` internals (hol, not read in full) —
  cited only as the record path of unfolding.
- Whether any `Nitpick_Examples` test *requires* specialization or
  boxing for a verdict (as opposed to speed); the M3 acceptance set in
  PLAN §4 (hd/tl non-theorems, tree properties) does not appear to,
  but this was not exhaustively checked against the examples corpus.
