# M4 research: codatatypes + bisimulation, quotient types, and raw typedefs across the MF pipeline

Date: 2026-07-19.
Milestone: M4 (Nitpick depth), type-package integrations deferred from M3.

**Method.** Read directly: `.agent-files/source/nitpick_hol.ML`,
`nitpick_preproc.ML`, `nitpick_scope.ML`, `nitpick_nut.ML`,
`nitpick_kodkod.ML`, `nitpick_model.ML`, `nitpick.ML`,
`nitpick_commands.ML`, `Nitpick.thy` (targeted, line refs per file);
the Isabelle2025-2 distribution at `~/.local/opt/Isabelle2025-2`
(grep for `register_codatatype` over all of `src/HOL`,
`Nitpick_Examples/{Manual,Typedef}_Nits.thy`, the Nitpick manual
`src/Doc/Nitpick/document/root.tex`); this repository:
`src/coalgebras/{llist,stream,ltree,itree,itreeTau,lbtree,path}Script.sml`,
`src/quotient/src/{quotient.sml,quotientScript.sml}`,
`src/rational/ratScript.sml`, `src/postkernel/Theory.sml`,
`src/1/Drule.sml`, and every `src/HolRefute/Refute_ModelFinder*.sml`
plus `Refute_Core.sml`, `refuteScript.sml`. Baseline treated as
verified: `m3-nitpick-hol.md` (§5 registries), `m3-model.md` (§3, §12),
`m3-kodkod-translation.md`, `m3-scope-rep-nut.md`, PLAN.md §2.2/§3.4/§3.5,
PLAN_M3.md. The TAP 2010 paper
(`.agent-files/papers/blanchette-tap2010-relational.txt`) is the
semantic reference for SUA/SUB. Every claim carries a file:line
citation against the snapshots/repo; nothing is guessed.

## Contents

1. [Codatatypes in Isabelle Nitpick](#1-codatatypes-in-isabelle-nitpick)
2. [Quotient types in Isabelle Nitpick](#2-quotient-types-in-isabelle-nitpick)
3. [Typedefs: Isabelle handling and the HOL4 analog](#3-typedefs-isabelle-handling-and-the-hol4-analog)
4. [HOL4 assets: src/coalgebras and src/quotient](#4-hol4-assets-srccoalgebras-and-srcquotient)
5. [HolRefute M3 stubs M4 must activate](#5-holrefute-m3-stubs-m4-must-activate)
6. [Config surface](#6-config-surface)
7. [Open design questions / owner-decision candidates](#7-open-design-questions--owner-decision-candidates)

---

## 1. Codatatypes in Isabelle Nitpick

### 1.1 The registration API and its store

The registry is one field of Nitpick's `Generic_Data`
(nitpick_hol.ML:284–296, tagged `FIXME: Get rid of 'codatatypes'`):

```
codatatypes : (string * (string * (string * typ) list)) list
              (* tyop name ↦ (case-constant name,
                              constructors as (name, typ) pairs) *)
```

`register_codatatype_generic coT case_name constr_xs`
(nitpick_hol.ML:641–655):

- repairs each constructor type against `coT`'s arguments
  (`repair_constr_type` 603–604, via `Ctr_Sugar.mk_ctr`);
- validates: `coT`'s args are **distinct TFrees**, tyop is **not
  `fun`** and **not interpreted** (646–651, else `raise TYPE`);
- `AList.update` keyed on the tyop *name* (652–653) — one entry per
  type operator, later registration wins.

Wrappers: `register_codatatype` (658–659, morphism ignored),
`register_codatatype_global` (661–662),
`unregister_codatatype{,_global}` = registering `""`/`[]` (664–670).
Theory-level convenience re-export:
`Nitpick.register_codatatype : typ -> string -> (string * typ) list
-> theory -> theory` (nitpick.ML:64–66, 149–150).

### 1.2 Recognition and constructor lookup

- `is_raw_codatatype ctxt s` (672–674): BNF `fp_sugar_of` reports
  `Greatest_FP` — i.e. any `codatatype`-command type is recognized
  *without registration*.
- `is_registered_codatatype` (676–678): registry entry with nonempty
  constructor list.
- `is_codatatype` = raw ∨ registered (680–682).
- `is_registered_type` = frac ∨ registered codatatype (684–686). This
  predicate makes registration **override** every other
  classification: `is_quot_type` excludes registered types (692–694),
  `is_quot_abs_fun`/`is_quot_rep_fun` exclude them (762–774),
  `is_pure_typedef` excludes codatatypes (696–701). A registered
  codatatype that is *implemented* as a typedef or quotient is thus
  treated purely as a codatatype.
- Constructors: `uncached_data_type_constrs` (965–990) consults the
  registry **first** (969–970, instantiating via
  `repair_constr_type T`), then frac types, then `Ctr_Sugar`
  (978–980 — this arm serves raw codatatypes), then quotients/
  typedefs/`ind`. Memoized per `hol_ctxt` in `constr_cache`
  (992–998).
- `is_registered_coconstr` (821–832) tests a constant against the
  registry; coconstructors are **nonfree** constructors
  (`is_nonfree_constr` 834–841) but not free (`is_free_constr`
  844–848). Constructors of a registered type that are *not* among
  the registered ones are "stale" (`is_stale_constr` 850–852) and
  make `unfold_defs_in_term` fail with `NOT_SUPPORTED
  "(non-co)constructors of codatatypes"` (1773–1775).
- The registered case constant feeds `case_const_names` with arity =
  number of registered constructors (1466), so user `case`
  expressions over the codatatype are translated by the standard
  `optimized_case_def` path.

**Default registrations in the distribution: none.** A grep for
`register_codatatype` over `~/.local/opt/Isabelle2025-2/src/HOL`
finds only the API itself and an unrelated
`register_codatatype_extra` inside
`Tools/BNF/bnf_gfp_grec_sugar.ML:145,286`. `HOL/Library/Stream.thy`,
lazy lists, etc. are `codatatype`-command types picked up by the
*raw* path; `Nitpick_Examples/Manual_Nits.thy:205` declares
`codatatype 'a llist = LNil | LCons 'a "'a llist"` and nitpicks it
with zero registration calls. So in modern Isabelle the registration
API is purely a hook for types that are *morally* codatatypes but
not produced by the BNF package — exactly HOL4's situation for every
type in `src/coalgebras`.

### 1.3 SUB: the axiom set (drop acyclicity, add bisimilarity)

For datatypes Nitpick emits SUA (Selector consistency + Uniqueness +
Acyclicity + partition; TAP 2010 §5). For codatatypes the *shared*
axioms stay and acyclicity is replaced by bisimilarity ("SUB"):

**Dropped on the Kodkod side** (all keyed on
`is_data_type_acyclic ({co = false, deep = true, ...})`,
nitpick_kodkod.ML:58–59):

- NFA construction skips `co = true` specs
  (`nfa_entry_for_data_type`, 1492–1493), so codatatypes contribute
  no acyclicity axioms (1540–1548) and no SCC edges;
- datatype symmetry breaking filters to acyclic dtypes only
  (`sym_break_axioms_for_data_types`, 1748);
- the per-selector cycle-breaking *bound* optimization for
  self-recursive constructors applies only to acyclic dtypes
  (`bound_for_sel_rel`, 410–417 — codatatypes get the plain upper
  bound so a selector may point anywhere, cycles included).

Everything else is shared: `sel_axioms_for_data_type`,
`uniqueness_axioms_for_data_type`, `partition_axioms_for_data_type`
(`other_axioms_for_data_type`, 1870–1879).

**Added, on the HOL side, in preprocessing** — this is the key
architectural fact: the bisimilarity axioms are ordinary HOL
formulas injected by the axiom collector, *not* special Kodkod
constructs. `add_axioms_for_type` (nitpick_preproc.ML:992–1013)
does, per ground type occurring in the problem:

```
if is_pure_typedef T  then add_maybe_def_axiom (optimized_typedef_axioms)
else if is_quot_type T then add_def_axiom (optimized_quot_type_axioms)
else if max_bisim_depth >= 0 andalso is_codatatype T
                      then add_maybe_def_axiom (codatatype_bisim_axioms)
```

(nitpick_preproc.ML:1003–1010; `max_bisim_depth` is the max of the
user's `bisim_depth` list, nitpick.ML:269).

### 1.4 `codatatype_bisim_axioms` (nitpick_hol.ML:2027–2062)

For codatatype `T` with constructors `xs`, iterator type
`iter_T = bisim_iterator`:

- `n_var_minus_1` = `safe_The (λm. Suc m = n)` (2034–2036) — the
  predecessor, expressed with the `safe_The` ersatz so that `n = 0`
  yields unknown rather than junk. NB `suc_const iter_T` is
  `Const ("Suc", iter_T --> iter_T)` (963) and `zero_const iter_T`
  likewise (962) — Isabelle happily makes ill-sorted `Const`s;
  Suc/0 at iterator types are translated by the generic built-in
  `Suc`/`zero` machinery over the iterator's atom range
  (nitpick_nut.ML:529–530 turns any built-in `Suc` into
  `Cst (Suc, T, Any)`).
- `nth_sub_bisim x n nth_T` (2040–2044): for the n-th argument of
  constructor `x`, relate `sel^x_n x_var` and `sel^x_n y_var` by
  `bisim (n−1)` **if `nth_T` is itself a codatatype**, by `=`
  otherwise (functions, plain datatypes, tyvars all use equality).
- `case_func x` (2045–2052): λ-abstraction over `x`'s argument types
  whose body is `discr_x(y_var) ∧ ⋀_n nth_sub_bisim x n` — i.e. "y
  is built by the same constructor and corresponding arguments are
  related".
- Axiom 1 (2054–2057):
  `(n = 0 ∨ case x_var of C_i → case_func C_i) ⟹ bisim n x_var y_var`
  where the case is assembled by `optimized_case_def` and β-applied
  to `x_var` (2056). So `bisim` is axiomatized from below: it
  *contains* depth-bounded bisimilarity.
- Axiom 2 (2058–2060):
  `bisim bisim_iterator_max x_var y_var ⟹ x_var = y_var`.

Both become `Trueprop`s (2061). Since `bisim` gets a **non-Opt
(total) representation** (nitpick_nut.ML:661–665: `bisim` and
`bisim_iterator_max` are forced to `best_non_opt_set_rep_for_type`),
the two implications together force: any two distinct atoms of a
codatatype must be distinguishable within `bisim_depth` unfoldings.
This is the paper's SUB "structured objects up to bisimilarity"
encoding — finite subterm-closed *and cycle-allowing* substructures
whose distinct elements are non-bisimilar (TAP 2010, §5.2/Thm.).

`bisim_iterator_max` is bound to exactly the top atom of the
iterator range: `bound_for_plain_rel` special-cases
`nick = bisim_iterator_max` to `[single_atom (k − 1 + j0)]`
(nitpick_kodkod.ML:309–316). `bisim_iterator` counts as an
"asymmetric non data type" (nitpick_scope.ML:97–98 via
`is_iterator_type`, nitpick_hol.ML:504) so its atoms never share
offsets with other types.

### 1.5 `bisim_depth` as a scope dimension

`scope` carries `bisim_depth : int` (nitpick_scope.ML:30–37, 83–90).
Plumbing:

- Each value `d` in the user's `bisim_depths` list becomes a
  cardinality candidate `d + 1 (min 0 clamp)` for the type
  `bisim_iterator` in `block_for_type` (nitpick_scope.ML:262–263) —
  the iterator type behaves like any scope row and multiplies scopes.
- `repair_iterator_assign` caps the iterator card at the **sum of
  the codatatype cards** in the same scope (343–347) — that is why
  the manual's example output shows `bisim_depth` tracking `card`
  (root.tex:987–995: card 1…10 with bisim_depth 0…9 despite the
  default 9).
- `scope_from_descriptor` recovers
  `bisim_depth = card_of_type card_assigns bisim_iterator − 1`
  (489); `card_of_type` returns 0 for an absent `bisim_iterator`
  row (nitpick_hol.ML:1028), i.e. `bisim_depth = −1` whenever no
  bisim axioms were generated (the type then never occurs in the
  problem).
- Scope printing shows the `bisim_depth =` component unless it is
  −1 and no codatatype is in play (170–173).
- The `co` flag of `data_type_spec` is set from `is_codatatype`
  (450) and `add_constr_spec` receives `acyclic = not co` (470),
  which disables the "lone base constructor is total/exclusive"
  optimization for codatatypes (417–418).

### 1.6 Nitpick.thy scaffolding (exact definitions)

Nitpick.thy:17–31:

```
typedecl bisim_iterator                                   (line 21)
consts
  bisim :: "bisim_iterator ⇒ 'a ⇒ 'a ⇒ bool"              (line 28)
  bisim_iterator_max :: bisim_iterator                    (line 29)
  Quot :: "'a ⇒ 'b"                                       (line 30)
  safe_The :: "('a ⇒ bool) ⇒ 'a"                          (line 31)
```

All are bare `consts`/`typedecl` — **no defining axioms in the
theory**; their entire semantics is the per-problem axioms of §1.4
(resp. §2). They are hidden after setup (`hide_const` line 230,
`hide_type` line 235). For display, `bisim_iterator` is
"uniterized" to `nat` (nitpick_hol.ML:433) and its atoms print as
naturals (nitpick_model.ML:525–526).

### 1.7 Model side: ω display and the `bisimilar_values` recheck

Reconstruction (`term_for_atom` datatype branch,
nitpick_model.ML:530–612):

- while reconstructing a codatatype value the pair `(T, j)` is
  pushed on `seen` (574); if the same `(T, j)` is hit again the
  cycle is cut with a fresh variable (`cyclic_var()`, 536–537,
  565–567);
- after building the body `t`, if the cyclic variable occurs in it
  the value is displayed as
  `The (λω. ω = t[ω])` (596–608; binder name
  `cyclic_co_val_name = "ω"`, ASCII `"w"`, line 81). (The inner
  `else cyclic_atom ()` arm at 604–605 is dead — the guard at 599
  re-tests `co` which is already true.) The manual shows the
  intended rendering: `xs = THE ω. ω = LCons a₁ ω`
  (root.tex:1000–1001).
- `bisim`/`bisim_iterator_max` are filtered out of the displayed
  constants (1018–1020).

**Post-hoc recheck** (used when the bisimilarity axioms were
omitted): `bisimilar_values coTs max_depth (t1, t2)`
(nitpick_model.ML:864–878) — the algorithm:

```
bisimilar_values _    0 _        = true
bisimilar_values coTs d (t1, t2) =
  if the type T of t1 contains no coT as a subtype: t1 = t2
  else let (h1, args1) = strip_comb (unfold_outer_the_binders t1)
           (h2, args2) = strip_comb (unfold_outer_the_binders t2)
           d' = d − (1 if T itself ∈ coTs else 0)
       in h1 = h2 ∧ ∀i. bisimilar_values coTs d' (args1_i, args2_i)
```

`unfold_outer_the_binders` (858–862) β-substitutes
`The (λx. x = t')` into itself, so cyclic ω-values unfold on demand.
`is_codatatype_wellformed cos {typ, card, ...}` (939–947)
reconstructs *all* `card` values of the codatatype
(`all_values`, 936–938) and requires that **no two distinct values
are bisimilar** to depth `max_depth = Σ cards of all codatatypes`
(943). The model function's second result is

```
codatatypes_ok = bisim_depth >= 0
                 orelse forall is_codatatype_wellformed codatatypes
```

(1029–1034): trust the axioms if present, otherwise recheck.

### 1.8 Verdict interaction

`print_and_check_model` (nitpick.ML:610–689):

```
genuine_means_genuine =
  got_all_user_axioms ∧ none_true wfs ∧ sound_finitizes ∧
  total_consts ≠ SOME true ∧ codatatypes_ok            (628–631)
```

A satisfying instance whose recheck fails is reported "quasi
genuine" (637–639), and the "Try again with" hint machinery adds
`("bisim_depth", "a nonnegative value")` when `¬codatatypes_ok`
(665–666). The manual documents the contract: `bisim_depth = −1`
disables the Kodkod-level predicate, the check is done after the
fact, and on failure the counterexample is tagged quasi genuine
with that recommendation (root.tex:1029–1033). `Manual_Nits.thy`
pins the expected behavior:
`nitpick [bisim_depth = -1, ...] expect = quasi_genuine` then
`nitpick [card = 1-5, expect = none]` on
`⟦xs = LCons a xs; ys = LCons a ys⟧ ⟹ xs = ys` (lines 217–220), and
`xs ≠ LCons a xs` is `expect = genuine` (211–213) — the canonical
"needs a cyclic value" demo.

---

## 2. Quotient types in Isabelle Nitpick

### 2.1 Recognition and data

There is no `register_quot_type`; Nitpick reads the quotient
package's own registry:

- `is_raw_quot_type` = `Quotient_Info.lookup_quotients` succeeds
  (nitpick_hol.ML:688–690);
- `is_quot_type T` = raw ∧ not registered (frac/codata override) ∧
  `T ≠ int` (692–694; `int` is a quotient in Isabelle but
  interpreted);
- `rep_type_for_quot_type` instantiates the registry's `rtyp` at
  `T`'s arguments (783–791);
- `equiv_relation_for_quot_type` (793–806) returns
  `(equiv_rel instantiated, partial)` where `partial` is decided by
  the *shape of the registered `equiv_thm`*: `equivp R` ⇒ total,
  `part_equivp R` ⇒ partial, anything else ⇒
  `NOT_SUPPORTED "Ill-formed quotient type equivalence relation
  theorem"` (797–802);
- `is_quot_abs_fun` / `is_quot_rep_fun` (762–774) recognize the
  package's abs/rep morphisms via
  `Quotient_Term.absrep_const_chk`.

### 2.2 The `Quot` pseudo-constructor and `quot_normal`

A quotient type is modelled as a one-constructor "datatype" whose
constructor is the global `Quot : rep_T → abs_T`
(`uncached_data_type_constrs`, 982–983; `is_nonfree_constr` lists
`Quot`, 834–837 — nonfree, so `destroy_constrs` equations treat it
via sel/discr, and it is *not* a free constructor for sym-break
purposes).

Per quotient type a **fabricated normalization function** is used:
`quot_normal_name_for_type ctxt T` = `nitpick$qn$<pretty T>`
(quot_normal_prefix, 309; 320–321), an undeclared `Const` of type
`rep_T → rep_T`. Preprocessing gives it a boxed pass-through type
(nitpick_preproc.ML:220–223), and the model displays it as the
constant `nitpick$quotient normal form` (nitpick_model.ML:817–820).

`unfold_defs_in_term` rewrites all quotient morphisms
(nitpick_hol.ML:1737–1739, 1776–1845):

| term | rewritten to | lines |
|---|---|---|
| package abs fun `abs_T` | `λr. Quot (qn_T r)` | 1776–1786 |
| package rep fun | `sel⁰_Quot` applied (`quot_rep_of`) | 1787–1794, 1737–1739 |
| typedef-`Abs` into a quot type (equivalence-class set) | `λS. Quot (qn_T (Eps (λr. r ∈ S)))` | 1807–1827 |
| typedef-`Rep` out of a quot type | `λa. Collect (equiv_rel (sel⁰_Quot a))` | 1833–1845 |
| abs/rep on *interpreted* abs types | `NOT_SUPPORTED` | 1779–1781, 1790–1792 |

Rep choice: abs funs get `rep_for_abs_fun`, rep funs get
`Func ∘ best_non_opt_symmetric_reps_for_fun_type`
(nitpick_nut.ML:657–660).

### 2.3 `optimized_quot_type_axioms` (nitpick_hol.ML:1998–2025)

Located in nitpick_hol.ML (not preproc); *called* from preproc's
`add_axioms_for_type` as **def** axioms (nitpick_preproc.ML:
1005–1006). With `a : abs_T`, `x y : rep_T`,
`sel_a = sel⁰_Quot a`, `qn` the normal function, `R` the equivalence:

1. `qn (sel_a) ≡ sel_a` — normalization is the identity on
   representatives of abstract values (2014);
2. `¬is_unknown (qn x) ⟹ ¬is_unknown (qn y) ⟹ R x y ⟹ qn x ≡ qn y`
   (2015–2019);
3. `¬is_unknown (qn x) ⟹ qn x ≠ x ⟹ R x (qn x)` (2020–2023);
4. if `partial`: additionally `R sel_a sel_a` — representatives of
   actual values are in `R`'s domain (2024).

Uses the `is_unknown` ersatz (2012) to stay sound when `qn` is
partial in the finite scope.

### 2.4 Translation, reconstruction, verdict

Translation-wise nothing else is special: `Quot` runs through the
standard nonfree-constructor machinery (discr/sels, SUA-minus-
freeness), and quotient types are *data types*
(`is_data_type` includes raw quot types, 724–728). Model output:
an atom of a quotient type is reconstructed as constructor `Quot`
applied to the rep value and displayed as `«rep_value»` — the
`Quot`/abs-fun branch of `term_for_atom` prints via the wacky
`abs_name` constant with guillemet mixfix
(nitpick_model.ML:590–592, 79, 91–110).

Verdict: **no dedicated conjunct** — quotient support affects
genuineness only indirectly:

- `is_type_fundamentally_monotonic` *excludes* quotient types
  (nitpick.ML:356–358), so they go through the monotonicity
  calculus or count as nonmonotonic (own scope block);
- the def axioms of §2.3 are definitional, so they do not trip
  `got_all_mono_user_axioms`;
- there is no `is_quot_type` in `sound_finitizes` — that conjunct
  is purely the `finitize` option (`none_true finitizes`,
  nitpick.ML:336).

`Manual_Nits.thy` §2.11 (Typedefs, Quotient Types, Records, ...)
exercises `quotient_type my_int` with `expect = genuine` output
showing `«(0, 0)»`-style abstract values.

---

## 3. Typedefs: Isabelle handling and the HOL4 analog

### 3.1 Isabelle: `typedef_info` and classification

`typedef_info ctxt s` (nitpick_hol.ML:573–593) wraps
`Typedef.get_info` into

```
{abs_type, rep_type, Abs_name, Rep_name,
 prop_of_Rep : term  (* "Rep x ∈ A" *),
 Abs_inverse : thm option, Rep_inverse : thm option}
```

(frac types get a synthetic entry, 574–580). `is_raw_typedef` = has
info (595). Classification ladder:

- `is_pure_typedef` (696–701): raw typedef that is *not* a
  free datatype (Ctr_Sugar), quotient, codatatype, or integer-like —
  frac types included;
- `is_univ_typedef` (703–722): the `Rep` range is syntactically
  `top` or a `Collect (λx. finite ...)`-style full/cofinal set —
  such typedefs are complete copies and need no membership axiom;
- `is_funky_typedef` (1324–1330): `unit`, `prod`, … — special-cased
  core types.

The Abs function is the type's single (nonfree) constructor
(`uncached_data_type_constrs`, 984–986); `is_abs_fun`/`is_rep_fun`
recognize the morphisms via `typedef_info` (750–760),
`mate_of_rep_fun` maps Rep to Abs (776–781), and
`unfold_defs_in_term` destroys `Rep t` into `sel⁰_Abs t`
(1828–1832, via the `is_constr` mate check). Abs is a *free*
constructor only for univ typedefs (`is_free_constr`, 844–848).

### 3.2 Isabelle: the axioms

Two sources, both in nitpick_hol.ML, wired in preproc:

- **Per type occurrence** (`add_axioms_for_type`,
  nitpick_preproc.ML:1003–1004): `optimized_typedef_axioms`
  (1974–1996) emits `[]` for univ typedefs, else the single
  maybe-def axiom `∀a::abs_T. Rep a ∈ A` where `A` is extracted
  from `prop_of_Rep` (1981–1994).
- **When a Rep constant occurs in the goal**
  (`add_axioms_for_term` const dispatch,
  nitpick_preproc.ML:957–968): its nondef props, plus
  `inverse_axioms_for_rep_fun` (nitpick_hol.ML:1963–1972) — the
  type-specialized `Abs_inverse` and `Rep_inverse` theorems — as
  def axioms; the Abs mate is traversed too (966–967).

### 3.3 `Typedef_Nits.thy` semantics (what the acceptance corpus tests)

`~/.local/opt/Isabelle2025-2/src/HOL/Nitpick_Examples/Typedef_Nits.thy`
(distribution): a typedef of a 3-element set of nats refutes
`x = (y::three)` genuinely (lines 17–27); typedefs whose defining
set mentions `undefined` produce `expect = potential` at too-small
cards and `none`/`genuine` once the card discriminates
(29–52 — comments mark the potential-only outcomes "unfortunate");
core-type typedefs (`unit`, `prod`) satisfy their defining equations
(`() = Abs_unit True` `expect = none`, `Rep_unit () = False`
`expect = genuine`, 88–103; `Pair a b = Abs_prod (Pair_Rep a b)`
`none`, 105–112). Take-away for parity: Rep/Abs reasoning happens
inside ordinary goals, and the membership + inverse axioms are what
makes the verdicts genuine.

### 3.4 HOL4: what a raw typedef leaves behind

- `Theory.new_type_definition (name, wit)` stores
  **`<name>_TY_DEF`** `= ⊢ ∃rep. TYPE_DEFINITION P rep` via
  `gen_store_definition (name^"_TY_DEF", …)`
  (src/postkernel/Theory.sml:1311–1319). Retrievable as
  `DB.fetch thy (tyop ^ "_TY_DEF")`; `P` and the rep type are
  recoverable from the statement. The Rep/Abs *constants do not
  exist yet* at this point.
- `Drule.define_new_type_bijections {name, ABS, REP, tyax}`
  (src/1/Drule.sml:2289–2310) runs `new_specification`, creating
  constants with the caller-chosen names `ABS`/`REP` and storing
  under the caller-chosen theorem `name` (with a `notuserdef`
  attribute, 2301):
  `⊢ (∀a. ABS (REP a) = a) ∧ (∀r. P r ⇔ REP (ABS r) = r)`.
  Derived one-one/onto forms come from
  `prove_rep_fn_one_one`/`prove_rep_fn_onto` etc. (2312 ff.) but are
  only saved if the script chooses to.
- **No registry, no naming convention, no TypeBase hook.** The
  bijections theorem name is free-form: `"llist_absrep"`
  (src/coalgebras/llistScript.sml:66–70), `tyname ^ "_bijections"`
  in the quotient package (src/quotient/src/quotient.sml:369–373),
  etc. `TypeBasePure.mk_nondatatype_info` records only
  `{nchotomy, induction, size, encode}` — no Abs/Rep slots — and is
  not invoked automatically anyway.

So the Isabelle `Typedef.get_info` triple (Abs name, Rep name,
`prop_of_Rep`, inverse thms) has **no reliable HOL4 recovery path**:
`<tyop>_TY_DEF` is conventionally named and machine-checkable, but
the Abs/Rep constants require either (a) a DB scan of the theory's
`notuserdef` specifications for the ABS/REP pattern instantiating
that `P`, or (b) explicit registration. See Q5 in §7. (M3
deliberately skipped raw typedefs and `min$ind` —
src/HolRefute/Refute_ModelFinder_HOL.sml:801–802, PLAN_M3 minor
decision 22.)

---

## 4. HOL4 assets: src/coalgebras and src/quotient

All verified by direct reading in this repository.

### 4.1 `'a llist` (src/coalgebras/llistScript.sml)

Built as `new_type_definition ("llist", …)` over
`num -> 'a option` with a prefix-closure invariant (line 64),
bijections `llist_absrep` (66–70).

| artifact | content | line |
|---|---|---|
| `LNIL` | `LNIL = llist_abs (λn. NONE)`, `[nocompute]` | 121 |
| `LCONS` | `LCONS h t = llist_abs (…)`, `[nocompute]`; infix `:::`, list syntax `[||]` | 123–125, 193–204 |
| nchotomy | `llist_CASES : ∀l. l = [||] ∨ ∃h t. l = h:::t` | 223 |
| distinctness | `LCONS_NOT_NIL` (both orders) | 237 |
| TypeBase-shaped distinct | `LLIST_DISTINCT : ∀a1 a0. [||] ≠ a0:::a1` | 3190 |
| injectivity | `LCONS_11` | 247 |
| case constant | `llist_CASE` via `LTL_HD` (`[nocompute]`), compute eqns `llist_CASE_compute` | 3147–3159 |
| case cong/eq/elim | `LLIST_CASE_CONG/EQ/ELIM` | 3165–3188 |
| corecursion | `llist_Axiom : ∀f. ∃g. LHD(g x) = … ∧ LTL(g x) = …` (unique-existence form `llist_ue_Axiom`) | 509, 492 |
| unfold | `LUNFOLD_def`/`LUNFOLD` | 367, 377 |
| bisimulation | `LLIST_BISIMULATION` (also `…0`, `STRONG`, and the implication form `LLIST_BISIMULATION_I`) | 565, 549, 589, 3161 |

**TypeBase**: llist *is registered* as a `mk_datatype_info` entry
(3235–3253): `ax = ORIG llist_Axiom`,
`induction = ORIG LLIST_BISIMULATION_I`,
`case_def = llist_CASE_compute`, `nchotomy = llist_CASES`,
`one_one = SOME LCONS_11`, `distinct = SOME LLIST_DISTINCT`,
`size = NONE`, no fields/recognizers/destructors. Hence
`TypeBase.constructors_of ``:'a llist``` yields `[LNIL, LCONS]` and
**M3's `is_raw_free_datatype` already classifies llist as a free
datatype** (Refute_ModelFinder_HOL.sml:783–787) — it gets SUA *with
acyclicity*, so cyclic countermodels (`xs ≠ LCONS a xs`) are
unreachable today. Registration must therefore *override* the
TypeBase classification, exactly as Isabelle's registered check
precedes the Ctr_Sugar arm (§1.2).

`register_codatatype` content for llist:
`{tyop = {Thy="llist", Tyop="llist"}, case_const = llist_CASE,
constructors = [LNIL, LCONS]}` — matching the existing
`codatatype_info` record shape (Refute_ModelFinder_HOL.sml:213–214).
Bisim-axiom ingredients all exist: distinctness/injectivity for the
discriminator/selector rewrite, `llist_CASE` for user case terms.

### 4.2 `stream` (src/coalgebras/streamScript.sml) — NOT registrable

`Type stream = “:num -> 'a”` (line 7) — a **type abbreviation**,
not a type operator. `scons`/`shd`/`stl` (9–38) are functions on the
function type; `stream_cases : ∀s. ∃h t. s = scons h t` (59 ff.) has
no base case. There is nothing to key a registry on, and Isabelle's
own API explicitly rejects `fun` (nitpick_hol.ML:648). Streams reach
the MF backend as plain `num -> α` function types (infinite domain ⇒
`Opt` function reps). PLAN §3.5's listing of `stream` among built-in
registrations is impossible as stated and should be amended (Q2).
(Isabelle's `HOL/Library/Stream.thy` is a genuine `codatatype` with
sole constructor `SCons` — recognized via the raw BNF path — which
confirms base-constructor-less codatatypes are semantically fine
under SUB: no acyclicity, partition axioms satisfied by cyclic
models. But HOL4's `stream` is not a type, so the question does not
arise.)

### 4.3 `'a ltree` (src/coalgebras/ltreeScript.sml)

Rose trees, one constructor
`Branch : 'a -> 'a ltree llist -> 'a ltree` (111–113), typedef over
path functions (39). Assets: `Branch_11` (171), `ltree_cases`
(202), case constant `ltree_CASE` (`[nocompute]` def 233, compute
form 239, eq 253, elim 260, cong 617–627), corecursion
`ltree_unfold` (354), `ltree_bisimulation` (474). TypeBase entry at
629–647: `ax = ORIG TRUTH` (!),
`induction = ORIG ltree_bisimulation`, `distinct = NONE` (single
constructor), `one_one = SOME Branch_11`.

Registration: `constructors = [Branch]`, `case_const = ltree_CASE`.
Note the nesting: `Branch`'s second argument has type
`'a ltree llist`; in `codatatype_bisim_axioms` the sub-relation for
that argument is `bisim` at the *llist* instance iff llist is
(also) registered (`nth_sub_bisim` checks `is_codatatype` of the
argument type, nitpick_hol.ML:2040–2042) — so llist registration is
a semantic prerequisite for precise ltree support.

### 4.4 `('a,'e,'r) itree` (src/coalgebras/itreeScript.sml) and itreeTau

itree: constructors `Ret`/`Div`/`Vis` (119–129, over a typedef of
path functions), `itree_11` (203, Ret/Vis), `itree_distinct` (222),
`itree_cases` (262), `itree_CASE` (282), corecursion `itree_unfold`
(356) and `itree_unfold_err` (417), `itree_bisimulation` (520),
TypeBase entry 564–582 (`ax = ORIG TRUTH`,
`induction = ORIG itree_bisimulation`). The script deletes its
internal typedef bindings (`itree_el_TY_DEF`, `itree_absrep`, …) at
586–593 — no reliance on those is possible.

`Vis : 'e -> ('a -> ('a,'e,'r) itree) -> ('a,'e,'r) itree` has a
**function-typed corecursive argument**: in the bisim axioms that
argument is compared with `=` (a function type is not
`is_codatatype`), exactly as Isabelle would treat it; the SUB
distinctness guarantee then rests on extensional equality of the
finite continuation graphs. Registrable as
`constructors = [Ret, Div, Vis]`.

itreeTau (src/coalgebras/itreeTauScript.sml): a *different theory*
defining its own `itree` with `Ret`/`Tau`/`Vis` (96–129;
`new_type_definition` line 60), `itree_11` (229), `itree_distinct`
(252), `itree_cases` (302), `itree_bisimulation` (472), TypeBase
export 533 ff. Since the registry is keyed by `{Thy, Tyop}`
(Refute_ModelFinder_HOL.sml:211, 264–267), both `itree$itree` and
`itreeTau$itree` can be registered independently.

Also present, unregistered in TypeBase: `lbtree`
(lbtreeScript.sml:40, `new_type_definition`, no TypeBase export, no
case constant registered) and `path`
(pathScript.sml:9, `new_type_definition` over
`'a # ('b # 'a) llist`, no TypeBase export). Both are optional
later candidates; neither is needed for the M4 llist corpus.

### 4.5 src/quotient: what a quotient definition leaves behind

`define_quotient_type tyname abs rep equiv`
(src/quotient/src/quotient.sml:737 entry; guts 355–400, 560–606):

1. `new_type_definition (tyname, …)` ⇒ `<tyname>_TY_DEF`;
2. `define_new_type_bijections {name = tyname ^ "_bijections",
   ABS = abs ^ "_CLASS", REP = rep ^ "_CLASS", …}` (369–373) — the
   *class-level* bijections, stored as `<tyname>_ABS_REP_CLASS`
   (396–400);
3. the user-facing `abs`/`rep` functions are defined on top, and the
   single theorem saved for consumers is
   **`save_thm (tyname ^ "_QUOTIENT", QUOTIENT_thm)`** (606):
   `⊢ QUOTIENT R abs rep`.

`QUOTIENT_def` (src/quotient/src/quotientScript.sml:65–70):

```
QUOTIENT R abs rep ⇔
  (∀a. abs (rep a) = a) ∧ (∀a. R (rep a) (rep a)) ∧
  (∀r s. R r s ⇔ R r r ∧ R s s ∧ (abs r = abs s))
```

— the *partial-equivalence* form (covers total quotients as the
special case). The package accepts the user's equivalence theorem in
either the total shape `∀x y. R x y = (R x = R y)` or the partial
shape (`equiv_tm`/`partial_equiv_tm`, quotient.sml:568–575), but
**does not save it**, so totality is not recoverable from stored
package output alone.

**Re-verified: there is no automatic per-type registry.** The five
ThmSetData sets the package maintains
(quotient.sml:3543–3580: `"quotient"` seeded with `FUN_QUOTIENT`,
`"quotient_equiv"`, `"quotient_simp"`, `"quotient_prs"`,
`"quotient_rsp"`) are *lifting-rule* sets for type **operators**,
populated only by explicit `[quotient]`-attribute exports —
currently `SUM_QUOTIENT` (src/coretypes/sumScript.sml:597),
`PAIR_QUOTIENT` (src/coretypes/pairScript.sml:1015),
`LIST_QUOTIENT` (src/list/src/listScript.sml:5697). No
`define_quotient_type` call touches them. Concrete instance: `rat`
(src/rational/ratScript.sml:174–176:
`Theorem rat_def = define_quotient_type "rat" "abs_rat" "rep_rat"
RAT_EQUIV`, with `rat_QUOTIENT` saved as noted in the comment at
174) is *not* in any set. `real` does not go through the quotient
package at all (repo-wide grep: `define_quotient` appears only in
ratScript, quotient/examples, ordinalBasicScript,
more_theories/finite_setScript, and a boss regression test).

**Practical consequence (confirms m3-nitpick-hol.md §5.2):** a
user-facing `register_quotient` API is required. The M3 record shape
is already right
(`{qty, rty, abs, rep, equiv_thm, partial}`,
Refute_ModelFinder_HOL.sml:215–217). A best-effort harvest is
possible — scan `DB.theorems` for conclusions matching
`QUOTIENT R abs rep` (with `abs`'s range a proper monomorphic-args
type operator), the `<tyname>_QUOTIENT` naming being convention
only — but the totality bit still needs the user (or can be defaulted
to `partial = true`: the only effect is the extra axiom
`R sel_a sel_a` of §2.3(4), which is *derivable* from
`QUOTIENT` conjunct 2 for total quotients, hence sound and merely
redundant; see Q4).

---

## 5. HolRefute M3 stubs M4 must activate

Enumerated by direct reading/grep of `src/HolRefute` (branch
`nitpick`, M3 complete).

### 5.1 Refute_ModelFinder_HOL.sml

- **Registries** (213–225): record types `codatatype_info`
  (`{tyop, case_const, constructors}`), `quotient_info`
  (`{qty, rty, abs, rep, equiv_thm, partial}`), `frac_info`,
  `ersatz` — all as session `ref`s, empty in M3 ("M4-ready record
  shapes", comment 220–221). Only `register_ersatz` exists
  (920–927); **no `register_codatatype` / `register_quotient` /
  `register_frac_type` functions are exported** — M4 adds them (with
  Isabelle's validation, §1.1: distinct type-variable args, not an
  abbreviation-expanded `fun`, not interpreted).
- Recognizers already consult the registries: `is_codatatype` (789),
  `is_quot_type` (791–797), `is_frac_type` (799), `is_data_type`
  (803–806); `registered_constructors` is checked **before**
  TypeBase in `uncached_data_type_constrs` (822–831) — the
  Isabelle-parity override order is already in place;
  `registered_constructor`/`is_nonfree_constr` (844–851);
  `case_names ()` appends registry case constants (947–950).
- `mf_context.max_bisim_depth` already computed from config
  (1758–1760: `List.foldl Int.max (~1) (#bisim_depth mf)`).
- Missing entirely: `codatatype_bisim_axioms`,
  `optimized_quot_type_axioms`, `optimized_typedef_axioms`,
  `inverse_axioms_for_rep_fun`, `typedef_info`,
  `is_abs_fun`/`is_rep_fun`/`mate_of_rep_fun`,
  `is_quot_abs_fun`/`is_quot_rep_fun`, `quot_normal` naming, and the
  unfold-side rewrites of §2.2 (raw typedefs deliberately
  unsupported, 801–802).

### 5.2 Refute_ModelFinder_Preproc.sml

- `add_axioms_for_type _ _ accumulator = accumulator` (**line
  1217**) — the single dead hook standing in for upstream
  nitpick_preproc.ML:992–1013. M4 fills in the
  typedef/quotient/bisim dispatch here.
- The constant dispatch in `add_axioms_for_term` (1218 ff.) has no
  `is_abs_fun`/`is_rep_fun` arms (upstream 949–968) — needed for
  typedef inverse axioms and Rep-destruction.

### 5.3 Refute_ModelFinder_Scope.sml

- `scope` record already has `bisim_depth` (36) but
  `scope_from_descriptor` hard-codes
  `bits = 0, bisim_depth = ~1` (500–503).
- `data_type_spec_from_scope_descriptor` computes
  `co = MFH.is_codatatype ty` (459) and passes `not co` as the
  `acyclic` flag to `add_constr_spec` (486) — live as soon as the
  registry is nonempty.
- `block_for_type` (229 ff.) has **no `bisim_iterator` (or
  fp-iterator) row** (upstream 262–263), `all_scopes` (549) takes no
  `bisim_depths`, and there is no `repair_iterator_assign` analog
  (upstream 343–354) — the whole iterator scope dimension is absent.

### 5.4 Refute_ModelFinder_Nut.sml / _Kodkod.sml

- Nut: comment at 790–792 marks the abs/rep-function and bisim
  branches dead by M3 closure; `choose_rep_for_const` (786–804)
  lacks the upstream `bisim`/`bisim_iterator_max` non-Opt forcing
  (nitpick_nut.ML:661–665) and the abs/rep-fun rep special cases
  (657–660).
- Kodkod: `is_data_type_acyclic` with the `co = false` pattern
  (492–494) and the co-skip in `nfa_entry_for_data_type` (851–852)
  are already ported (dead while `co` is uniformly false).
  **Missing**: the `bisim_iterator_max` singleton bound in
  `bound_for_plain_rel` (Refute_ModelFinder_Kodkod.sml:485–489 has
  only the generic branch; upstream nitpick_kodkod.ML:309–316) —
  already flagged in m3-kodkod-translation.md:1107.

### 5.5 Refute_ModelFinder_Model.sml

- `reconstruction` carries `codatatypes_ok : bool` (22, 95) but it
  is hardwired `true` (562).
- `term_for_data_type` (390–440) threads `seen` and pushes
  `(ty, atom)` (424) yet has **no** co/cycle logic: no
  `seen`-membership cut, no cyclic variable, no `The (λω. …)` wrap
  (upstream 565–567, 574, 596–608). With a cyclic instance it would
  loop — activating `co` without this is not an option.
- No `Quot`/Abs display branch (upstream 590–592) and no
  `quot_normal`/"quotient normal form" display (upstream 817–820).
- `genuine_means_genuine` (603–607) is
  `got_all_mono_user_axioms ∧ no_poly_user_axioms ∧ all not wfs ∧
  total_consts ≠ SOME true` — **missing the `sound_finitizes` and
  `codatatypes_ok` conjuncts** (upstream nitpick.ML:628–631).
- `bisimilar_values` and `is_codatatype_wellformed` do not exist.

### 5.6 Refute_ModelFinder.sml (driver)

- `authenticity_reasons` (126–140) covers user_axioms / wf /
  total_consts only — missing the `finitize` and
  `bisim_depth`-nonnegative "Try again with" lines (upstream
  nitpick.ML:661–666).
- `genuine_formula` is computed once, before solving (276–280), and
  `reconstruct` passes it as a constant to `MFM.certify` (337–355);
  M4 must conjoin the per-model `codatatypes_ok` from
  reconstruction.
- Line 119: inductive predicates rejected
  ("unsupported until M4") — adjacent M4 work-stream, listed here
  only because `Hol_coreln` coinductive predicates ride on it.

### 5.7 Refute_Core.sml and refuteScript.sml

- `mf_config.bisim_depth : int list` (102), default `[~1]` (183) —
  **deviates from Isabelle's default 9**; `validate_mf_config`
  raises "not implemented until M4" on any non-default
  `bisim_depth` (518–519) and on `finitize` (520–521), plus
  specialize/box/binary_ints/bits/star_linear_preds/iter/whack/
  need/max_potential>1/max_genuine>1 (504–527). Updaters exist
  (`MfBisimDepth` 622–623, `upd_bisim_depth` 663; config printing
  1013).
- `refuteScript.sml` has `unknown`, `is_unknown`, `safe_The`,
  `card'` (46–56) but **no `bisim_iterator` type and no
  `bisim`/`bisim_iterator_max`/`Quot` constants** — the §1.6
  scaffolding promised by PLAN §3.4 is still missing. `safe_The` and
  `is_unknown` (used by the bisim and quotient axioms,
  nitpick_hol.ML:2035, 2012) are already recognized —
  `is_descr` includes `refute$safe_The`
  (Refute_ModelFinder_HOL.sml:888–890).

### 5.8 Latent M3 behavior to correct

Because llist/ltree/itree(/itreeTau) have TypeBase datatype entries
(§4.1–4.4), M3 already classifies them as **free datatypes**
(`is_raw_free_datatype`, Refute_ModelFinder_HOL.sml:783–787) and
would apply SUA + acyclicity if they appear in a goal. Consequences
today: cyclic countermodels are unreachable (`xs ≠ LCONS a xs`
cannot be refuted at any scope), and the "induction" slot these
entries carry is really a bisimulation principle. Found models
remain genuine values (finite lazy lists), so this is a
completeness, not soundness, defect — but the M4 registration must
take effect in *classification* (`is_codatatype` before
`is_raw_free_datatype` wherever both can be true), not only in
constructor lookup where the ordering is already correct.

---

## 6. Config surface

### 6.1 `bisim_depth`

- Default **9** (nitpick_commands.ML:40, `default_default_params`).
- Parsed as an int *sequence* with per-value clamping to ≥ −1:
  `lookup_int_seq "bisim_depth" ~1` (227), ranges/commas allowed
  (`int_seq_from_string`/`maxed_int_from_string`, 148, 175–195).
  It is **global** — unlike `card`/`max`/`iter` there is no
  per-type/per-const keyed variant (`bisim_depths : int list` in
  `params`, nitpick.ML:19, 102).
- Multiple values = a genuine scope dimension: each `d` yields
  iterator card `max 0 d + 1` (nitpick_scope.ML:262–263), capped at
  the sum of codatatype cards in the same scope (343–347), and the
  scope's effective `bisim_depth` is read back as card − 1 (489).
- Semantics of −1 (verified in code *and* manual): no bisimilarity
  axioms generated (preproc gate `max_bisim_depth >= 0`,
  nitpick_preproc.ML:1007); `codatatypes_ok` then falls back to the
  post-hoc `bisimilar_values` recheck (nitpick_model.ML:1029–1034);
  failure ⇒ quasi-genuine verdict + hint
  `"bisim_depth" set to "a nonnegative value"` (nitpick.ML:665–666;
  root.tex:1029–1033). Values < −1 are clamped to −1, so "no
  bisim" is the only negative mode.
- `max_bisim_depth = fold Integer.max bisim_depths ~1`
  (nitpick.ML:269) is what the preproc gate sees; the per-scope
  depth is carried in `scope.bisim_depth`.

### 6.2 `finitize` and codatatypes

`finitize` is a per-type three-valued option (nitpick.ML:21, 104).
Deep (selector-bearing) infinite datatypes are finitized only on
explicit `SOME true` (`is_deep_data_type_finitizable`, 374–375);
shallow ones default to the monotonicity result (376–381);
`finitizable_dataTs` feeds scope construction (408–412) where it
weakens `complete`/`concrete` computations ("facto" pair,
nitpick_scope.ML:456–466; bounded_exact_card raises on finitized
types, nitpick_hol.ML:1063–1065). There is **no codata-specific
branch**: a codatatype is a data type (`is_data_type`,
nitpick_hol.ML:724–728) and may be finitized like any other; the
soundness cost is uniform — any `finitize = true` makes
`sound_finitizes = none_true finitizes` false (nitpick.ML:336) and
degrades genuine → quasi genuine with hint
`("finitize", "\"smart\" or \"false\"")` (661–662). M4 needs the
same conjunct in `genuine_means_genuine`
(currently absent, §5.5) once the `finitize` config gate is opened.

### 6.3 HolRefute mapping

`mf_config.bisim_depth : int list` exists with updater; M4 work:
flip the default `[~1]` → `[9]` (Isabelle parity; PLAN §2.2 item 4
records default 9), delete the two `m4_error` gates
(`bisim_depth`, `finitize`, Refute_Core.sml:518–521), add the
iterator scope row + cap (§5.3), and extend `authenticity_reasons`
and `genuine_means_genuine` (§5.5–5.6). `expect`-level testing can
copy Manual_Nits' triple: genuine for `xs ≠ LCONS a xs`,
quasi-genuine under `bisim_depth = [~1]` for the two-fixpoint
lemma, none at `card 1-5` for its true version (Manual_Nits.thy
205–221).

---

## 7. Open design questions / owner-decision candidates

**Q1 — Where do built-in codatatype registrations live?**
Isabelle ships *zero* default registrations (§1.2) because its
codatatype command is auto-detected; HOL4 has no such command, so
Refute must ship registrations for the coalgebras types (PLAN §3.5).
Options:
 (a) **Load-time table in `Refute_ModelFinder_HOL`** keyed by
     `{Thy,Tyop}`: entries for `llist$llist`, `ltree$ltree`,
     `itree$itree`, `itreeTau$itree` constructed lazily
     (`Term.prim_mk_const`-style lookups guarded by ancestry), inert
     when the theory is not loaded. No theory content anywhere;
     works in any session. *Recommended.*
 (b) ThmSetData-backed theory data in `refuteTheory`: persistent,
     but `refuteTheory`'s parents are real/sorting/words — llist is
     *not* an ancestor (verified: src/HolRefute/CLAUDE.md ancestry
     note + Holmakefile), so seeding it there would force new theory
     dependencies of the support theory on `src/coalgebras`; also
     user registrations would write persistent data into *user*
     theories. Even though ThmSetData is not a "definition", PLAN
     §0.1's spirit (no Refute-originated residue) and the M3
     precedent ("session-level first", m3-nitpick-hol.md §5.1) argue
     against.
 (c) Pure user-facing API only (no defaults): Isabelle-faithful but
     leaves the M4 llist acceptance corpus needing boilerplate.
Sub-decision: does `register_codatatype` *persist* per theory
(export hook) or stay session-only? Session-only + built-ins covers
the corpus; persistence can be added later without breaking either.

**Q2 — Which types ship registered.** `llist` is mandatory (M4
corpus, PLAN §4/M4). `ltree` requires llist (nested through
`'a ltree llist`, §4.3) and is cheap. `itree` and `itreeTau` are
registrable; their `Vis` continuation functions degrade bisim to
graph equality on the function argument (§4.4) — same as Isabelle,
document rather than block. **`stream` must be dropped from PLAN
§3.5's list** — it is `:num -> 'a` by abbreviation (§4.2), and both
our registry (tyop-keyed) and Isabelle's validation reject it.
`lbtree`/`path` deferred (no TypeBase entries, no case constants
wired; the registry requires `case_const`, and their absence means
user goals can't even mention a case expression — registration
could allow a dummy, but there is no demand yet).

**Q3 — Classification override for TypeBase pseudo-datatypes.**
M3 classifies llist/ltree/itree as free datatypes (§5.8). After
registration, both `is_codatatype` and `is_raw_free_datatype` are
true; every consumer that branches on "free datatype" must check
`is_codatatype` first (Isabelle encodes this by exclusion inside
`is_pure_typedef`/`is_quot_type` and registry-first constructor
lookup; the HOL4 constructor lookup already agrees, the
classification predicates need auditing). Alternative considered
and rejected: heuristic auto-detection of codatatypes by
"TypeBase induction theorem is a bisimulation" — fragile, and
Isabelle's own precedent is explicit registration for non-BNF
types.

**Q4 — Quotient registration + harvest policy.** Registration API
`register_quotient {qty, rty, abs, rep, equiv_thm, partial}`
(record exists, §5.1). Decisions:
 (i) *Harvest*: optionally scan `DB` for `⊢ QUOTIENT R abs rep`
     theorems (naming convention `<ty>_QUOTIENT` is convention
     only, §4.5). Recommend: manual registration in M4, harvest as
     a later convenience — the only in-tree instance is `rat`,
     which is better served by the frac/ersatz path anyway
     (Isabelle handles rat/real via `Frac`, PLAN §2.2).
 (ii) *Totality*: `equiv_thm` in the total shape
     `∀x y. R x y = (R x = R y)` ⇒ `partial = false`; if only the
     `QUOTIENT` theorem is available, default `partial = true` —
     sound, since the partial-only axiom `R sel_a sel_a` is
     derivable from `QUOTIENT` conjunct 2 (§4.5), so the cost is
     one redundant axiom, versus Isabelle which *errors* on an
     unrecognized equiv theorem (§2.1). Recommend default-partial.
 (iii) `int` exclusion (nitpick_hol.ML:694) has no HOL4 analog —
     HOL4 `int` is not a quotient package product; nothing to do.

**Q5 — Raw typedef support scope.** Isabelle's `typedef_info` has
no HOL4 counterpart; only `<tyop>_TY_DEF` is conventionally
recoverable, Abs/Rep are not (§3.4). Options:
 (a) keep M3's refusal (raw typedefs stay outside `is_data_type`;
     types fall through to "plain atomic" scope treatment);
 (b) `register_typedef {ty, abs, rep, absrep_thm}` API mirroring
     the codatatype/quotient pattern, with
     `optimized_typedef_axioms`/`inverse_axioms_for_rep_fun`
     ported against the HOL4 bijections theorem
     `(∀a. ABS (REP a) = a) ∧ (∀r. P r ⇔ REP (ABS r) = r)` (the
     membership axiom becomes `∀a. P (REP a)`, derivable from
     conjunct 2 + conjunct 1);
 (c) best-effort harvest of the bijections via DB pattern scan over
     `notuserdef` specifications.
**Soundness note pushing beyond (a):** under (a) a goal mentioning
an unregistered typedef's `REP_ty`/`ABS_ty` treats them as
*unconstrained functions* — Kodkod may return models where `REP` is
not injective, i.e. spurious counterexamples that the current
verdict formula would still label Genuine when the goal is not
EVAL-certifiable (nothing in `got_all_mono_user_axioms` knows the
constraint was missed, §5.5's formula). Minimum M4 action even if
full support is deferred: *detect* Abs/Rep-looking constants of
unsupported typedefs and degrade to Inapplicable/Potential, per the
PLAN's "refuse rather than lie" discipline. Recommend (b) now +
detection guard, (c) later.

**Q6 — Theory scaffolding for bisim/Quot.** PLAN §3.4 already
promises `bisim_iterator` typedecl-analog + constants in
`refuteTheory`. Two portability wrinkles vs Isabelle:
 (i) `bisim :: bisim_iterator ⇒ 'a ⇒ 'a ⇒ bool`,
     `Quot :: 'a ⇒ 'b`, `bisim_iterator_max`, plus
     `new_type ("bisim_iterator", 0)` are permanent content of the
     *support theory* — allowed by §0.1 (it constrains user
     theories); mirrors `unknown`/`safe_The` already there
     (refuteScript.sml:46–48).
 (ii) **Isabelle fabricates ill-sorted `Suc`/`0` at type
     `bisim_iterator`** in the bisim axioms (nitpick_hol.ML:962–963,
     2036, 2055) — impossible in HOL4's typed term language. The
     port needs honest constants, e.g.
     `refute$bisim_suc : bisim_iterator -> bisim_iterator` and
     `refute$bisim_zero`, translated exactly like built-in
     `Suc`/`0` over the iterator atom range (nut `Cst Suc` path,
     nitpick_nut.ML:529–530, 847–849), or reuse of the M3-D5
     reserved-name module for pipeline-internal constants. Same
     question recurs for the per-type `quot_normal` functions
     (`nitpick$qn$…` fabricated Consts, §2.2) — M3-D5's reserved
     free-variable discipline is the prepared slot; decide
     constant-in-refuteTheory (needs one polymorphic
     `qn : 'a -> 'a`? No — Isabelle deliberately uses *distinct*
     constants per abs type so each gets its own Kodkod relation;
     a single polymorphic constant loses that) vs reserved names
     (recommended: reserved names, one per abs type, consistent
     with M3-D5 sel/discr practice).

**Q7 — `bisim_depth` default flip.** Change `default_mf_config`
`bisim_depth = [~1]` → `[9]` and unlock validation (§6.3). Note the
M3 default was chosen to match the M3 gate, not semantics; with the
registry empty the flip is a no-op, so it can land with the
scaffolding commit. Also decide whether `expect`-level selftests pin
the capped-sync behavior (`bisim_depth` ≤ Σ codata cards, §6.1) —
recommended, it is observable in scope printouts.

**Q8 — Post-hoc recheck depth.** Isabelle uses
`max_depth = Σ codatatype cards` (nitpick_model.ML:943) — a sound
bound (two distinct finite substructure values bisimilar to that
depth are bisimilar, period, since unfolding revisits atoms). Port
as-is; no decision needed, recorded here because the constant looks
arbitrary without the atom-counting argument.

**Q9 — Coinductive predicates are out of this report's scope** but
adjacent: `Hol_coreln` exports nothing (verified in
m3-nitpick-hol.md §2.2/§5), and gfp-predicate handling
(wf/unroll/star with `gfp` polarity) belongs to the M4
inductive-predicate work-stream (`Refute_ModelFinder.sml:119`
gate). The codatatype registry is independent of it.
