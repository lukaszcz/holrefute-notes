# M4 research — (co)inductive predicates: wf / unrolling / star, and the HOL4 port

Date: 2026-07-19.
Scope: milestone M4 of the HOL4 Refute project — the translation of
(co)inductive predicates that M3 refuses (PLAN_M3.md §3 decision 7):
the three strategies (well-founded → direct fixed-point equation;
unrolling through an iterator type; the star trick for linear
predicates) and everything needed to port them onto HOL4's
IndDefLib/CoIndDefLib/TotalDefn.

Method: direct reading of the Isabelle2025-2 snapshots in
`.agent-files/source/` — `nitpick_hol.ML` (recognition, wf machinery,
unroll/star constructions, lines 2064–2365 in full plus all cited
helpers), `nitpick_preproc.ML` (skolemization branch 543–643,
uncurrying 66–120, pipeline 1240–1291), `nitpick_scope.ML` (blocks,
iterator rows, repair), `nitpick_nut.ML`, `nitpick_kodkod.ML`,
`nitpick_peephole.ML` (Suc/Closure translation, suc_rel bounds),
`nitpick_model.ML` (display), `nitpick.ML` (hol_ctxt assembly,
verdict, scope call), `nitpick_commands.ML` (defaults),
`Nitpick.thy`; the TAP 2010 paper
(`.agent-files/papers/blanchette-tap2010-relational.txt`, §5.3);
and this repository — `src/IndDef/{IndDefLib,InductiveDefinition,
CoIndDefLib}.sml/.sig`, `src/num/termination/TotalDefn.sml/.sig`,
`src/relation/relationScript.sml`, `src/0/Type.sml`, and the M3-tip
`src/HolRefute/` implementation. All line numbers are exact against
these files. Baseline treated as verified: `m3-nitpick-hol.md`,
`m3-preproc.md` (one claim re-examined and *confirmed*, §3.6).

## Contents

1. [Recognition and raw definitions](#1-recognition)
2. [The well-foundedness check](#2-wf-check)
3. [Unrolling through iterator types](#3-unrolling)
4. [The star trick for linear predicates](#4-star-trick)
5. [Coinductive predicates: the gfp duals](#5-coinductive)
6. [Scope integration and model display](#6-scope-integration)
7. [HOL4 port: IndDefLib / CoIndDefLib / TotalDefn ground truth](#7-hol4-port)
8. [Open design questions / owner-decision candidates](#8-open-questions)

---

## 1. Recognition

### 1.1 Fixpoint kinds and the recognizers

`datatype fixpoint_kind = Lfp | Gfp | NoFp` (nitpick_hol.ML:280,
signature 48).

- **`fixpoint_kind_of_rhs`** (1428–1431): strips outer `Abs`, then
  matches `Const lfp $ Abs _` → `Lfp`, `Const gfp $ Abs _` → `Gfp`,
  else `NoFp`. Isabelle's inductive package defines
  `p ≡ lfp (λp x̄. body)`, so `def_of_const`'s normalized rhs matches.
- **`fixpoint_kind_of_const thy table x`** (1468–1471): `NoFp` for
  built-ins; else `fixpoint_kind_of_rhs (the (def_of_const ...))`
  with `Option.Option` handled to `NoFp` (no definition ⇒ not a
  fixpoint). `def_of_const` chain: `def_of_const_ext` (1419–1424)
  returns NONE for built-ins and for Nitpick-fabricated names
  (`original_name s <> s` — so `Nitpick.unroll$p` etc. never look
  like inductive predicates); unfold table first, fallback def table
  second; `get_def_of_const` (1413–1417) takes `List.last` (most
  recent definition wins); `normalized_rhs_of` (1400–1411) abstracts
  the lhs arguments over the rhs.
- **`is_raw_inductive_pred`** (1473–1475):
  `fixpoint_kind_of_const ≠ NoFp andalso
   not (null (def_props_for_const thy intro_table x))` — a fixpoint
  definition *and* registered intro rules. Both are required: a
  hand-written `lfp` definition without intro rules is treated as an
  ordinary definitional constant.
- **`is_inductive_pred`** (1477–1479): `is_raw_inductive_pred` or the
  name carries the `ubfp`/`lbfp` prefix (so the fabricated
  fixpoint-bound constants of §3.4 are routed to
  `inductive_pred_axiom`).

### 1.2 The intro table

`inductive_intro_table ctxt subst def_tables` (1942–1948), populated
once into `hol_ctxt.intro_table` at nitpick.ML:280. Content: the
`#rules` of all `Spec_Rules` entries with relational rough
classification, each rule preprocessed by
`unfold_mutually_inductive_preds` (1450–1458) and then keyed by the
head constant of its conclusion (`def_table_for`/`pair_for_prop`,
1909–1916).

Mutual predicates (Isabelle): `inductive p and q` defines one
sum-typed fixpoint constant plus per-predicate *projection*
definitions. A projection definition body is `Const pq $ args` with
"good" args (Bound/True/False/undefined) — recognized by
`is_mutually_inductive_pred_def` (1433–1448: the *head's* def has a
fixpoint kind); `unfold_mutually_inductive_preds` substitutes the
projections away in intro rules, so the intro table is keyed by the
single underlying fixpoint constant. The projections themselves have
`NoFp` kind (their rhs is an application, not `lfp $ Abs`), so
`unfold_defs_in_term` inlines them as small ordinary definitions and
the whole pipeline only ever sees the underlying constant. This
mechanism has **no HOL4 counterpart** (§7.4).

### 1.3 Interaction with `unfold_defs_in_term` and `axioms_for_term`

- During unfolding, raw inductive predicates are **kept, not
  inlined**: the dispatch case "equational/choice-spec funs → keep"
  (1849–1851) fires because `is_equational_fun` =
  `is_raw_equational_fun orf is_inductive_pred` (1571–1572). So the
  goal after unfolding still mentions `p` itself; the *skolemization*
  pass is where `p` gets replaced (§3.1), and `axioms_for_term` is
  where its defining equation is emitted.
- **`equational_fun_axioms`** (2353–2365) priority: simp_table
  entries; else psimp entries; else **if `is_inductive_pred`:
  `[inductive_pred_axiom hol_ctxt x]`** (2357–2358); else the plain
  definition equationalized; else `[]`.
- **`raw_inductive_pred_axiom`** (2326–2343) — the direct fixed-point
  equation used for wf predicates: from `def_of_const` =
  `λouter. lfp (λp. λinner. body)`, beta-apply the functional to
  `p outer-bounds` itself and produce
  `p x̄ = body[p]` as a `Trueprop`-ed equation with fresh Vars for
  all binders. **`inductive_pred_axiom`** (2345–2351) wraps it: for
  `ubfp$p`/`lbfp$p` names it builds the equation for the *original*
  constant and substitutes the prefixed constant in
  (`subst_atomic [(Const x', Const x)]`) — i.e. the bound constants
  satisfy the same fixpoint equation but nothing else (§3.4).

So the "well-founded → direct fixed-point equation" path uses no
dedicated function: the constant is simply left in place by
skolemization (preproc 634–635) and `axioms_for_term` →
`equational_fun_axioms` → `inductive_pred_axiom` →
`raw_inductive_pred_axiom` supplies `p x̄ = body[p]` as a def axiom,
encoded exactly like a recursive function's equation (TAP 2010:723–726
— a wf equation admits exactly one solution, so this is sound and
*exact*).

---

## 2. WF check

### 2.1 `is_well_founded_inductive_pred` (2150–2164)

Decision ladder, per constant instance `x = (s, T)`:

1. user override: `triple_lookup (const_match thy) wfs x` —
   `SOME (SOME b) => b` (the `wf`/`non_wf` option, parsed at
   nitpick_commands.ML:232 as `(term option * bool option) list`);
2. hard-wired wf: `s = Nats orelse s = fold_graph'` (2155 — `Nats`
   is set-of-naturals ℕ::'a set, `fold_graph'` the ersatz fold
   relation; neither has a HOL4 analog in M4);
3. `wf_cache` hit: `AList.lookup (op =) (!wf_cache) x` returns
   `(gfp, wf)`, use `wf` (2156–2157);
4. else compute `gfp = (fixpoint_kind_of_const ... = Gfp)` and
   `wf = uncached_is_well_founded_inductive_pred hol_ctxt x`, push
   `(x, (gfp, wf))` onto `wf_cache` (2158–2164).

`wf_cache` (type `((string*typ) * (bool*bool)) list`, 245; a
per-invocation `Unsynchronized.ref` created at nitpick.ML:295) is
also read for the verbose "was proved well-founded / could not be
proved well-founded; Nitpick might need to unroll it" message
(`print_wf`, nitpick.ML:307–317).

### 2.2 The termination goal (`uncached_...`, 2107–2146)

1. Intro rules: `def_props_for_const thy intro_table x`; empty ⇒
   `raise TERM` (impossible for a raw inductive pred by 1.1).
2. **`triple_for_intro_rule`** (2066–2074): atomize each rule; split
   premises into `(side, main)` by whether they mention `x`; require
   every main premise to be headed by `Const x` (else `NO_TRIPLE`,
   caught at 2146 ⇒ **not wf** — e.g. a premise `¬ p t` or a
   higher-order occurrence defeats the check). Result triple
   `(side, main, concl)`.
3. Rules with no recursive premise are dropped (2114–2115); if none
   remain, the predicate is trivially wf (`[] => true`, 2116).
4. Goal construction (2118–2125): let `binders_T` = tuple of `T`'s
   binder types, `rel_T = (binders_T × binders_T) set`,
   `rel = Var (("R", maxidx+1), rel_T)`. For each triple and each
   main premise: `wf_constraint_for` (2078–2089) builds
   `∀vars. side₁ ⟶ … ⟶ (args-tuple(main), args-tuple(concl)) ∈ R`
   (`tuple_for_args` (2076) tuples the arguments of an application);
   per rule the constraints are conjoined
   (`wf_constraint_for_triple`, 2091–2092). Full prop:
   `wf R ∧ constraint₁ ∧ … ∧ constraintₙ` (2123–2125), where
   `wf` is the const_abbrev (`wf ≡ wf_on UNIV`). `R` stays a
   schematic Var; the tactics instantiate it.
5. **Tactics** (`termination_tacs`, 2104–2105):
   `[Lexicographic_Order.lex_order_tac true,
     ScnpReconstruct.sizechange_tac]` — the `lexicographic_order`
   method and the SCNP-reconstruction `size_change` method. Applied
   through `terminates_by` (2094–2097):
   `SINGLE (Classical.safe_tac ctxt)` then
   `SINGLE (DETERM_TIMEOUT tac_timeout (tac ctxt (auto_tac ctxt)))`
   then `Goal.finish` — i.e. each tactic gets `tac_timeout`
   (default 0.5 s, nitpick_commands.ML:60) and success = closed
   proof. `exists` over the list: any prover suffices (2142–2143).
6. **Cross-invocation prop cache**: `cached_wf_props` (2099–2102), a
   global `Synchronized.var (term * bool) list`, keyed by the exact
   goal prop, capped at `max_cached_wfs = 50`, flushed whenever
   `tac_timeout` changes (2131–2136).
7. Failures `List.Empty`/`NO_TRIPLE` ⇒ `false` (2146). Debug mode
   prints the goal (2126–2129).

### 2.3 How wf feeds the verdict

`none_true wfs` (nitpick.ML:183: no `SOME true` in the *user option
alist*) is a conjunct of `genuine_means_genuine` (nitpick.ML:628–631).
Note precisely: only a **user-asserted** `wf := true` degrades
Genuine → quasi-genuine (with retry hint `wf "smart" or "false"`,
nitpick.ML:659–660); a *proved* wf never does — the proof makes the
direct equation sound. An assumed-wf-but-actually-not predicate would
make the fixpoint equation underconstrained, hence the degradation.
M3 already ports `none_true` over the `mf.wf` config field
(PLAN_M3.md §3.8); M4 adds no new verdict plumbing.

---

## 3. Unrolling

### 3.1 The trigger site: skolemization (nitpick_preproc.ML:609–633)

`skolemize_term_and_more` (543–643) is a polarity-tracked traversal
(`Pos` at the root, flipped through negations/implication lhs,
`Neut` through applications, 636–638). Its `Const` case (609–633)
fires when

    is_raw_inductive_pred hol_ctxt x andalso
    not (is_raw_equational_fun hol_ctxt x) andalso        (* user simp/psimp override wins *)
    not (is_well_founded_inductive_pred hol_ctxt x)       (* §2 *)

For lfp (`gfp = false`): `(pref, connective) = (ubfp_prefix, conj)`
(615–617), and

    case polar of
      Pos  => unrolled_inductive_pred_const hol_ctxt gfp x   (* §3.2 *)
    | Neg  => Const (ubfp_prefix ^ s, T)
    | Neut => λx̄. (unrolled x̄ ∧ ubfp$p x̄)                 (622–632)

(the result of `pos ()` is itself re-traversed, 618–619, so nested
occurrences inside the substituted term are handled). This branch also
runs on every collected **axiom** — `add_axiom` re-skolemizes each
axiom with depth `~1` (nitpick_preproc.ML:895, "FIXME: why ~1?"),
which disables actual skolemization (`length js <= ~1` never holds)
but keeps this constant-replacement side effect (m3-preproc.md §6
already records this).

Soundness (TAP 2010:786–794, Thm 5.3): `ubfp$p` satisfies only the
fixpoint equation, so its interpretations are exactly the fixpoints
of the functional; by Knaster–Tarski every fixpoint `q ⊒ lfp`, hence
`¬ q x̄ ⟹ ¬ p x̄` — substituting it at negative positions
strengthens the formula. The unrolled approximations satisfy
`r₀ ⊑ … ⊑ r_k ⊑ p` — substituting at positive positions also
strengthens. Both directions preserve "model found ⟹ genuine
countermodel" for sound problems.

### 3.2 `unrolled_inductive_pred_const` (nitpick_hol.ML:2288–2324)

```
val iter_T = iterator_type_for_const gfp x            (* §3.3 *)
val x' = (unrolled_prefix ^ s, iter_T --> T)          (* "Nitpick.unroll$" ^ s, 304 *)
val unrolled_const = Const x' $ zero_const iter_T
val def = the (def_of_const thy def_tables x)
```

- **Memoization**: `if is_equational_fun hol_ctxt x' then
  unrolled_const (* already done *)` (2297–2298) — a simp_table hit
  for the unrolled name means the equation was already generated in
  this invocation. This, not `unrolled_preds`, is the real
  "have we unrolled it yet" state (§3.6).
- **Star gate** (2299–2302): `not gfp andalso star_linear_preds
  andalso is_linear_inductive_pred_def def andalso
  is_good_starred_linear_pred_type T` → §4.
- **Generic unroll** (2304–2323): with `def =
  λouter. lfp (λp. λinner. body)`:
  - `cur = Var ((iter_var_prefix, maxidx+2), iter_T)` where
    `iter_var_prefix = "i"` (314); `next = suc_const iter_T $ cur`
    (`suc_const T = Const (Suc, T --> T)`, 963; `zero_const T =
    Const (zero_class.zero, T)`, 962 — the *ordinary* names at the
    iterator type);
  - `rhs = functional applied to (unroll$p next)` via `s_betapply`
    (2310–2313);
  - one equation, added to the simp table under the unrolled name
    (`add_simps simp_table s' [eq]`, 2322; `add_simps` def
    1959–1961 prepends to the ref'd `const_table`):

        unroll$p cur x̄ = body[p ↦ unroll$p (Suc cur)] x̄

  - the returned term is `unroll$p 0̄` — every original occurrence
    becomes the unrolled predicate at iteration index 0.

**There is no explicit base equation** `r₀ x̄ = False`. The paper's
`r₀ ≃ False` (TAP 2010:749–753) is realized semantically: `Suc` at an
iterator type is a built-in *partial* function — rep
`Func (R, Opt R)` chosen at nitpick_nut.ML:847–849 — translated to
the tabulated `suc_rel` (nitpick_kodkod.ML:953; tabulation
j ↦ j+1 over the trailing universe block, 230–232). Joining the last
iterator atom with `suc_rel` yields the empty relation, the
application of `unroll$p` to it yields `None`, and an unknown boolean
at positive polarity in a *sound* problem is `False`
(the standard three-valued mechanism, m3-kodkod-translation). So
after `k` unfoldings (card of `iter_T` = k+1 atoms) the recursion
bottoms out at False — exactly `r_k`.

`equational_fun_axioms` later finds the equation in the simp table
when `axioms_for_term` reaches `unroll$p` in the transformed formula,
so it enters `def_ts` like any recursive-function equation. The
`ubfp$p`/`lbfp$p` constants take the `is_inductive_pred` prefix path
(2346–2349) and get the substituted fixpoint equation.

### 3.3 The iterator TYPE

`iterator_type_for_const gfp (s, T)` (538–540):

    Type ((if gfp then "Nitpick.gfpit$" else "Nitpick.lfpit$") ^ s,
          binder_types T)

— a **fabricated type constructor**, never declared, one per
predicate, carrying the predicate's argument types as type arguments
(prefixes at 302–303). It is *not* `nat` and *not* `bisim_iterator`
(that one is a real declared typedecl used only for the codatatype
bisimulation axiom). Inverse: `const_for_iterator_type` (542–545)
recovers `(pred_name, Ts ---> bool)` from the type — used by the
scope module to look up the per-predicate `iter` option (§6).
Recognizers: `is_lfp_iterator_type`/`is_gfp_iterator_type`/
`is_fp_iterator_type`/`is_iterator_type` (495–504; the last also
covers `bisim_iterator`).

Consequences threaded through the system:

- `zero`/`Suc` at iterator types are built-in with arity 0
  (`arity_of_built_in_const`, 1371–1372) → `Cst (Num 0)` /
  `Cst Suc` at the nut layer (nitpick_nut.ML:529–531, 540–542).
- `is_integer_like_type` includes iterator types (515), making them
  `is_number_type` (521) ⇒ **fundamentally monotonic**
  (nitpick.ML:356–359) ⇒ they join the mono block (§6.2).
- The mono calculus never descends into them
  (`could_exist_alpha_subtype`, nitpick_mono.ML:129–132).
- Uncurrying skips the iterator argument: if the first binder is an
  iterator type the tuple starts at index 1
  (nitpick_preproc.ML:96–97).
- Display: `uniterize_type` maps `bisim_iterator` to `nat`
  (432–434) and `format_type`/`user_friendly_const` strip the
  iterator binder (§6.3); an iterator-type *atom* j with card k
  displays as the nat `k - j - 1` (nitpick_model.ML:523–524 — the
  count of unrollings *remaining*, since the outer occurrence is
  applied to 0 and indices grow inward).
- Offsets: iterator types are `is_asymmetric_non_data_type`
  (nitpick_scope.ML:97–98), skipped by the offset table builder
  (380–383), so they share the trailing block with nat/int — which
  is what makes the single generic `suc_rel` (tabulated over that
  block, nitpick_kodkod.ML:230–232) correct for all of them at once.

### 3.4 Polarity summary (lfp case; gfp duals in §5)

| Occurrence polarity | Replacement | Approximation | Effect |
|---|---|---|---|
| `Pos` | `unroll$p 0` (or starred, §4) | under (r_k ⊑ p) | sound strengthening |
| `Neg` | `ubfp$p` (any-fixpoint constant) | over (p ⊑ q) | sound strengthening |
| `Neut` | `λx̄. unroll$p 0 x̄ ∧ ubfp$p x̄` | both conjoined | sound |

`Neut` positions arise inside applications (preproc 636–638) — e.g.
a predicate passed as an argument.

### 3.5 Cost

The equation for `unroll$p` has one extra argument; its function
table is `card iter_T` times larger than the direct equation's
(TAP 2010:756–757). This is why the wf check is tried first and why
the star trick exists.

### 3.6 `unrolled_preds`: the vestigial claim, re-examined

m3-nitpick-hol.md §1 (field 28) claims `unrolled_preds` is vestigial
and PLAN_M3.md §3.22 dropped it. Re-verified against the M4 paths
specifically: grep over all snapshot `*.ML` finds exactly five
occurrences — the two type/record declarations (nitpick_hol.ML:44,
276), initialization `Unsynchronized.ref []` (nitpick.ML:295), and a
copy-through when `nitpick_model.ML:909–927` reassembles a
`hol_ctxt`. There is **no write and no read anywhere**, including in
`unrolled_inductive_pred_const` itself. The function that the name
(and its type `unrolled = (string*typ) * (string*typ)`, 244 — an
original↦unrolled constant pair) suggests is performed elsewhere:

- de-duplication of equation generation: the
  `is_equational_fun hol_ctxt x'` simp-table probe (2297); the
  mutable **`simp_table` ref** is the real carrier of unrolling
  state (writes at 2263, 2267, 2322);
- per-predicate gfp/wf memoization: `wf_cache` (2150–2164);
- model display of unrolled constants: pure name-prefix string
  analysis (`unrolled_prefix` tests, nitpick_model.ML:681, 805).

**Conclusion: the claim is confirmed in the M4 context.** The port
must drop `unrolled_preds` but keep (a) the `simp_table : const_table
ref` with an `add_simps` analog — the M3 port already has the ref
(Refute_ModelFinder_HOL.sml:246, 1778) but not `add_simps` — and
(b) the `wf_cache` ref (already present,
Refute_ModelFinder_HOL.sml:210, 253, 1785).

---

## 4. Star trick

### 4.1 Gate and linearity detection

Reached only from the `Pos` branch of §3.1, via 2299–2302:
`¬gfp ∧ star_linear_preds` (option, default **true**,
nitpick_commands.ML:54) `∧ is_linear_inductive_pred_def def ∧
is_good_starred_linear_pred_type T`.

**`is_linear_inductive_pred_def`** (2180–2196), on the lfp def body:
strip the outer abstractions; the body under
`lfp (λp x̄. …)` must have ≥ 2 abstractions (`length xs of 1 =>
false`, 2192 — nullary predicates excluded); every disjunct of the
body, after stripping its ∃-prefix (`do_disjunct`, 2182–2183), must
contain the recursive Bound either **0 times** (a base rule) or
**exactly once, as the head of a top-level conjunct**
(`exists (curry (op =) (Bound j) o head_of) (conjuncts_of t)`,
2187). I.e. intro rules of shape `Q ⟶ p ū` or
`p t̄ ∧ Q ⟶ p ū` (TAP 2010:797–799).

**`is_good_starred_linear_pred_type`** (2284–2286): every binder
type of the predicate must not be a function/set/pair type (the
construction tuples the arguments; pairs would confuse the flat
tuple, and higher-order arguments cannot index a FORL binary
relation).

### 4.2 The construction (`starred_linear_pred_const`, 2243–2282)

From `def = λouter. lfp (λp. λx̄. body)` with argument types
`arg_Ts`, `tuple_T = mk_tupleT arg_Ts`:

1. `linear_pred_base_and_step_rhss` (2203–2238) partitions the body
   disjuncts by recursion count (2224–2226):
   - `base_rhs`: the non-recursive disjuncts, foldl `s_disj`, as a
     curried-then-tupled predicate `tuple_T → bool` (2227,
     2231–2232, via `ap_n_split`/`mk_ptupleabs`);
   - `step_rhs`: the recursive disjuncts with `repair_rec`
     (2211–2223) replacing the conjunct `p args` by
     `y = ⟨args⟩` (equality with the *source* tuple variable), i.e.
     `step y x̄ ⟺ p x̄ derivable in one step from p y`; shape
     `tuple_T → tuple_T → bool` (2233–2234).
2. Two fabricated constants with simp equations (add_simps,
   2260–2267): `base$p ≡ base_rhs` (`base_prefix`, 305) and
   `step$p ≡ step_rhs` (`step_prefix`, 306), each abstracted over
   the outer (schematic) parameters.
3. The replacement term (2268–2281):

       λouter x̄. (rtrancl {(y,z). step$p y z} `` {y. base$p y}) ∋ ⟨x̄⟩

   literally: `image_const $ (rtrancl_const $ step_set) $ base_set`
   predicatified (`predicatify`, 2240–2241 — membership as a
   λ-abstraction) and re-curried (`ap_curry`, 2166–2171); the
   constant used is **`Transitive_Closure.rtrancl`** (2269).
4. The result is passed through `unfold_defs_in_term` (2281):
   `rtrancl_unfold [nitpick_unfold]: r^* ≡ (r^+)^=` (Nitpick.thy:
   49–50) rewrites `rtrancl` to reflexive-closure-of-`trancl`;
   `trancl` is a built-in (nitpick_hol.ML:390-ish table; consumed at
   nitpick_nut.ML:525–526 as `Op1 (Closure, …)`); `^=` (`sup r Id`)
   and `Image`/`Collect`/`case_prod` unfold or translate natively
   (`Id` → `Cst Iden`, nut 522).

So the FORL-level footprint is `Closure` + `Iden` + set union +
membership — Kodkod's native transitive closure
(nitpick_kodkod.ML:1075–1102 for opt reps, plus
`rep_to_binary_rel_rep`, nitpick_rep.ML:244ff).

### 4.3 Exactness

Within a scope, `base ∪ step* ⋅ base` is **exact** — no
approximation is introduced (unlike unrolling, which truncates at
`iter` steps): FORL's `^`/`*` is semantically the true transitive
closure on the finite universe (Kodkod unrolls it to saturation
internally, TAP 2010:806–809). This is why the starred branch simply
*replaces* the unrolling — no iterator type, no `iter` scope row, no
positive-occurrence truncation. Negative occurrences still get
`ubfp$p` (the star trick is inside the `Pos` branch only). The
speedup claim (TAP 2010:807–809): several times faster than explicit
unrolling on some problems.

### 4.4 Display and current port status

- Model output: `base$p`/`step$p` display as `p.base`/`p.step`
  (mixfixes nitpick_model.ML:77–78, applied at 811–816 with the
  wacky-syntax constants from `add_wacky_syntax`, 91–112); they
  appear in the `show_consts`-gated "Constants" block like other
  fabricated constants (§6.3).
- **M3 port status of `Closure` (verified in the working tree)**:
  the nut constructor exists
  (Refute_ModelFinder_Nut.sml:26/109/156), the rep helper
  `rep_to_binary_rel_rep` is ported
  (Refute_ModelFinder_Rep.sml:313–360), and the Kodkod translation
  is ported for both opt and non-opt reps
  (Refute_ModelFinder_Kodkod.sml:2189–2222) with `binary_rel_types`
  *generalized to curried HOL4 relations* (`'a -> 'a -> bool` as
  well as `('a # 'a) -> bool`, lines 1707–1715). What is missing is
  only the **producer**: no case in the ported `nut_from_term`
  builds `Op1 (Closure, …)` (grep-verified). M4 makes it reachable
  by (a) recognizing `relation$TC` applications and (b) emitting the
  starred term. Same holds for `Converse`/`Composition`
  (kodkod cases at 2169, 2334) if `relation$inv`/`relation$O` are
  added to the built-in list — optional (PLAN_M3.md §3.26).

---

## 5. Coinductive

### 5.1 What changes (gfp duals)

- **Recognition**: `fixpoint_kind_of_rhs` returns `Gfp` for
  `gfp $ Abs`; the `gfp` flag is computed at the two consumers
  (preproc 614, hol 2160) and stored in `wf_cache` as the first
  component of the pair.
- **WF check**: identical machinery — `uncached_...` does not look
  at the kind at all; a coinductive predicate whose recursion is
  well-founded has a unique fixpoint too, so the direct equation is
  used the same way. The verbose message prefixes "co"
  (nitpick.ML:309).
- **Skolemization branch** (preproc 614–632; dead in M3 by refusal
  rule 7 — the branch condition can only fire on raw inductive
  predicates, which M3 refuses upstream in the driver,
  Refute_ModelFinder.sml:106–119, 663): for `gfp = true` the pair is
  `(lbfp_prefix, disj)` (616) and the scrutinized polarity is
  **flipped first** (`polar |> gfp ? flip_polarity`, 622). Net
  effect:

  | Occurrence | Replacement | Why sound |
  |---|---|---|
  | `Neg` | `unroll$p 0` over `gfpit$` iterator | r₀ = True ⊒ r₁ ⊒ … ⊒ gfp; over-approx at negative positions |
  | `Pos` | `lbfp$p` | any fixpoint q ⊑ gfp ⇒ q x̄ ⟹ p x̄ |
  | `Neut` | `λx̄. unroll$p 0 x̄ ∨ lbfp$p x̄` | disjunction of both bounds |

- **Unrolling direction**: the generated equation is syntactically
  identical (`unroll$p i x̄ = body[unroll$p (Suc i)]`, 2304–2323 —
  the code is shared); the *base case* differs semantically:
  exhausting the iterator produces three-valued unknown, which at a
  **negative** position is treated as True in the sound problem —
  the paper's `r₀ x̄ ≃ True` (TAP 2010:764–767).
- **Star trick**: explicitly disabled for gfp (`not gfp` in the gate,
  2299).
- **Iterator type**: `gfpit$` prefix (303); everything in §3.3
  applies (both prefixes are handled by `is_fp_iterator_type`).
- **Verdict**: nothing coinductive-specific; `none_true wfs` covers
  the shared `wf` option. (The codatatype `bisim_depth`/
  `codatatypes_ok` machinery is a separate M4 topic — bisimulation
  concerns codatatype *values*, not coinductive predicates.)
- **Model display**: `lbfp$p` assignments print with `≥`
  (`assign_operator_for_const`, nitpick_model.ML:846–854: `ubfp` ⇒
  `≤`, `lbfp` ⇒ `≥`, everything else `=`) — the model's value for a
  fixpoint-bound constant is only a bound on the real predicate.

### 5.2 M3 dead-code inventory now activated

The M3 plan kept these slots dead: preproc branch 609–633
(m3-preproc.md §9 row A3'), `wf_cache`/`tac_timeout` fields
(hol_ctxt rows 14/29), `intro_table` (row 23, present-but-empty in
the port at Refute_ModelFinder_HOL.sml:1781), config fields
`wf`/`star_linear_preds`/`iter`/`tac_timeout`
(Refute_Core.sml:75/95/100–101; guards at 513–517 raise "not
implemented until M4" for non-default `star_linear_preds`/`iter`).
M4 activates all of them and removes the driver refusal
(Refute_ModelFinder.sml:106–119, 663–665).

---

## 6. Scope integration

### 6.1 The `iter` option → iterator cardinalities

- Option syntax: per-constant int lists,
  `iter <pred> = <ints>` / bare `iter = <ints>`; default
  `0,1,2,4,8,12,16,20,24,28` (nitpick_commands.ML:38); parsed with
  minimum 0 (`lookup_ints_assigns read_const_polymorphic "iter" 0`,
  225). The M3 config field `mf.iter : (term option * int list) list`
  (Refute_Core.sml:101) matches, currently pinned to `[(NONE, [0])]`.
- `all_scopes` receives `iters_assigns` (nitpick_scope.ML:509–517;
  call at nitpick.ML:887–889).
- **`block_for_type`** (251–273): an fp-iterator type gets a
  single-row block `[(Card iter_T, map (fn k => Int.max (0, k) + 1)
  (lookup via const_for_iterator_type))]` (265–268) — **cardinality
  = iteration count + 1** (the +1 accommodates index 0). For
  comparison, `bisim_iterator` uses `bisim_depths` the same way
  (262–263).
- There is **no `max_iter`**; the cap is semantic:
  **`repair_iterator_assign`** (343–354) clamps each fp-iterator
  card to `bounded_card_of_type k ~1 assigns (tuple of the
  predicate's arg types)` — unrolling deeper than the number of
  distinct argument tuples is pointless. (`bisim_iterator` is
  clamped to the sum of codatatype cards, 345–347.) Applied inside
  `scope_descriptor_from_combination` (364–376) after the ordinary
  card repair.

### 6.2 Which block?

Because iterator types are `is_number_type` (nitpick_hol.ML:515,
521), `is_type_fundamentally_monotonic` holds (nitpick.ML:356–359),
so they land in `mono_Ts` and their rows join the **single mono
block** (blocks_for_types, 275–282). One column index is chosen per
block (`project_block`, 225–228: every row in a block takes the same
column, clamped to its own length), so with the default 10-column
card row `1-10` and the 10-entry iter list, scope column k pairs
`card = k+1` with `iter = nth k [0,1,2,4,8,…]` — iteration depth
grows in lockstep with cardinality rather than multiplying the scope
space. The types reach `all_Ts` because the unrolled constant's type
`iter_T --> T` occurs in the preprocessed terms
(`ground_types_in_terms`, nitpick.ML:385).

### 6.3 Model display of unrolled predicates

Verified in `nitpick_model.ML`:

- Fabricated constants are **not hidden**: only `bisim` and
  `bisim_iterator_max` are filtered from the constants block
  (1018–1020). `unroll$p`, `base$p`, `step$p`, `ubfp$p`, `lbfp$p`
  all sit in `noneval_nonskolem_nonsel_names`, printed under
  "Constant:" only when **`show_consts`** is set (1027–1028; option
  default false).
- `user_friendly_const` (748–844) rewrites them for printing:
  - `unroll$p` (805–810): term `λi. p` (a lambda over a **`nat`**
    free variable named `iter_var_prefix`) — i.e. the display type
    shows `nat ⇒ …` with the iterator *uniterized*; the tuple rows
    of the relation keep the iterator argument, whose atoms print as
    nats counting down (523–524);
  - `base$p`/`step$p` (811–816): `p.base` / `p.step`;
  - `const_format` (680–698): for `unroll$p` recurses on
    `(original_name, range_type)` (681–682) so user `format`
    declarations for `p` apply to its unrolled avatar; for constants
    whose def is a fixpoint (691–695) the format groups the
    lfp-abstraction arguments — inductive predicates display curried
    the way they were declared.
- Assignment operator: `=` for `unroll$…`, `≤`/`≥` for
  `ubfp`/`lbfp` (846–854).
- Scope line: `pretties_for_scope` shows `iter p = k−1` rows only in
  verbose mode (165–168, 188–194); `multiline_string_for_scope`
  includes them for debug output (199–213).

---

## 7. HOL4 port

### 7.1 What `Hol_reln` actually defines

`Hol_reln`/`xHol_reln` → `Hol_mono_reln` (IndDefLib.sml:203–220,
496–515) → `new_inductive_definition`
(InductiveDefinition.sml:885–898). The constant is defined as the
**impredicative closure**, not an `lfp` application
(`derive_canon_inductive_relations`, InductiveDefinition.sml:
295–298):

    R = λargs. ∀R'₁ … R'ₙ. (all clauses closed under R'ᵢ) ⇒ R' args

(for a mutual group, *each* constant's definition quantifies over all
the primed relations and contains all clauses). The definitional
axioms are stored under `Theory.temp_binding` names
(`make_definitions`, 612–623), so there is no reliable
`def_of_const`-style path to a fixpoint functional — and no `lfp`
constant to pattern-match. **`fixpoint_kind_of_*` has no direct
port**; recognition and functional extraction go through the
artifacts below.

Saved theorems (`save_theorems`, IndDefLib.sml:177–184):
`NAME_rules` (conjunction of intro rules), `NAME_ind`,
`NAME_strongind` (+ `export_rule_induction (name ^ "_strongind")`),
`NAME_cases`. Monotonicity provisos are discharged at definition
time against the extensible monoset (`prove_monotonicity_hyps`,
InductiveDefinition.sml:562–573; monoset = `the_monoset` ref +
`"mono"` ThmSetData exporter, IndDefLib.sml:125–151) — so unlike the
Isabelle intro rules, everything Refute consumes is already an
unconditional theorem; the port needs no monotonicity reasoning of
its own.

### 7.2 Recognition and the fixpoint equation in HOL4

- **Recognizer** (already used by the M3 refusal,
  Refute_ModelFinder.sml:106–119): constant ∈ domain of
  `IndDefLib.rule_induction_map () : thm list KNametab.table`
  (IndDefLib.sml:61–103; sig 24–30). The map is keyed by every
  constant of a mutual group (`ind_thm_to_consts` pulls all
  conclusion-conjunct heads, 68–79). This is the
  `is_raw_inductive_pred` analog; "has intro rules" is implied.
- **The fixpoint equation is `NAME_cases`**:
  `⊢ ∀a₀…aₙ. R a₀…aₙ ⇔ disj of canonicalized clauses` — exactly the
  output shape of `raw_inductive_pred_axiom` (§1.3), already proven.
  Each disjunct is `∃vs. (a₀ = t₀ ∧ …) ∧ side ∧ R ū` after
  `canonicalize_clauses` (InductiveDefinition.sml:207–277). So:
  - wf path: emit the (instantiated) `NAME_cases` equation as the
    def axiom — no construction needed;
  - unroll path: take the cases RHS and substitute the applied
    occurrences of `R` by `unroll$R (Suc i)`
    (`Term.subst [R |-> mk_comb (unrolled, next)]` after stripping
    the LHS — types compose since `unrolled : iter_T --> T`);
  - linearity check: the disjunct/conjunct analysis of
    `is_linear_inductive_pred_def` (§4.1) transposes verbatim to the
    cases RHS (count applied occurrences of `R` per ∃-stripped
    disjunct; require conjunct head).
- **Intro rules** for the wf triples: `strip_conj` of `NAME_rules`;
  each conjunct is `∀vs. p₁ ∧ … ∧ side ⟹ R ū` — feed the
  `triple_for_intro_rule` port (premises via `strip_imp`/
  `strip_conj`).
- **Locating the theorems for a constant** — the stem problem: the
  theorems are saved under the *group stem* (first clause's head,
  `name_from_def`, IndDefLib.sml:501–507), which for mutual groups
  differs from the other constants' names. Robust recipe: try
  `DB.fetch thy (name ^ "_cases")`; on failure scan
  `DB.theorems thy` for `*_cases` entries whose equation heads
  include the constant (the `names_from_casethm` pattern,
  IndDefLib.sml:164–171). Cache the result in the mf_context.

### 7.3 `Hol_coreln` (CoIndDefLib) — what CAN be recovered

Definition shape (`derive_canon_coinductive_relations`,
CoIndDefLib.sml:30–33): the impredicative *greatest* fixpoint

    R = λargs. ∃R'₁ … R'ₙ. R' args ∧ (all clauses hold co-inductively for R')

Saved theorems (`save_theorems`, 163–171): `NAME_rules`,
`NAME_coind`, `NAME_cases` — and **nothing else**: the strongind
save and the `export_rule_induction` call are commented out
(167–169), `derive_strong_coinduction` is a TODO stub (173). So, as
m3-nitpick-hol.md verified, **no registry records coinductive
predicates**. Recoverable artifacts:

1. `NAME_cases` — the gfp fixpoint equation, same shape as the
   inductive one (constructed at 91–117); everything in §7.2 about
   functional extraction applies unchanged.
2. `NAME_coind` — the coinduction rule
   `⊢ ∀R'. (∀args. R' args ⇒ step[R']) ⇒ ∀args. R' args ⇒ R args`;
   its shape is distinctive enough for name-convention harvesting
   (scan theories for `*_coind` and key the head constants of the
   final conclusion), but nothing guarantees a non-Hol_coreln
   theorem doesn't match the name pattern — shape-check before
   accepting.
3. A Refute-side registration API (the PLAN §3.5
   `register_codatatype`-style route): explicit
   `register_coinductive_pred {const, rules, coind, cases}` plus a
   best-effort harvest of `*_coind`/`*_cases` pairs from ancestor
   theories. Recommended (§8 Q6); gfp-ness = membership in this
   registry, lfp-ness = membership in `rule_induction_map`, with
   registry priority if ever both.

### 7.4 Mutual (co)inductive groups — a real gap

Isabelle reduces mutual groups to a single sum-typed fixpoint
constant (§1.2), so unroll/ubfp/star always deal with *one*
predicate. HOL4's `Hol_reln` defines each constant separately with
no shared underlying constant (§7.1): `p`'s cases RHS mentions `q`
and vice versa. Naively unrolling only `p` leaves `q` raw (the
recursion through `q` would be unconstrained ⇒ unsound as a
*positive* approximation). Correct options: joint unrolling — one
iterator type for the group, mutual equations
`unroll$p i x̄ = body_p[p ↦ unroll$p (Suc i), q ↦ unroll$q (Suc i)]`
(sound by the same monotone-chain argument, since the paired
functionals are jointly monotone) — or refusal for mutual groups.
Detection is easy: the located `_cases` theorem has >1 conjunct, or
equivalently the strongind theorem in `rule_induction_map` mentions
several constants. See §8 Q5.

### 7.5 WF check via TotalDefn — API reality and hygiene

**Do not use the `defn`-based entry points.** `TotalDefn.guessR :
defn -> term list` and `proveTotal : tactic -> defn -> defn * thm
option` (TotalDefn.sig:10–11) both require a `Defn.defn`, and
constructing one (`Defn.Hol_defn`/`mk_defn`) **defines constants**:
`located_xDefine` snapshots the theory's constants and calls
`delete_support` to scrub them on completion
(TotalDefn.sml:58–61 and the `located_xDefine` body — `val snap1 =
thy_consts …; val defn = Defn.Hol_defn stem q; … delete_support defn
snap2 snap1`). Routing the wf check through defns would put runtime
definitions on the failure path — a direct PLAN §0.1 hazard, and
needless: the wf obligation here is not a function definition.

**The hygienic route** — everything needed is exported at the
tactic/simpset level and provably defines nothing:

1. Build the goal from the intro triples (port of
   `triple_for_intro_rule` + `wf_constraint_for`, §2.2), in HOL4
   idiom with *curried* `relation$WF : ('a->'a->bool) -> bool` and
   pair tuples (`pairSyntax.list_mk_pair`):

       ∃R. WF R ∧
           (∀vars. side₁ ⟹ R ⟨main-args₁⟩ ⟨concl-args₁⟩) ∧ …

   This is exactly the shape of HOL4's own termination goals — cf.
   `WF_REL_TAC` (TotalDefn.sml:606–614), which is literally
   `Q.EXISTS_TAC q THEN CONJ_TAC THENL [WF_TAC, TC-prover]`.
2. Candidate relations: a local generator patterned on `guessR`
   (TotalDefn.sml:458–511 — its substance needs only the
   (recursive-args, conclusion-args) matrix and the tuple domain
   type, both available from the triples; its helpers
   `mk_cmeasure`/`mk_lex_reln`/`mk_sized_subsets` are not exported,
   so ~100 lines are reimplemented). A useful first cut: measure of
   the whole tuple's TypeBase size, per-component size measures, and
   lex combinations of changed components.
3. Per candidate, under a timeout:

       EXISTS_TAC cand THEN CONJ_TAC THENL
         [WF_TAC,                                (* TotalDefn.sml:525–526 *)
          SOLVES (TC_SIMP_TAC (termination_ss()) [])]  (* 577–600; mk_term_tac 619–622 *)

   `WF_TAC = PRIM_WF_TAC (WF_thms())` resolves `WF (measure …)`,
   `WF ($< LEX …)` etc.; `termination_ss()` (577–591) assembles
   base_ss + termination_simps + TypeBase size/case defs +
   ARITH_DP_ss — a pure read of TypeBase, no theory writes. All
   pieces are exported (TotalDefn.sig:15–18, 20, 28, 31–32).
4. Timeout: `Timeout.apply (Time.fromReal (#tac_timeout mf))` per
   candidate (the config field exists and defaults to 0.5,
   Refute_Core.sml:95, 176). HOL4 tactic execution is pure ML over
   terms/theorems — interrupting it leaves no theory residue, unlike
   the cv substrate; no revert protocol is needed. Port the two
   caches: per-invocation `wf_cache` (already in mf_context) and a
   session-level `cached_wf_props` analog (bounded at 50, flushed on
   tac_timeout change, nitpick_hol.ML:2099–2102, 2131–2136).

Precision expectations: `lexicographic_order`/`sizechange` >
size-measure guessing on exotic recursions, but a wf miss only means
unrolling (sound, slower) — PLAN §3.5 and §6 already record this
risk as acceptable. Note Isabelle also runs `safe_tac` first
(2095) — the analog is a `rpt strip_tac`-style opener folded into
step 3's TC prover.

### 7.6 The iterator type in HOL4

`iterator_type_for_const` fabricates an undeclared type constructor
(§3.3); HOL4's `mk_thy_type` refuses undeclared operators, and
declaring types at runtime violates PLAN §0.1. The M3-D5 answer for
fabricated *constants* (reserved-prefix free variables) extends to
types as **reserved-prefix type variables**: `Type.mk_vartype`
accepts any string (non-standard names only emit a suppressible
warning — src/0/Type.sml:182–190), so
`mk_vartype "'refute$lfpit$even"` works with every kernel operation.
What is lost vs. Isabelle is the type *arguments* (used only by
`repair_iterator_assign`'s tuple-card cap and
`const_for_iterator_type`'s inversion); a pipeline-context side
table `iterator tyvar name ↦ {pred const, arg types, gfp}` restores
both. Scope machinery keys on `hol_type` and handles tyvars already.
Alternative (a static pool of declared nullary types in
refuteTheory) is rejected in-recommendation: it caps the number of
distinct unrolled predicates per goal and still needs the side
table. See §8 Q1.

Everything else in §3.3 ports mechanically: `refute$zero`/`refute$suc`
occurrences at iterator tyvars can reuse the ordinary
`num$0`/`num$SUC`-style treatment Isabelle uses — but since HOL4
constants cannot be instantiated at a type variable unless
polymorphic (SUC is `num->num`), the port instead uses M3-D5
reserved *variables* `refute$iterzero$…`/`refute$itersuc$…` (or one
polymorphic pair of fabricated names) recognized by the nut layer
exactly where Isabelle checks `is_iterator_type`
(nitpick_hol.ML:1371–1372, nut 529–531/540–542). The Kodkod side
needs no change: the M3 port already shares the trailing offset
block and tabulates `suc_rel` over it (PLAN_M3.md §3.31's
`nat_j0 = int_j0 = main_j0` invariant).

### 7.7 M4 insertion points in the current tree (verified)

| Site | Today (M3 tip) | M4 change |
|---|---|---|
| Refute_ModelFinder.sml:106–119, 663–665 | refusal on `rule_induction_map` hits | delete; predicates flow into the pipeline |
| Refute_ModelFinder_Preproc.sml:96–200 (skolemize) | no constant case | add the 609–633 branch (constant occurrences are named terms here, not de Bruijn — the port's skolemizer works on named variables) |
| Refute_ModelFinder_HOL.sml:210, 246–253, 1778–1785 | `wf_cache` ref, `simp_table` ref, empty `intro_table` | populate intro_table from `NAME_rules`; add `add_simps`; add recognizers (`is_raw_inductive_pred` = rule_induction_map ∪ coinductive registry; `fixpoint_kind_of_const` shaped on the two registries) |
| Refute_Core.sml:75, 95, 100–101, 156, 176, 181–182, 513–517 | `wf`, `tac_timeout`, `star_linear_preds=false`, `iter=[(NONE,[0])]` + M4 guards | lift guards; flip defaults to Isabelle's (`star_linear_preds=true`, `iter=[(NONE,[0,1,2,4,8,12,16,20,24,28])]`) |
| Refute_ModelFinder_Scope.sml (no iterator code) | `iters_assigns` absent | add iterator block rows, `repair_iterator_assign`, `is_asymmetric_non_data_type` coverage, scope printing |
| Refute_ModelFinder_Nut.sml | `Closure` constructor unused | producer cases: `relation$TC`, iterator zero/suc markers, unrolled-const nicknames |
| Refute_ModelFinder_Model.sml | no prefix cases | `unroll$`/`base$`/`step$`/`ubfp$`/`lbfp$` display rules + `≤`/`≥` assign operators; iterator-atom → nat decode |
| refuteScript.sml | — | `refute_unfold` entry `RTC R = RC (TC R)` from `relationTheory.TC_RC_EQNS` (src/relation/relationScript.sml:537–545; `RC_DEF` at 108–109 unfolds definitionally) — the `rtrancl_unfold` analog |

---

## 8. Open questions

Ranked owner-decision candidates; evidence sections cited.

- **Q1 — Iterator type representation.**
  (a) Reserved-prefix *type variables* + pipeline side table (§7.6);
  (b) static pool of declared nullary types `refute$it0…itN` in
  refuteTheory + side table.
  Pros (a): unbounded, zero theory footprint, mirrors M3-D5, tyvar
  scope rows already work; cons: tyvars in pipeline terms must not
  collide with goal tyvars (goal is monomorphic post-front-end —
  collision-free by construction) and `mk_vartype` warning must be
  silenced/tolerated. Pros (b): "real" types; cons: arity cap,
  still needs the side table, permanent theory content for a purely
  internal artifact. Evidence favors (a).
- **Q2 — WF prover assembly.** Goal-plus-candidates via exported
  TotalDefn tactic pieces, no `defn` construction (§7.5) vs. reusing
  `guessR`/`proveTotal` behind a snapshot/revert wrapper. The
  defn route imports the M2-style revert liability for zero gain
  (the wf goal isn't a definition); recommendation-relevant fact:
  every needed tactic/simpset is exported and side-effect-free.
  Sub-decision: candidate-generator strength (start with
  tuple-size + per-component + lex; extend on corpus evidence —
  misses only cost unrolling precision).
- **Q3 — Source of the fixpoint functional.** `NAME_cases` (already
  a theorem, canonical disjunct shape, §7.2) vs. re-deriving from
  the raw closure definition (temp-bound, impredicative — would
  need bespoke surgery). `NAME_cases` is strictly better; the raw
  definition should stay un-unfolded (add Hol_reln constants to the
  never-inline set exactly as Isabelle keeps `is_equational_fun`
  constants, §1.3).
- **Q4 — Theorem location / stem resolution.** `DB.fetch (thy)
  (name ^ "_cases")` fast path + `*_cases` scan fallback keyed by
  equation heads (§7.2), cached in mf_context. Alternative: extend
  IndDefLib upstream to register cases/rules per constant — cleaner
  long-term but touches core (see Q6).
- **Q5 — Mutual groups.** (a) Refuse mutual (co)inductive groups in
  the first M4 cut (`Unknown ["mutual inductive predicate …"]`,
  detection via multi-conjunct `_cases`, §7.4); (b) joint unrolling
  with a shared iterator. (b) is sound and not conceptually hard
  (paired monotone chain) but multiplies the new-code surface
  (shared iterator plumbing, per-member ubfp constants, linearity
  never applies). Evidence: Isabelle never faces the case (sum-typed
  reduction); Nitpick_Examples' Induct corpus is single-predicate
  heavy. Recommendation-shaped: (a) first, (b) as a recorded
  follow-up.
- **Q6 — Coinductive registration.** Refute-local registry +
  harvest of `*_coind`/`*_cases` (shape-checked) vs. patching
  CoIndDefLib to export a "coinduction" ThmSetData registry
  (mirroring `export_rule_induction`; the hook site is the commented
  block at CoIndDefLib.sml:167–169). The upstream patch benefits
  every tool and is ~20 lines, but changes core theory data and
  needs its own review cycle; the local registry works today and the
  harvest can be replaced by the registry lookup later.
- **Q7 — Star-trick surface constants.** Emit the starred term with
  `relation$RTC` + the `TC_RC_EQNS` unfold (§7.7) so only `TC` needs
  nut support (recommended — one new built-in), vs. hand-emitting
  `TC ∪ Id`-shaped terms (no unfold lemma, slightly less faithful to
  upstream structure). Also decide whether `relation$inv`/`relation$O`
  join the built-in list now (Converse/Composition translations are
  already ported, §4.4) — free precision, small recognizer cost.
- **Q8 — `wf`/`iter` option keying.** Isabelle keys both on
  (polymorphic) constants with `triple_lookup`/`const_match`. The M3
  config already stores `term option` keys; the port needs only the
  `const_match` analog (match up to type instantiation). No real
  alternative — record as settled-by-plan.
- **Q9 — `Nats`/`fold_graph'` hard-wired wf list.** Drop both (no
  HOL4 analog in M4 scope); if an ITSET/fold ersatz arrives later,
  its wf-ness rides the same list. Trivial, record in code comment.
