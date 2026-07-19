# Refute M4 — Nitpick depth: implementation plan

Detailed plan for milestone M4 of `.agent-files/PLAN.md` §4. Researched
against the Isabelle2025-2 snapshots in `.agent-files/source/`
(`nitpick_mono.ML`, `prop_logic.ML`, `sat_solver.ML` — the latter two
newly snapshotted — read in full; `nitpick_preproc.ML`,
`nitpick_hol.ML`, `nitpick_scope.ML`, `nitpick_nut.ML`,
`nitpick_kodkod.ML`, `nitpick_model.ML`, `nitpick.ML`, `kodkod.ML`,
`kodkod_sat.ML`, `nitpick_commands.ML`, `Nitpick.thy` re-read in the
M4-relevant regions), the Kodkodi 1.5.7 component source, the complete
`Nitpick_Examples` corpus in the local Isabelle2025-2 distribution,
the TAP 2010 / JAR 2011 papers, and the HolRefute implementation at
the clean M3 tip (`5cdf70e2f`). Primary `file:line` evidence lives in
the seven M4 research reports (`research/m4-*.md`, see
`research/INDEX.md`); this plan cites them as `[report §n]`. Facts
marked **[deviation]** intentionally differ from Isabelle; each names
its reason.

The M3 execution environment (PLAN_M3 §0: Kodkodi 1.5.7 component,
ARM64 MiniSat JNI, `HOL4_KODKODI`/`HOL4_JAVA_EXECUTABLE` in
`~/.zshenv`) is unchanged and remains the prepared offline host; the
implementation agent re-runs the same preflight and must not use the
network.

## 1. Scope

M4 delivers full Nitpick depth on top of the M3 Kodkod core:

- the **monotonicity calculus** (`Refute_ModelFinder_Mono` +
  `Refute_PropSat`) with scope-block fusion and **datatype
  finitization**;
- **native type variables** in the MF backend (the calculus's real
  payoff; M4-D1);
- the three deferred preprocessing passes: **specialization**,
  **boxing/uncurrying**, **binary integers** (`binary_ints`/`bits`);
- **(co)inductive predicates**: wf check (defn-free TotalDefn-style
  prover) → direct fixpoint equation; unrolling through iterator
  types; the star trick for linear predicates; **joint unrolling of
  mutual groups** (M4-D6); `Hol_coreln` recognition via a new
  CoIndDefLib registry (M4-D7);
- **codatatypes + bisimulation** (SUB axioms, `bisim_depth`,
  post-hoc recheck, cyclic-value display) with built-in registrations
  for `llist`/`ltree`/`itree`/`itreeTau` (M4-D8);
- **quotients** (`register_quotient`, `Quot`/`quot_normal` encoding)
  and **raw typedefs** (`register_typedef` + soundness guard, M4-D9);
- **`need`** (value pinning) and **`whack`** unlock;
- **incremental multi-model** (`max_potential`/`max_genuine` > 1,
  global budgets, M4-D10) and the `format` model transformation;
- option surface complete: `specialize`, `box`, `binary_ints`,
  `bits`, `star_linear_preds`, `iter`, `bisim_depth`, `finitize`,
  `whack`, `need`, `tac_timeout` (first consumer), `format`;
- acceptance: the ported `Nitpick_Examples` subset (~205 lemmas /
  ~320 invocations) plus the Mono_Nits unit suite and HOL4-authored
  supplements (M4-D11).

Out of scope (M5 per PLAN §4): narrowing, smart generators,
`find_unused_assms`, documentation chapter, `lbtree`/`path`
registrations, quotient/typedef DB harvesting (recorded follow-ups),
`merge_type_vars` (follow-on to M4-D1).

**Hard invariant (PLAN §0.1)** binds every M4 component. The MF
pipeline stays pure ML over terms: fabricated constants and *types*
use the reserved-name discipline (M3-D5 extended — reserved type
variables for iterators, reserved free variables for retyped
constants); the wf prover is assembled from exported tactics and
provably defines nothing [m4-inductive §7.5]; all registrations are
session-level ML state; theory content is static build-time ancestry
in `refuteTheory` only. `theory_tests` regressions extend to the new
paths.

## 2. Owner decisions for M4 (settled 2026-07-19)

| # | Decision | Choice |
|---|----------|--------|
| M4-D1 | MF type variables | **Native tyvars**: the MF backend consumes the pre-monomorphization goal (assumptions folded); type variables become ground scope types with card rows (default 1-10), mono-fused per the calculus; models display fake atoms `a1, a2, …` via M3-D5 markers. Restores the calculus's scope-fusion payoff — vacuous under rf-instantiation [m4-mono §12.5] — and lifts the rf card ≤ 6 cap. Front-end: backends declare whether they receive monomorphized instances or the polymorphic original (§4). Certification is preserved by cert-side rf-instantiation of fake atoms (§4.3) **[deviation** — Isabelle has no certification**]**. `merge_type_vars` recorded as a compatible follow-on, not in M4. Rejected: port-for-finitization-only (calculus not worth it alone). |
| M4-D2 | Mono SAT solver | **Port the Prop_Logic subset + cdclite** (~350 lines, in-process, no dependencies) as `Refute_PropSat` — Isabelle's effective default (`dptsat` no longer exists; externals unconfigured) [m4-mono §5.2, §12.4]. JVM-free unit-testable. Rejected: HolSat external minisat (per-query process in a 0.5 s inner loop), naive DPLL (paper records 1 s-limit instances). |
| M4-D3 | Finitization trust | **Fix the `do_notin_mtype_fv` A-atom concreteness bug** (mono.ML:438–443 contradicts paper Def 6.3 and the file's own V-case; the fix adds constraints — sound direction) with a comment citing [m4-mono §11.3] and a regression test; **keep Isabelle-parity verdicts**: calculus-driven (smart) finitization yields Genuine (`sound_finitizes` counts user-forced entries only) — certification and the soundness corpus are the independent nets. Rejected: bug-for-bug (the site is on the one soundness-relevant mono path), QuasiGenuine downgrade (diverges from upstream corpus verdicts). |
| M4-D4 | Retyped constants | **Reserved-variable replacement**: binarize/box rewrite constant occurrences whose new type is outside the HOL4 type scheme (`SUC : word→word` etc.) to M3-D5 reserved free variables carrying the original name; genuinely polymorphic applications are retyped by instantiation. Downstream is already reserved-var-clean (reserved vars → `ConstName` nuts) [m4-preproc §7.2, §8 Q1]. Rejected: nut-layer retyping (boxing's polarity/equation-context decisions don't survive the move; later term passes expect boxed terms), real theory constants (unbounded constant zoo). |
| M4-D5 | Binarize trigger | **Ship Suc-free restatements** of the common list/arith equations in `refuteTheory` (`refute_simp`/`refute_unfold`) so `binary_ints = smart` fires as upstream's does — Isabelle's own Nitpick.thy 97–115 device [m4-preproc §5, §7.4]. The trigger/blocker predicates port verbatim (adapted to syntactic numeral recognition, minor decision 20). Rejected: opt-in-only smart mode, weakened blocker (novel pass semantics). |
| M4-D6 | Mutual groups | **Joint unrolling now** (owner override of the refuse-first recommendation): mutual (co)inductive groups get one shared iterator, lockstep equations, per-member any-fixpoint bound constants, and a joint wf check over a sum-typed relation; star trick restricted to singleton groups. Design in §7.6 — this is designed new code, not a port (Isabelle never faces mutual groups: its package reduces them to one sum-typed constant [m4-inductive §1.2, §7.4]). |
| M4-D7 | Coinductive recognition | **Patch CoIndDefLib**: add a coinduction ThmSetData registry mirroring `IndDefLib.export_rule_induction` (~20 lines at the prepared hook site, CoIndDefLib.sml:167–169); every `Hol_coreln` registers from then on; whole-tree rebuild gives complete coverage. A Refute-side `register_coinductive_pred` API is *not* added in M4 (the registry covers Hol_coreln; hand-rolled gfp definitions remain unsupported, refused with a reason). Rejected: name-convention harvest (heuristic, per-tool). |
| M4-D8 | Codata registrations | **Lazy load-time table** in `Refute_ModelFinder_HOL` keyed by `{Thy,Tyop}`, entries built on demand guarded by theory ancestry, plus the public session-level `register_codatatype` API; built-ins: `llist$llist`, `ltree$ltree`, `itree$itree`, `itreeTau$itree`. **`stream` is dropped from PLAN §3.5's list** — it is a type abbreviation `:num -> 'a`, unregistrable by construction (PLAN amended). The `Vis` continuation caveat (bisim degrades to graph equality on function arguments) is documented, matching Isabelle [m4-codata §4.4, §7 Q1/Q2]. Rejected: ThmSetData theory registry (forces coalgebras ancestry on refuteTheory; persists Refute data into user theories), llist-only. |
| M4-D9 | Typedefs | **`register_typedef {ty, abs, rep, absrep_thm}` API + detection guard**: membership + inverse axioms ported against HOL4's bijections shape; goals mentioning Abs/Rep-style constants of *unregistered* typedefs degrade to `Unknown` (refuse-rather-than-lie — closes the spurious-Genuine soundness hole [m4-codata §7 Q5]). DB-pattern harvest recorded as an M5 follow-up. Rejected: guard-only (Typedef corpus unportable), harvest-now (heuristic, needs its own validation). |
| M4-D10 | Multi-model semantics | **Global budgets + genuine-stops-potential**: `max_genuine`/`max_potential` thread through the instance fold as one remaining budget (degenerate at maxes = 1, and trivially so for MF under M4-D1's singleton instance); once any Genuine model exists — including certification-promoted unsound models — the potential budget is zeroed and unsound problems dropped, extending upstream's rule (nitpick.ML:766–775) to the certification path [m4-driver §7 Q2/Q6]. Rejected: per-instance budgets (option meaning not honored), symmetric keep-hunting. |
| M4-D11 | Acceptance corpus | **Hotel_Nits ported** (pinned-cards invocation — the only records × inductive × format combination); **re-baseline policy** for Isabelle's flagged "unfortunate" potentials (pin our empirically observed verdict, loosened `{Genuine, Potential}` expectation only for those flagged cases; semantic potentials stay pinned); **30 s per-case cap at HOLSELFTESTLEVEL = 2** for the full ~320-invocation subset, `sat4j_smoke` flags kept, re-tiering only if measured wall time exceeds ~10 min [m4-examples §5 Q1/Q2/Q5]. |

## 3. Minor decisions settled by this plan

Grouped by area. Each is a recorded default, not an open question.

### Mono / finitization

1. **Timeout structure**: one solver call under the remaining
   `tac_timeout` budget; Isabelle's 0.02 s `ml_solver_timeout` +
   "auto" fallback degenerates to "same solver, longer budget" when
   only cdclite exists — observable behavior identical, so the
   two-stage dance is not ported **[deviation**, cited in code**]**
   [m4-mono §14 Q3]. The trivial all-false/all-true valuation
   shortcut and forced-literal extraction are kept. `tac_timeout`
   default stays 0.5; `Timeout.apply` + `handle ⇒ false` exactly as
   nitpick.ML:360–363.
2. **Hand-written mtypes, minimal parity set**: `FINITE`, `SUBSET`,
   `If`, pairs, selectors/constructors, equality/quantifiers, with
   `IN x A` treated as the application `A x` (HOL4 sets are
   functions; at least as precise as Isabelle's built-in `Set.member`
   treatment [m4-mono §12.1]). `relation$TC` gets the fragile-set-op
   mtype iff decision 15 makes it nut-built-in (mono and translation
   must agree on unfolding); `inv`/`O`/`Id` stay unfolded in M4 —
   follow-up keyed to their built-in promotion [m4-mono §14 Q4].
3. **`MTYPE`/`BAD` escape**: caught in the HOL4
   `is_type_actually_monotonic` wrapper — trace-level report, return
   `false` **[deviation**: upstream lets `BAD` crash the invocation;
   mono must never take down a refutation**]** [m4-mono §14 Q5].
4. **`num` is deep**: the port classifies `num` (and word types) as
   `is_data_type_deep` so smart finitization never touches the
   tabulated-arithmetic types — port constraint, upstream parity
   (nitpick.ML:382–384) [m4-mono §14 Q8].
5. **Module layout**: `Refute_PropSat.sml` (prop_formula, smart
   constructors, eval, defcnf, cdclite) as a separate JVM-free
   testable module; `Refute_ModelFinder_Mono.sml` loaded between HOL
   and Scope, mirroring Isabelle's dependency order [m4-mono §13].
6. **Calculus seam**: the driver builds
   `actually_monotonic = fn T => Timeout.apply … (Mono.formulas_monotonic context binarize T (nondef_ts, def_ts)) handle _ => false`
   and passes it through the existing `mono_partition_with`
   (Refute_ModelFinder_Scope.sml:588–602) — no Scope change; adds
   `is_type_kind_of_monotonic` (user `SOME false` blocks, else the
   calculus *without* the fundamental shortcut, nitpick.ML:364–367)
   for finitization; ports the verbose monotonicity messages
   [m4-mono §10.2, m4-driver §5.2].
7. **Finitization plumbing**: `finitizable_dataTs` parameter added
   through `all_scopes → scope_from_descriptor →
   data_type_spec_from_scope_descriptor → has_exact_card`; the
   `complete`/`concrete` facto pairs become genuinely facto-sensitive
   (M3 minor decision 27 prepared the shapes); `sound_finitizes =
   none_true finitizes` joins `genuine_means_genuine`; the
   `finitize`/`bisim_depth` hints join `authenticity_reasons`
   [m4-mono §10.2, m4-driver §5.3, §5.7]. `finitize` default becomes
   `[(NONE, NONE)]` (global smart row, Isabelle parity).
8. **Harmless/bounteous axiom filter**: ported with `harmless_consts`
   respelled to the arithmetic `<`/`≤` analogs by `original_name`;
   `bounteous_consts = [bisim]` live once codata lands [m4-mono §13].

### Preprocessing (specialize / box / binarize)

9. **Reserved namespaces for specialization's schematic vars**:
   the shifted axiom Vars reuse the M3 value-var family; new
   `refute$b<i>$` (bound stand-ins) and `refute$c<j>$` (congruence
   vars) families are added to the Names module and to `close_form`'s
   closable set — provenance-preserving, per-family display
   [m4-preproc §8 Q4].
10. **Binary-int word type is named `bitword`** **[deviation**, pure
    naming**]**: `words` is an ancestor of `refuteTheory`, so a
    `refute$word` Tyop would parse-clash with `words$word`
    interactively; the name never surfaces in models (decoding erases
    it) [m4-preproc §8 Q2].
11. **Uncurrying stays coupled to `box`** (Isabelle's 1260–1263;
    un-boxed uncurrying is an untested upstream configuration) —
    reaffirms [m3-preproc Q5]; the iterator-type first-argument
    exception (preproc 96–97) is written in from the start because
    M4's unrolling makes it live [m4-preproc §8 Q5, §7.6].
12. **Congruence axioms port as-is** (no cap; `special_max_depth =
    20` and the eligible/static filters bound the population)
    [m4-preproc §8 Q6].
13. **Box card-row transfer**: the port implements the unboxing
    `type_match` and `repair_cards_assigns_wrt_boxing_etc` transfer
    so user `card` rows on fun/pair types govern the matching boxed
    datatypes; a dedicated selftest pins it (silent ignoring is the
    failure mode) [m4-preproc §8 Q7].
14. **Binarize trigger adaptation**: `should_use_binary_ints` scans
    for numeral literals via `numSyntax`/`intSyntax` (`|j| > 3`,
    threshold 3) instead of `numeral_prefix` constants — M3 decision
    24's syntactic-numeral deviation carried through; blockers
    (`SUC` on def-LHS, gcd/lcm/frac constants) port verbatim; the
    "binary_ints will be ignored" warning ports (nitpick.ML:387–394;
    there is **no** re-run mechanism — verified [m4-driver §5.1]).
    `check_bits` is ported (upstream kodkod 83–95, missing in M3).
15. **Relation built-ins**: `relation$TC` joins the nut built-in list
    producing `Op1 (Closure, …)` (translation already ported and
    golden-tested); the starred term is emitted with `relation$RTC` +
    a `refute_unfold` entry `RTC r = RC (TC r)` from
    `relationTheory.TC_RC_EQNS` (+ `RC_DEF` unfold) so only `TC`
    needs nut support. `relation$inv`/`relation$O` promotion
    (Converse/Composition are ported and reachable) is done in the
    same commit — free precision, small recognizer cost
    [m4-inductive §8 Q7, m3 minor decision 26].
16. **Preproc pipeline placement**: specialization is Stage A/B
    (once on the skolemized goal, once per collected axiom inside
    `add_axiom`, depth-capped at 20), congruence axioms appended to
    `def_ts`; `do_middle = binarize ? binarize #> box ? uncurry #>
    box ? box_fun_and_pair` inserted between `axioms_for_term` and
    the `do_tail` maps; need terms get unfold + `do_middle` only;
    the preproc return tuple regains `need_ts` and `binarize`
    (6-tuple) and the one caller changes [m4-preproc §1].
17. **Boxed-type display**: `unarize_unbox_etc` erasure at
    reconstruction, `[boxed]` tags under `show_types`,
    `special_funs`/`format` lookups key on unboxed types
    (the display lookup unboxes before the alist find)
    [m4-preproc §3.6, §7.6].

### Inductive predicates

18. **Iterator types are reserved type variables**
    (`mk_vartype "'refute$lfpit$<pred>"` etc.) with a pipeline-context
    side table `tyvar ↦ {pred, arg types, gfp}` replacing Isabelle's
    type-argument carrying; zero theory footprint; goal is
    tyvar-collision-free for monomorphic goals, and under M4-D1 the
    variant-renaming pass (decision 31) covers polymorphic goals'
    tyvars too [m4-inductive §7.6, §8 Q1].
19. **Iterator zero/suc**: reserved variables
    `refute$iterzero$…`/`refute$itersuc$…` recognized by the nut
    layer exactly where Isabelle checks built-in `0`/`Suc` at
    iterator types (→ `Cst (Num 0)` / `Cst Suc`; the tabulated
    `suc_rel` over the shared trailing block needs no change)
    [m4-inductive §7.6].
20. **Fixpoint source is `NAME_cases`** — already the exact output
    shape of `raw_inductive_pred_axiom`, proven at definition time;
    the raw impredicative closure definition is never unfolded
    (Hol_reln/Hol_coreln constants join the never-inline set exactly
    as `is_equational_fun` constants) [m4-inductive §8 Q3, §1.3].
21. **Theorem location**: `DB.fetch thy (stem ^ "_cases")` fast path
    + `*_cases` scan fallback keyed by equation heads, cached in
    `mf_context` [m4-inductive §8 Q4].
22. **WF prover is defn-free** (PLAN §0.1): goal
    `∃R. WF R ∧ ⋀ constraints` built from the intro triples
    (`NAME_rules` conjuncts), candidates from a local ~100-line
    generator (whole-tuple TypeBase size measure, per-component
    measures, lex combinations of changed components), each tried as
    `EXISTS_TAC cand THEN CONJ_TAC THENL [WF_TAC, SOLVES (TC_SIMP_TAC
    (termination_ss()) [])]` under `Timeout.apply (#tac_timeout mf)`.
    `TotalDefn.guessR`/`proveTotal` are **not** used (constructing a
    `defn` defines constants — verified hygiene hazard). Both caches
    ported: per-invocation `wf_cache` (exists) and a session-level
    prop cache (bound 50, flushed on `tac_timeout` change). A wf miss
    costs unrolling precision only [m4-inductive §7.5, §8 Q2].
23. **`unrolled_preds` stays dropped** (vestigiality re-confirmed for
    the M4 paths); the real unrolling state is the mutable
    `simp_table` (an `add_simps` analog is added) plus `wf_cache`
    [m4-inductive §3.6].
24. **`wf`/`iter` option keying**: `const_match` analog — match by
    `{Thy,Name}` + type instance-of — for `triple_lookup` on the
    existing `term option` keys. For mutual groups, `iter` is looked
    up per member and the group takes the first member with an
    explicit row (document in the option's help text)
    [m4-inductive §8 Q8].
25. **Hard-wired wf list**: `Nats`/`fold_graph'` dropped (no HOL4
    analog in M4 scope; code comment records it)
    [m4-inductive §8 Q9].
26. **Display**: `unroll$p` prints as `λi. p` over a `num`-typed
    iterator display variable (iterator atoms decode as remaining
    unrollings `k − j − 1`); `base$p`/`step$p` as `p.base`/`p.step`;
    `ubfp`/`lbfp` assignments print with `≤`/`≥`; all under
    `show_consts` [m4-inductive §6.3].
27. **`print_wf`** verbose dump of the wf cache ports
    (nitpick.ML:307–317, "co" prefix for gfp).

### Codatatypes / quotients / typedefs

28. **Classification override audit**: after registration both
    `is_codatatype` and `is_raw_free_datatype` hold for
    llist/ltree/itree — every consumer branching on "free datatype"
    checks `is_codatatype` first (constructor lookup already does;
    the classification predicates are audited and a unit test pins
    llist's `co = true` spec). This also fixes the latent M3
    completeness bug (cyclic countermodels unreachable for
    TypeBase-registered codatatypes) [m4-codata §5.8, §7 Q3].
29. **Bisim scaffolding in refuteTheory** (part 4):
    `new_type ("bisim_iterator", 0)`; constants
    `bisim : bisim_iterator -> 'a -> 'a -> bool`,
    `bisim_iterator_max : bisim_iterator`,
    `bisim_suc : bisim_iterator -> bisim_iterator`,
    `bisim_zero : bisim_iterator`, `Quot : 'a -> 'b` — all bare
    `new_constant`s, no defining equations (semantics is per-problem
    axioms, Nitpick.thy parity). `bisim_suc`/`bisim_zero` are the
    typed replacement for Isabelle's ill-sorted `Suc`/`0` at
    `bisim_iterator` **[deviation** forced by the kernel; translated
    exactly like built-in `Suc`/`0` over the iterator atom range**]**
    [m4-codata §7 Q6].
30. **`quot_normal` functions are reserved variables** (one per abs
    type, `refute$qn$<ty>` — distinct relations per type as upstream
    intends; a single polymorphic constant would merge them)
    [m4-codata §7 Q6(ii)].
31. **Naming-module production wiring** (closes an M3 gap): the
    variant-renaming pass (`rename_colliding_goal_vars`) and the
    entry assertion (`assert_user_goal`) exist and are unit-tested
    but were never called from `run_instance` [m4-impl §3.2]. M4
    wires both in — mandatory now that reserved *type variables* and
    more reserved families exist and (D1) polymorphic goals flow in.
32. **Quotient policy**: manual registration only in M4
    (`register_quotient` over the existing record shape); totality
    from the `equiv_thm` shape — total shape `∀x y. R x y = (R x =
    R y)` ⇒ `partial = false`, a bare `⊢ QUOTIENT R abs rep` ⇒
    default `partial = true` **[deviation**: Isabelle errors on
    unrecognized equivalence theorems; default-partial is sound — the
    extra axiom `R sel_a sel_a` is derivable for total quotients,
    merely redundant**]**. `rat` is *not* registered by default
    (frac/ersatz is its intended path; frac itself stays M5-optional)
    [m4-codata §7 Q4].
33. **Typedef detection guard**: constants recognized as Rep/Abs of
    an unregistered typedef (via the `<tyop>_TY_DEF` convention +
    signature shape) make the MF backend return
    `Unknown ["unregistered typedef <ty>: register with
    Refute.register_typedef"]` (M4-D9). Registered typedefs emit the
    membership axiom `∀a. P (REP a)` (derivable from the bijections
    theorem) + the two inverse axioms as def axioms; univ typedefs
    (P = K T) skip the membership axiom [m4-codata §3].
34. **Recheck depth**: `bisimilar_values` post-hoc recheck uses
    `max_depth = Σ codatatype cards` — sound by the atom-counting
    argument; ported as-is [m4-codata §7 Q8]. `bisim_depth` default
    flips `[~1]` → `[9]` (Isabelle parity); a selftest pins the
    capped-sync behavior (iterator card ≤ Σ codata cards, visible in
    scope printouts).
35. **Per-model verdict plumbing**: the static `genuine_means_genuine`
    conjuncts stay precomputed per instance; `MFM.certify` conjoins
    the per-reconstruction `codatatypes_ok` where the data already
    flows (minimal-diff option (a)) [m4-driver §7 Q4].
36. **Cycle handling in reconstruction**: `term_for_data_type` gains
    the `seen`-cut + cyclic variable + `safe_The (λω. ω = t[ω])`
    wrap; `ω` with ASCII fallback `"w"`; without this, activating
    `co` loops — ordering constraint for the implementation
    [m4-codata §5.5].

### Driver / bridge

37. **Smart solver selection**: `smart_sat_solver_name incremental` =
    first configured entry of the static list (upstream parity; on
    the prepared host non-incremental smart selects `MiniSat_JNI`,
    incremental smart still lands on SAT4J). The solver-forcing
    warning and verbose configured-solvers print port
    (nitpick.ML:427–447) [m4-driver §7 Q1].
38. **whack matching**: `{Thy,Name}` + type-instance matching for
    constants (upstream `term_match` semantics; `aconv` for the
    rest) — post-monomorphization goals can still hold several
    instances of one polymorphic constant [m4-driver §7 Q3].
39. **Over-delivery accounting ports bug-for-bug** (decrement by full
    `lib_ps` length, clamp on re-entry) with a comment citing
    [m4-driver §7 Q5] — M3 minor-decision-27 FIXME policy; observable
    only under over-delivery with `max_potential > 1`.
40. **`need` inference stays unimplemented** (upstream FIXME parity;
    `need` is opt-in; `NONE` ⇒ no needed-value reasoning)
    [m4-driver §7 Q7]. Need overflow (constructor atom range
    exhausted) yields the `[KK.False]` unsatisfiable-scope behavior,
    never a user error; sym-break is suppressed for datatypes
    occurring in needed values.
41. **`update_checked` hoisted** to cover the sound-SAT branch
    (upstream 714 marks checked in both branches; the M3 port missed
    the sound one — `scopes_checked` under-counts) [m4-driver §1.9].
42. **Batch-global `-max-solutions` fairness**: upstream semantics
    kept (the budget can be consumed by the smallest scope's models
    within one batch; the recursion re-solves the shrunken batch);
    the multi-model selftests must not assume model diversity across
    scopes within one batch [m4-driver §7 Q8].
43. **`format` implemented** (M3 left it consumer-less): the model
    output transformation (argument grouping via `const_format` /
    `format_term_type`, Hotel's `format = 2`) ports into
    `Refute_ModelFinder_Model`'s display path — required by the
    Hotel_Nits acceptance case [m4-impl §1.11, m4-examples §2.3].

### Corpus

44. **`The` lemmas dropped** (~40 across Core/Manual/Refute): HOL4
    has no definite-description operator; the Eps twins port via
    `$@`; `safe_The` handling is exercised through Eps only
    [m4-examples §5 Q3].
45. **Record-extension lemmas port as flat records** (point3d/4d;
    verdicts preserved, extension-the-feature has no HOL4 analog)
    [m4-examples §5 Q4].
46. **M3 refusal flips**: the `RTC` and GSPEC-over-inductive
    `ExpectUnknown` cases are rewritten to their real M4 verdicts as
    part of the corpus task [m4-examples §5 Q6].
47. **Mono_Nits ports whole** (69 assertions, minus the two `THE`
    terms — one replaced by `@`) as a JVM-free
    `Refute_ModelFinder_Mono` unit suite, not Kodkodi-gated
    [m4-examples §5 Q7].
48. **Mini_Nits/minipick not ported**; schematic-goal lemmas dropped
    without replacement [m4-examples §5 Q8/Q9].
49. **Multi-model tests are HOL4-authored** (no upstream baseline —
    the corpus never uses maxes > 1): `max_genuine = 3` on a
    3-element-enum equality goal asserting ≥ 2 distinct models;
    `max_potential = 2` on an essentially-existential goal
    [m4-examples §5 Q10].

## 4. Front-end: native type variables (M4-D1)

### 4.1 Backend input declaration

The backend record gains one field:

```sml
datatype goal_form = MonoInstances | PolyOriginal
type backend =
  { name : string, weight : int,
    configured : unit -> bool,
    requires : requirement,          (* ExecutableGoal | AnyGoal *)
    input : goal_form,
    run : config -> instance list -> outcome }
```

`Refute_Core.preprocess` computes, alongside today's rf-monomorphized
instance list, one **polymorphic instance**: the assumption-folded
`original` before tyvar instantiation (`goal`/`qc_gate` computed on
it as usual — the gate will report non-executability when tyvars
block EVAL, which `PolyOriginal` backends ignore anyway; `card = 0`).
`refute_problem` dispatches: `MonoInstances` backends (all QC) get
the rf instances exactly as today; `PolyOriginal` backends (MF) get
the singleton polymorphic instance. Goals without tyvars produce
identical inputs for both forms. QC behavior is byte-identical; the
QC selftest corpus must stay green unchanged.

### 4.2 MF-side changes

- `ground_types` already handles tyvars (the scope layer was built
  and test-pinned for them: `mf_scope_mono_partition` promotes a
  tyvar, the enumeration test pins a 3-tyvar cost ordering
  [m4-impl §4]); tyvars are never fundamentally monotonic, so the
  calculus (or user `mono` rows) decides block fusion — the paper's
  measured payoff [m4-mono §12.5].
- Model display: tyvar atoms use the existing fake-atom markers
  `a1, a2, …` (M3-D5); `show_types` lists the tyvar cards.
- The variant-renaming/entry-assertion pass (minor decision 31) runs
  on the polymorphic goal.
- The verdict machinery is unchanged: `no_poly_user_axioms` already
  degrades on polymorphic *axioms*; goal tyvars are fine (Isabelle
  parity — TFrees are supported, schematic tyvars never reach us).

### 4.3 Certification of polymorphic counterexamples **[deviation]**

A model binds goal variables to terms over fake atoms of tyvar `'a`
at card k. Because `'a` is a pure type variable (no constants or
axioms constrain it), the falsifying interpretation transfers along
any bijection to any k-element type. The certification copy therefore
instantiates `'a ↦ rf_k` and maps the k fake atoms to the k distinct
`rf_k` constructors (extending M3's cert-side `ARB` rewrite), then
runs `Refute_Cert.certify` as usual. Executable polymorphic goals
thus keep `Genuine` **with** `cert = SOME` (the M3 corpus pins
survive); `finite_type_size ≤ 6` no longer caps MF — models at
card > 6 certify via the rf family only up to `rf6`, beyond which the
result is Genuine-with-`cert = NONE` (legitimate per M3 §3.8; in
practice minimal counterexamples are small). Display keeps the fake
atoms; only the certification copy is instantiated.

### 4.4 Consequences

- MF runs once per goal (singleton instance): the M4-D10 budget
  threading is trivially satisfied for MF; the deadline loop
  simplifies but the fold structure is kept (generality, and QC-side
  reuse).
- The rf-instantiation machinery remains for QC (`finite_types`
  semantics unchanged).
- The QC-vs-MF differential corpus continues to compare cex
  *existence*; for polymorphic goals MF's bindings are fake-atom
  terms while QC's are rf terms — existence agreement is still the
  contract.

## 5. Monotonicity calculus (Refute_PropSat, Refute_ModelFinder_Mono)

Straight port of `nitpick_mono.ML` per the function-by-function map
[m4-mono §13], under minor decisions 1–8 and M4-D3:

- `Refute_PropSat`: `prop_formula` (True/False/BoolVar/Not/Or/And),
  smart constructors, `exists`/`all`, `eval`, `defcnf`, and the
  cdclite CDCL solver (sat_solver.ML:387–578) — models as
  `int -> bool option`; BSD-license provenance comment.
- `Refute_ModelFinder_Mono`: mtypes (MAlpha/MFun/MPair/MType/MRec),
  G/N/F/T annotations, the two mcaches with MRec repair, comps +
  assign clauses with the eager-contradiction `UNSOLVABLE` path,
  `do_notin_mtype_fv` **with the Q6 fix** (A-atom Minus case emits
  `Plus` domain constraints for a ∈ {G, N}, matching Def 6.3 and the
  V-case; regression test), the 2-bits-per-var SAT encoding, `solve`
  per minor decision 1, frames (bound/connective/application incl.
  3APP/SWAP/arg-order), the full `consider_term` dispatch with the
  HOL4 constant respelling (sets are functions — the four `set`
  reroutes collapse [m4-mono §12.1]), `fin_fun_body` precision aid
  (uses the existing `refute$unknown`/`is_unknown` constants),
  formula/axiom traversal (meta/object cases collapse), harmless
  filter, `formulas_monotonic` with the Q5 wrapper.
- Driver hookup per minor decision 6; finitization per minor
  decision 7; `mf.finitize` guard deleted.

## 6. Preprocessing completion (specialize, box, binarize)

Per [m4-preproc], minor decisions 9–17, M4-D4/D5:

- **Specialization** (`specialize_consts_in_term` +
  `special_congruence_axioms`): candidate filter (equational/defined,
  not built-in/constructor/choice-spec, not already special, not the
  constant under definition), eligible-arg analysis
  (`is_special_eligible_arg` with `typical_card_of_type` products),
  static-arg analysis over the constant's equational axioms
  (identity-threaded Vars / literal ground constants, intersected
  across axioms), minting `refute$sp<j>$<name>` reserved variables
  with extra leading context args, the `special_funs` cache (triple
  aconv), `add_simps` registration so specialized equations recurse
  through axiom collection, the two-pass congruence-axiom linking
  with `is_equational_fun_surely_complete` group dropping, and the
  model-display reconstruction (`user_friendly_const` special branch
  keyed on unboxed types). Schematic vars per minor decision 9.
- **Uncurrying + boxing**: min-arity table (whole-`Const`-keyed,
  skipping built-ins/constructors/selectors), bool-prefix and
  iterator-argument exceptions, `refute$unc<k>@<j>$` naming; boxing
  policy `box_type`/`should_box_type`/`is_boxing_worth_it` with the
  seven position markers, polarity-aware term pass (quantifier
  binder boxing at Neut/positive-∃ only, `do_equals` coercion to the
  smaller/LHS type, `box_var_in_def`, call-site FunBox projection),
  `coerce_term`/`construct_value`/`constr_expand`; `funbox`/`pairbox`
  as real refuteTheory datatypes (§9), downstream generic (zero
  nut/rep/kodkod special-casing — re-verified), card-row transfer
  per minor decision 13, unboxing at reconstruction.
- **Binarize**: decision predicate per minor decision 14; the pure
  type map `num ↦ unsigned_bit bitword`, `int ↦ signed_bit bitword`
  realized as instantiation-where-legal + reserved-variable
  replacement elsewhere (M4-D4); bit typedecls + `bitword` datatype
  in refuteTheory (§9); scope rows (bit-type cards =
  `min(max_bits=31, bits)`, signed +1; word types ride the nat/int
  card rows; `bits` recovered per scope; bit types asymmetric
  non-data); the M4 `to_r` word cases un-stubbed
  (`m4_translation` sites: word Num/Suc/Add/Subtract/Multiply/
  Divide/NatToInt/IntToNat/Less) over the already-ported FORL int
  machinery (`pow_of_two_int_bounds`, `SetSum`, `Bits`, `IntReg`,
  `FormulaLet`); overflow = guarded undefinedness (empty
  comprehension under `Opt` reps), never wraparound; `check_bits`
  ported; `value_of_bits` model decoding; `bit_width = bits + 1`.
- The `binarize` flag returns from preproc (6-tuple) and threads to
  `formulas_monotonic`, `ground_types_in_terms`, datatype axioms,
  the TOO_LARGE retry record, `all_scopes`, and the
  `binarized_and_boxed_*` sel/constr wrappers (restored in the M3
  signatures that dropped pure threading).

## 7. (Co)inductive predicates

Per [m4-inductive], minor decisions 18–27, M4-D6/D7.

### 7.1 Recognition and tables

- lfp recognizer: constant ∈ `IndDefLib.rule_induction_map ()`
  (already used by the M3 refusal). gfp recognizer: constant ∈ the
  **new CoIndDefLib coinduction registry** (M4-D7: ThmSetData
  exporter at the commented hook site, mirroring
  `export_rule_induction`; registry wins if ever both). The M3
  driver refusal (Refute_ModelFinder.sml:106–119, 663–665) is
  deleted.
- `intro_table` populated from `NAME_rules` conjuncts;
  `fixpoint_kind_of_const` shaped on the two registries; fixpoint
  equation = located `NAME_cases` (minor decisions 20–21); Hol_reln
  constants join the never-inline set.
- The CoIndDefLib patch: `Hol_coreln` saves already-existing
  theorems; the patch adds the ThmSetData registry export only —
  reviewed as part of the M4 PR, benefits all tools.

### 7.2 WF strategy

Per minor decision 22: intro triples → wf goal → candidate measures →
exported-tactic prover under `tac_timeout`; proved-wf predicates are
left in place and their `NAME_cases` equation enters `def_ts`
(encoded like any recursive function — no iterator, exact). The `wf`
user override and `none_true wfs` verdict conjunct are already ported
(M3); `print_wf` added.

### 7.3 Unrolling

Skolemization gains the constant-replacement branch (preproc
609–633): for a non-wf lfp predicate, Pos ↦ `unroll$p iterzero`,
Neg ↦ `ubfp$p`, Neut ↦ conjunction; gfp flips polarity first and
uses `lbfp$p`/disjunction. Iterator types per minor decisions 18–19;
one generated equation per predicate added via `add_simps`
(`unroll$p i x̄ = casesRHS[p ↦ unroll$p (itersuc i)]`); no explicit
base equation — the partial built-in `Suc` at the last iterator atom
bottoms out to three-valued False/True exactly as upstream
[m4-inductive §3.2]. `ubfp$`/`lbfp$` constants get the substituted
fixpoint equation (`inductive_pred_axiom` path).

### 7.4 Star trick

Gate: Pos ∧ lfp ∧ `star_linear_preds` (default flips to true) ∧
linear ∧ good type; linearity/type checks port verbatim onto the
cases RHS; base/step constants (`refute$base$p`/`refute$step$p`)
with `add_simps` equations; replacement term
`RTC {(y,z). step} `` {y. base}` predicatified, unfolded via the
`RTC = RC (TC …)` refute_unfold (minor decision 15) down to
`Closure`. Exact — no iterator. Singleton groups only (M4-D6).

### 7.5 Scope, display

`iters_assigns` into `all_scopes`; fp-iterator block rows
(card = iter + 1, riding the mono block — iterator types are
fundamentally monotonic), `repair_iterator_assign` cap by the
argument-tuple card (bisim_iterator capped by Σ codata cards in the
same function); `is_asymmetric_non_data_type` covers iterator
tyvars; display per minor decision 26; the `iter` guard and default
(`[(NONE, [0,1,2,4,8,12,16,20,24,28])]`) flip.

### 7.6 Joint unrolling of mutual groups (M4-D6 — designed, not ported)

Detection: the located `_cases` theorem has n > 1 conjuncts ⇒ group
`{p_1 … p_n}` (all members key the same theorems in
`rule_induction_map`). Design:

- **Joint wf**: one relation over the sum of the members' argument
  tuples — `R : (t_1 + … + t_n) -> (t_1 + … + t_n) -> bool`
  (`sumSyntax` injections); constraints
  `∀vars. side ⟹ R (IN_j ⟨main-args⟩) (IN_i ⟨concl-args⟩)` for each
  member-i rule with a recursive premise about member j; candidates
  extend the generator with `sum_CASE`-of-size measures. Success ⇒
  every member gets its direct `_cases` equation (the joint
  functional has a unique fixpoint; sound as upstream's single-pred
  argument, lifted to the product lattice).
- **Joint unroll**: one iterator tyvar per *group*
  (`'refute$lfpit$<stem>`); equations for all members generated
  together, each substituting **every** member:
  `unroll$p_i it x̄ = casesRHS_i[p_j ↦ unroll$p_j (itersuc it), ∀j]`.
  Occurrences: Pos of any member ↦ its `unroll$p_i iterzero`; Neg ↦
  `ubfp$p_i`, where the `ubfp` equations likewise substitute
  `ubfp$p_j` for every member (the tuple of ubfp constants is
  constrained to be *some* joint fixpoint). Soundness: joint
  Knaster–Tarski on the product lattice — the unrolled tuple is the
  k-th joint approximant (below the joint lfp), any joint fixpoint is
  above it; both substitution directions strengthen as in the
  single case [m4-inductive §3.1 soundness argument, lifted].
- **Coinductive groups**: gfp duals member-wise (polarity flip,
  `lbfp$p_i`, disjunction at Neut).
- **Star trick**: never applies to groups (linearity is a
  single-predicate notion here).
- `iter` keying per minor decision 24; the group shares one iterator
  row.
- Tests: a mutual even/odd pair (the `refuteTableZoo`
  `zoo_even/zoo_odd` fixtures exist) — wf-provable variant (direct
  equations) and a non-wf variant (joint unrolling), plus a
  coinductive mutual pair; soundness corpus entries (true mutual
  theorems must yield `ExpectNone` in scope).

## 8. Codatatypes, quotients, typedefs

Per [m4-codata], minor decisions 28–36, M4-D8/D9.

- **Registration**: `register_codatatype {tyop, case_const,
  constructors}` with Isabelle's validation (distinct tyvar args,
  not `fun`/interpreted); lazy built-in table (M4-D8); public
  facade in `Refute.sig` (`register_codatatype`,
  `register_quotient`, `register_typedef`, plus the existing
  `register_ersatz`).
- **SUB axioms**: acyclicity NFA / datatype sym-break / lone-base
  optimization already skip `co = true` (dead M3 branches go live);
  the two HOL-level bisim axioms are generated by a
  `codatatype_bisim_axioms` port (predecessor via
  `safe_The (λm. bisim_suc m = n)`, per-constructor case function
  comparing selector values by `bisim (n−1)` for codatatype
  arguments and `=` otherwise, axiom 2 over `bisim_iterator_max`)
  and injected by `add_axioms_for_type` (the dead Preproc:1217 hook)
  when `max_bisim_depth ≥ 0`; `bisim`/`bisim_iterator_max` forced
  non-Opt in `choose_rep_for_const`; the `bisim_iterator_max`
  singleton bound added to `bound_for_plain_rel`.
- **Scope**: `bisim_depths` row for `bisim_iterator`
  (card = depth + 1, capped at Σ codata cards); scope printing.
- **Model**: cycle-cutting reconstruction + `safe_The (λω. …)`
  display (minor decision 36); `bisimilar_values` +
  `is_codatatype_wellformed` recheck when `bisim_depth = −1`;
  `codatatypes_ok` into the verdict per minor decision 35;
  `bisim`/`bisim_iterator_max` filtered from displayed constants;
  the `bisim_depth` hint.
- **Quotients**: `is_quot_type` via the registry;
  `Quot` as the nonfree constructor; unfold rewrites (abs fun ↦
  `λr. Quot (qn r)`, rep fun ↦ `sel0$Quot`, typedef-Abs/Rep into
  quot types per the table [m4-codata §2.2]);
  `optimized_quot_type_axioms` (4 axioms, `is_unknown`-guarded,
  partial ⇒ + `R sel_a sel_a`); guillemet-style display of abs
  values (ASCII fallback), `refute$qn` display name.
- **Typedefs**: `register_typedef` + guard per minor decision 33;
  Abs as the nonfree single constructor, `Rep t ↦ sel0$Abs t`
  destruction, membership + inverse axioms; univ-typedef
  recognition from the registered `absrep_thm`'s predicate.

## 9. refuteScript.sml part 4

Static additions (all user-invisible; TypeBase entries
export-visible for `data_type_constrs` parity):

- `Datatype` `funbox = FunBox ('a -> 'b)`;
  `pairbox = PairBox 'a 'b`.
- `new_type` 0-ary `unsigned_bit`, `signed_bit`; `Datatype`
  `bitword = Bitword (α -> bool)` (name per minor decision 10; the
  constructor argument is the bit *set* as a HOL4 function-set,
  matching the `Func (Atom, Formula)` sel rep).
- bisim scaffolding per minor decision 29 (`bisim_iterator`,
  `bisim`, `bisim_iterator_max`, `bisim_suc`, `bisim_zero`, `Quot`).
- Suc-free restatement lemmas (M4-D5) into
  `refute_simp`/`refute_unfold`: at minimum the `num`-case unfold
  (exists), a Suc-free `list_size` restatement (exists as
  `list_size_simp` — audit), plus Suc-free forms for the common
  arithmetic/list equations the Integer_Nits corpus needs
  (determined empirically against `should_use_binary_ints` /
  `may_use_binary_ints` during implementation; each addition extends
  the pinned theorem-set lists in the selftest).
- The `RTC = RC (TC r)` unfold entry (minor decision 15).
- Ancestry: `refute` already parents `words`; **no new ancestors**
  are expected (sum types for M4-D6 live in `sumTheory`, an existing
  ancestor of bossLib contexts — the wf goals are built at runtime,
  not in the theory). The pinned-ancestry selftest extends only if
  an addition proves otherwise; the cv-free constraint still binds.

## 10. Driver and bridge completion

Per [m4-driver], minor decisions 37–43, M4-D10:

- **Multi-model**: delete the `max_potential`/`max_genuine` guards;
  drop the two driver clamps; `max_solutions = maxP + maxG`
  clamped to 1 only when not `incremental`
  (`incremental = max(maxP, maxG) ≥ 2`); solver forcing + warning +
  verbose print; `smart_sat_solver_name` per minor decision 37;
  budgets thread through the instance fold (M4-D10; trivial for MF
  under D1); certified-Genuine zeroes `max_potential` and drops
  unsound problems; `update_checked` hoisted; the liberal-branch
  certification accounting re-derived in tests (a certified unsound
  model consumes genuine budget). The bridge (`-solve-all`,
  multi-instance parsing, reindex, cache keyed on `max_solutions`)
  is verified complete — no Forl changes.
- **need**: preproc returns `need_ts` (unfold + do_middle); driver
  converts (`Eq`), adds to name extraction, choose_reps + renames
  per scope; `need_us`/`need_vals` into `assembly_params`,
  `bound_for_sel_rel` (replacing `empty_need_values`), and
  `declarative_axioms_for_data_types`; port
  `needed_values_for_data_type`, `atom_equation_for_nut`,
  `needed_value_axioms_for_data_type`, and the sym-break need
  filter; guard deleted.
- **whack**: guard deleted; matching per minor decision 38; tests
  (unknown in model, verdict unaffected, free-var case).
- **Verdict completion**: `sound_finitizes` and `codatatypes_ok`
  conjuncts live; the two new hints; the polymorphic-axioms message
  unchanged.
- `tac_timeout` gains its consumers (mono, wf); `format`
  implemented (minor decision 43).

## 11. Config surface changes

Unlocks (delete from `validate_mf_config`; update the pinned guard
list in the selftest) and default flips to Isabelle's values:

| field | M3 | M4 |
|---|---|---|
| `specialize` | false (guarded) | **true** |
| `box` | `[(NONE, SOME false)]` (guarded) | `[(NONE, NONE)]` (smart) |
| `binary_ints` | `SOME false` (guarded) | `NONE` (smart) |
| `bits` | `[0]` (guarded) | `[1..10]` (`max_bits` 31) |
| `star_linear_preds` | false (guarded) | **true** |
| `iter` | `[(NONE,[0])]` (guarded) | `[(NONE,[0,1,2,4,8,12,16,20,24,28])]` |
| `bisim_depth` | `[~1]` (guarded) | `[9]` |
| `finitize` | `[]` (guarded) | `[(NONE, NONE)]` (smart) |
| `whack` | `[]` (guarded) | `[]` (live) |
| `need` | `NONE` (guarded) | `NONE` (live) |
| `max_potential`/`max_genuine` | clamped ≤ 1 | full range |

No new mf fields are needed (the M3 record is complete — verified
against the whole examples corpus [m4-examples §4]). Adding the
backend `input` field (§4.1) touches the backend registry and the
two registration sites only.

## 12. Deliverable file map

```
src/HolRefute/
  Refute_PropSat.sml               -- NEW: Prop_Logic subset + cdclite
  Refute_ModelFinder_Mono.sml      -- NEW: port of nitpick_mono.ML
  Refute_ModelFinder_HOL.sml       -- registration APIs + lazy codata
                                      table; typedef/quotient/frac
                                      recognizers, axioms, unfold
                                      rewrites; add_simps; intro
                                      table; iterator side table;
                                      new reserved-name families
  Refute_ModelFinder_Preproc.sml   -- specialize/uncurry/box/binarize
                                      passes; skolemize constant
                                      branch; add_axioms_for_type;
                                      abs/rep arms; need_ts; 6-tuple
  Refute_ModelFinder_Scope.sml     -- finitizable/iters/bitss/
                                      bisim_depths args; iterator +
                                      bit rows; repair_iterator;
                                      facto sensitivity
  Refute_ModelFinder_Nut.sml       -- TC/Closure + inv/O producers;
                                      iterator zero/suc; bisim
                                      non-Opt forcing; abs/rep reps;
                                      word cases live
  Refute_ModelFinder_Kodkod.sml    -- word to_r cases; check_bits;
                                      need pinning + axioms +
                                      sym-break filter;
                                      bisim_iterator_max bound;
                                      binarize/bits threading
  Refute_ModelFinder_Model.sml     -- cycle handling + ω display;
                                      bisimilar_values recheck;
                                      quot/typedef/special/uncurry/
                                      unroll display; format;
                                      cert-side rf instantiation;
                                      binary decoding
  Refute_ModelFinder.sml           -- refusal removal; wf/unroll
                                      orchestration; mono/finitize
                                      hookup; multi-model counters;
                                      typedef guard; renaming pass
                                      wiring; print_wf
  Refute_Core.sml                  -- backend `input` field; guard
                                      deletions; default flips
  Refute.sig / Refute.sml          -- registration API re-exports
  refuteScript.sml                 -- part 4 (§9)
  selftest.sml / tests/            -- §13
  theory_tests/                    -- registration-hygiene pair
src/IndDef/CoIndDefLib.{sml,sig}   -- coinduction registry (M4-D7)
```

Holmakefile: the new `.uo` modules join the explicit dependency
stanzas (M3 deviation 6 [m4-impl §3]); load order Util → PropSat →
Forl → ForlSat → HOL → Mono → Preproc → Scope → … (Mono between HOL
and Scope, Isabelle's dependency order).

## 13. Testing

### 13.1 JVM-free unit suites (always run)

- `Refute_PropSat`: cdclite on fixed CNF sets (SAT/UNSAT/units).
- Mono: the ported Mono_Nits 69 checks (minor decision 47); the
  Q6-fix regression; SAT-reduction goldens on fixed constraint sets;
  timeout degradation; a pin that M3 corpus verdicts are unchanged.
- Preproc goldens: specialization (fixed-arg detection, congruence
  axioms, cache sharing), uncurry/box (policy table cases, coercion
  round-trips, card transfer per minor decision 13), binarize
  (trigger/blocker cases incl. Suc-free restatement coverage,
  type-map/reserved-var output).
- Inductive: recognition (lfp/gfp/mutual), wf-prover unit cases
  (provable/unprovable under timeout; zero theory footprint asserted
  around the call), unroll equation goldens, star
  linearity/type-gate cases, joint-group equation goldens.
- Codata/quot/typedef: registration validation, classification
  override (llist `co = true`), bisim-axiom term goldens,
  quotient/typedef axiom goldens, `bisimilar_values` unit cases.
- Scope: iterator/bit/bisim rows, `repair_iterator_assign`,
  finitized facto pairs.
- Serializer goldens extend to binary-int problems (`int_bounds`,
  `IntReg`/`Bits`) and a bisim problem.
- Naming: new reserved families round-trip; production wiring pin
  (a goal with a `refute$`-prefixed free is renamed, not mangled).

### 13.2 Kodkodi-gated corpus (level 2, M4-D11)

The ported `Nitpick_Examples` subset per [m4-examples §3.3]
(~205 lemmas / ~320 invocations), structured as per-source-file
`mf_acceptance_case` groups under the M3 config pattern
(MiniSat_JNI primary, `sat4j_smoke` flags, 30 s/case, level 2):
Induct 21, Special 21, Integer 40, Datatype 14, Record 15 (flat),
Pattern 21, Typedef 14, Manual 31 (incl. llist bisim triple,
quotient, eval, mono-option), Core 35, Refute 40, Hotel 1
(pinned cards). Expect verdicts per the re-baseline policy
(M4-D11); every `ExpectGenuine` on an executable goal must carry
`cert = SOME` (including polymorphic goals ≤ card 6 via §4.3).

Supplements (HOL4-authored): multi-model cases (minor decision 49),
`iter` pins, `whack`/`need`/`atoms`/`finitize` smokes, the two M3
refusal flips, mutual-group cases (§7.6), a `bisim_depth = [~1]`
quasi-genuine + recheck case, a binary-ints `bits = 9` overflow pin.

### 13.3 Differential and soundness

The QC-vs-MF differential corpus extends with executable inductive
predicate goals and specialization/box on-off pairs (same verdict
under both configurations — Special_Nits' own discipline); the
soundness corpus (`ExpectNone` true theorems) extends per feature
(mutual predicates, codata equalities, quotient/typedef laws,
binary arithmetic identities). Any MF counterexample there fails
the build.

### 13.4 Theory hygiene

`theory_tests` gains a pair running a `register_codatatype` +
`register_typedef` + full MF invocation (wf check included) and
asserting a zero-delta export; the CoIndDefLib registry writes
theory data at *definition* time (like IndDefLib's — user-initiated,
not Refute-originated), which the hygiene contract permits; a case
pins that Refute itself still writes nothing.

## 14. Implementation order (bisectable, single PR)

1. **Front-end `input` field** (§4.1) with MF switched to
   `PolyOriginal` + naming-pass wiring + cert-side rf instantiation
   (§4.3); full M3 selftest green (monomorphic goals unaffected;
   polymorphic MF cases re-pinned).
2. **Refute_PropSat + Refute_ModelFinder_Mono** + driver hookup +
   Mono_Nits suite; `mono` live, `finitize` still guarded.
3. **Finitization plumbing** (+ `sound_finitizes` verdict + hints);
   `finitize` unlocked.
4. **Specialization** (+ congruence, display, tests); `specialize`
   unlocked.
5. **Uncurry + boxing** (+ refuteScript funbox/pairbox, card
   transfer); `box` unlocked.
6. **Binarize + binary ints end-to-end** (+ bitword/bit types,
   Suc-free restatements, check_bits, model decoding, serializer
   goldens); `binary_ints`/`bits` unlocked.
7. **Inductive predicates**: recognition + wf + direct equations;
   then unrolling + iterator machinery; then star trick; then
   joint mutual groups; then the CoIndDefLib patch + coinductive
   duals; `wf`/`iter`/`star_linear_preds` fully live; refusal
   removed.
8. **Codatatypes**: registration + SUB + scope row + model cycle
   handling + recheck + verdict; `bisim_depth` unlocked, default 9.
9. **Quotients + typedefs**: registration APIs + axioms + guard +
   display.
10. **need + whack + format** unlocks with tests.
11. **Multi-model** (M4-D10) + solver forcing + update_checked.
12. **Acceptance corpus** (§13.2–13.4), README, PLAN.md bookkeeping,
    `bin/build -t --seq=tools/sequences/upto-parallel`, h4pedant.

Steps 2–11 each end selftest-green; unlock commits pair the guard
deletion with the feature's tests.

## 15. Acceptance criteria (M4 exit)

- The ported corpus (§13.2) green at `HOLSELFTESTLEVEL = 2` with
  Kodkodi + MiniSat_JNI on the prepared host; expect verdicts match
  the re-baselined table; every executable `ExpectGenuine` carries
  `cert`.
- Mono: Mono_Nits suite green JVM-free; a multi-tyvar goal shows
  block fusion (scope count pinned); a shallow-datatype goal shows
  smart finitization (exact quantifiers, Genuine verdict).
- Inductive: wf/unroll/star each demonstrated (Induct_Nits
  verdicts); mutual even/odd refuted; coinductive predicate refuted
  via the CoIndDefLib registry.
- Codata: `xs ≠ LCONS a xs` refuted Genuine (cyclic value displayed
  with ω); the Manual_Nits bisim triple (genuine /
  quasi-genuine-at-depth-−1 / none) pinned.
- Binary ints: Integer_Nits unary/binary pairs agree; `bits = 9`
  overflow pins; smart trigger fires on the restatement set.
- Multi-model: `max_genuine = 3` returns ≥ 2 distinct models;
  potential budget zeroed after a Genuine.
- All M3 behavior preserved: full existing selftest green; QC
  byte-identical; JVM-free suites green without Kodkodi;
  `theory_tests` zero-delta; no oracle tags.
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  `tools/h4pedant` clean; non-Poly builds unaffected.

## 16. Risks and mitigations

- **Port + novel-code volume** (~4.5 kLOC Isabelle ML across
  mono/preproc/inductive/codata + the designed mutual-group and
  native-tyvar code): mitigated by the per-step unlock discipline
  (§14), per-feature unit suites landing with each step, the
  research reports' closure inventories as porting contracts, and
  Isabelle's corpus as executable spec. The two designed components
  (joint unrolling, cert-side rf instantiation) carry explicit
  soundness arguments in this plan and dedicated soundness-corpus
  entries.
- **Verdict soundness with new Genuine paths** (finitization trust,
  polymorphic Genuine-without-cert beyond card 6, codata recheck):
  guarded by the Q6 calculus fix + regression, the recheck
  algorithm, `sound_finitizes`/`codatatypes_ok` conjuncts ported
  exactly, the soundness corpus, and certification wherever
  executable.
- **Retyped-constant encoding drift** (M4-D4): every
  recognition site must go through `original_name`; mitigated by
  routing all fabricated elements through the Names module (single
  choke point) and the §13.1 preproc goldens.
- **Suc-free restatement coverage** (M4-D5): under-coverage only
  disables smart binarization on affected goals (opt-in still
  works); the Integer_Nits corpus measures it.
- **CoIndDefLib patch review surface**: ~20 lines mirroring an
  existing IndDefLib mechanism; lands as a separate commit with its
  own regression (a Hol_coreln in the table-zoo theory).
- **Mutual-group novelty** (M4-D6): no upstream executable spec;
  mitigated by the product-lattice soundness argument, wf-provable
  and unroll variants both tested, and soundness-corpus entries;
  the star trick is conservatively disabled for groups.
- **Corpus wall time**: 30 s cap × ~320 invocations is minutes in
  expectation; re-tiering is pre-authorized if level-2 time exceeds
  ~10 min (M4-D11).
- **Scope blowup with native tyvars**: mono fusion is the fix this
  time (that is the point of M4-D1); the `skipped` warning and
  cost-ordered truncation remain the honesty backstop.
