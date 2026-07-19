# TASK_15 — Codatatypes 1: registration, bisim axioms, scope (M4-D8)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends; M3 the model-finder (MF) Kodkod core. M4 — specified in
`.agent-files/PLAN_M4.md` — delivers full Nitpick depth: the
monotonicity calculus with datatype finitization, native type
variables in the MF backend, the specialize/box/binarize
preprocessing passes, (co)inductive predicates (wf check, unrolling,
star trick, mutual groups), codatatypes with bisimulation, quotients
and typedefs, `need`/`whack`, incremental multi-model, `format`, and
the ported `Nitpick_Examples` acceptance corpus. Hard invariant
(PLAN §0.1): Refute defines nothing at runtime — fabricated
constants/types use the reserved-name discipline, registrations are
session-level ML state, theory content is static in `refuteTheory`
only. M4 exit criteria are PLAN_M4 §15.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_14.

## Objective

The registration/axiom/scope half of codatatypes (PLAN_M4 §8, §14
step 8 first half): `register_codatatype` + the lazy built-in
table, the refuteTheory bisim scaffolding, the classification-
override audit, the SUB/bisim axioms, and the `bisim_iterator`
scope row. **`bisim_depth` stays guarded** — without TASK_16's
cycle handling, activating `co` loops in reconstruction (minor
decision 36's ordering constraint). Tests here are term-golden and
scope-level only, no end-to-end codata refutation.

## Steps

1. Read PLAN_M4 §2 (M4-D8), §8, §9 (bisim scaffolding), minor
   decisions 28, 29; `research/m4-codata-quot-typedef.md` §4, §5.8,
   §7 Q1/Q2/Q3/Q6; `.agent-files/source/nitpick_hol.ML`
   (codatatype_bisim_axioms) and `Nitpick.thy` (bisim declarations).
2. refuteScript part-4 slice (minor decision 29):
   `new_type ("bisim_iterator", 0)`; bare `new_constant`s `bisim`,
   `bisim_iterator_max`, `bisim_suc`, `bisim_zero`, `Quot` — no
   defining equations; theory pins extended; no new ancestors.
3. Registration: `register_codatatype {tyop, case_const,
   constructors}` with Isabelle's validation (distinct tyvar args,
   not `fun`/interpreted); the lazy load-time table keyed by
   `{Thy,Tyop}`, entries built on demand guarded by theory
   ancestry; built-ins `llist$llist`, `ltree$ltree`, `itree$itree`,
   `itreeTau$itree` (`stream` is unregistrable — PLAN amended).
   Public facade in `Refute.sig` (`register_codatatype`; the other
   registration APIs come with TASK_17).
4. Classification audit (minor decision 28): after registration
   both `is_codatatype` and `is_raw_free_datatype` hold — audit
   every consumer branching on "free datatype" to check
   `is_codatatype` first; unit test pins llist's `co = true` spec
   (also fixes the latent M3 completeness bug).
5. Axioms: `codatatype_bisim_axioms` port (predecessor via
   `safe_The (λm. bisim_suc m = n)`, per-constructor case function
   comparing selectors by `bisim (n−1)` for codatatype arguments,
   `=` otherwise; axiom 2 over `bisim_iterator_max`), injected by
   `add_axioms_for_type` (the dead Preproc:1217 hook) when
   `max_bisim_depth ≥ 0`; acyclicity NFA / datatype sym-break /
   lone-base already skip `co = true` (dead branches go live —
   verify); `bisim`/`bisim_iterator_max` forced non-Opt in
   `choose_rep_for_const`; `bisim_iterator_max` singleton bound in
   `bound_for_plain_rel`; `bisim_suc`/`bisim_zero` translated like
   built-in `Suc`/`0` over the iterator atom range;
   `bounteous_consts = [bisim]` goes live in the mono filter.
6. Scope: `bisim_depths` row for `bisim_iterator` (card =
   depth + 1, capped at Σ codata cards in
   `repair_iterator_assign`); scope printing.
7. Tests (§13.1): registration validation cases; llist `co = true`
   classification pin; bisim-axiom term goldens; the serializer
   golden for a bisim problem; scope-row + cap tests. `bisim_depth`
   remains in the guard-list pin.

## Out of scope

Model-side cycle handling, recheck, verdict conjunct, display, the
`bisim_depth` unlock and all end-to-end codata refutations
(TASK_16); quotients/typedefs (TASK_17).

## Acceptance criteria

- refuteTheory scaffolding + registration API + lazy table + audit
  landed; axiom/serializer/scope goldens pass.
- `bisim_depth` still guarded; no reconstruction path can reach a
  cyclic value yet.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D8, §8, §9, minor decisions 28, 29.
- `.agent-files/source/nitpick_hol.ML` (bisim axioms),
  `Nitpick.thy` (bisim decls), `nitpick_preproc.ML` (1217 hook).
- `.agent-files/research/m4-codata-quot-typedef.md` §4, §5.8, §7.
- `src/HolRefute/refuteScript.sml`, `Refute_ModelFinder_HOL.sml`,
  `Refute_ModelFinder_Preproc.sml`, `Refute_ModelFinder_Scope.sml`,
  `Refute_ModelFinder_Kodkod.sml` (bounds, sym-break skips).
