# TASK_20 — Incremental multi-model (M4-D10)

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

TASK_19.

## Objective

Multi-model search (PLAN_M4 §10 first bullet, §14 step 11, M4-D10,
minor decisions 37, 39, 41, 42): global `max_potential`/
`max_genuine` budgets through the instance fold,
genuine-stops-potential extended to the certification path, smart
solver selection, and the `update_checked` fix.

## Steps

1. Read PLAN_M4 §2 (M4-D10), §10 (multi-model bullet), minor
   decisions 37, 39, 41, 42, 49; `research/m4-driver.md` §1.9,
   §5.1, §7 Q1/Q2/Q5/Q6/Q8; `.agent-files/source/nitpick.ML`
   427–447, 714, 766–775.
2. Delete the `max_potential`/`max_genuine` guards and the two
   driver clamps; `max_solutions = maxP + maxG`, clamped to 1 only
   when not `incremental` (`incremental = max(maxP, maxG) ≥ 2`).
3. Budgets thread through the instance fold as one remaining global
   budget (degenerate at maxes = 1; trivially so for MF under
   M4-D1's singleton instance — keep the fold structure). Once any
   Genuine model exists — including certification-promoted unsound
   models — the potential budget is zeroed and unsound problems
   dropped (extends nitpick.ML:766–775 to the certification path).
   Re-derive the liberal-branch certification accounting in tests
   (a certified unsound model consumes genuine budget).
4. `smart_sat_solver_name incremental` = first configured entry of
   the static list (non-incremental smart → MiniSat_JNI on the
   prepared host, incremental smart → SAT4J); solver-forcing
   warning + verbose configured-solvers print (nitpick.ML:427–447).
5. `update_checked` hoisted to cover the sound-SAT branch (minor
   decision 41 — M3 under-counts `scopes_checked`). Over-delivery
   accounting ports bug-for-bug (decrement by full `lib_ps`
   length, clamp on re-entry) with a comment citing
   [m4-driver §7 Q5].
6. Verify (read-only) the bridge is complete: `-solve-all`,
   multi-instance parsing, reindex, cache keyed on
   `max_solutions` — no Forl changes expected.
7. Tests (minor decisions 42, 49; gated): `max_genuine = 3` on a
   3-element-enum equality goal asserts ≥ 2 distinct models (must
   NOT assume model diversity across scopes within one batch —
   batch-global `-max-solutions` fairness); `max_potential = 2` on
   an essentially-existential goal; potential budget zeroed after
   a Genuine; incremental forcing lands on SAT4J with the warning
   pinned.

## Out of scope

The acceptance corpus (TASK_21–23); supplements beyond the
multi-model cases above (TASK_24).

## Acceptance criteria

- Full `max_potential`/`max_genuine` ranges live; budget semantics
  per M4-D10 pinned by the tests; degenerate 1/1 behavior
  byte-identical to M3.
- Solver selection/warning/verbose print ported;
  `scopes_checked` counts sound-SAT scopes.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D10, §10, minor decisions 37, 39,
  41, 42, 49.
- `.agent-files/source/nitpick.ML` (427–447, 700–790).
- `.agent-files/research/m4-driver.md` §1.9, §7.
- `src/HolRefute/Refute_ModelFinder.sml` (instance fold, budgets),
  `Refute_ForlSat.sml` (solver list), `Refute_Forl.sml` (bridge —
  read-only verification).
