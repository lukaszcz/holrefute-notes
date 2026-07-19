# TASK_05 — Finitization plumbing + `finitize` unlock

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

TASK_04 (calculus live in the driver).

## Objective

Datatype finitization end-to-end (PLAN_M4 §14 step 3): thread
`finitizable_dataTs` through the scope layer, make the facto pairs
genuinely facto-sensitive, add the `sound_finitizes` verdict
conjunct and hints, and unlock `finitize` with default
`[(NONE, NONE)]` (global smart row).

## Steps

1. Read PLAN_M4 minor decision 7, §2 (M4-D3 verdict half), §11;
   `research/m4-mono.md` §10.2; `research/m4-driver.md` §5.3, §5.7;
   `.agent-files/source/nitpick_scope.ML` (finitizable regions) and
   `nitpick.ML` (sound_finitizes, hints).
2. Add the `finitizable_dataTs` parameter through `all_scopes →
   scope_from_descriptor → data_type_spec_from_scope_descriptor →
   has_exact_card`; compute it in the driver from
   `is_type_kind_of_monotonic` + user `finitize` rows (deep types
   per minor decision 4 never finitize).
3. Make the `complete`/`concrete` facto pairs genuinely
   facto-sensitive (M3 minor decision 27 prepared the shapes).
4. Verdict: `sound_finitizes = none_true finitizes` (user-forced
   entries only, Isabelle-parity per M4-D3) joins
   `genuine_means_genuine`; the `finitize` hint joins
   `authenticity_reasons` (the `bisim_depth` hint text can land now
   or with codata — leave a marked stub if the data isn't flowing
   yet).
5. Config: `finitize` default `[] → [(NONE, NONE)]`; delete the
   `mf.finitize` guard from `validate_mf_config`; update the pinned
   guard list in the selftest.
6. Tests (§13.1): finitized facto pairs in the scope suite; a
   shallow-datatype goal shows smart finitization (exact
   quantifiers in the problem, Genuine verdict — §15's demo, as the
   feature's own test); a user-forced `finitize` row flips the
   verdict path through `sound_finitizes` (Quasi-genuine wording
   pinned); user `SOME false` blocks finitization.

## Out of scope

Specialization/box/binarize (TASK_06–09); codata (`bisim_depth`
stays guarded).

## Acceptance criteria

- Smart finitization demonstrably fires on a shallow datatype goal
  (pinned) and never on `num`/word types.
- `sound_finitizes` conjunct and hint live; unlock paired with its
  tests; guard-list pin updated.
- `Holmake` green; full selftest green (JVM-free suites without
  Kodkodi); h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` minor decisions 4, 7, §11.
- `.agent-files/research/m4-mono.md` §10.2,
  `.agent-files/research/m4-driver.md` §5.3, §5.7.
- `.agent-files/source/nitpick_scope.ML` (scope descriptor paths),
  `nitpick.ML` (382–384, sound_finitizes/hint sites).
- `src/HolRefute/Refute_ModelFinder_Scope.sml`,
  `Refute_ModelFinder.sml` (verdict assembly),
  `Refute_Core.sml` (validate_mf_config).
