# TASK_02 — Refute_PropSat: propositional layer + cdclite (M4-D2)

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

TASK_01 (sequencing only — no code dependency; avoids concurrent
`selftest.sml`/Holmakefile edits).

## Objective

Create `src/HolRefute/Refute_PropSat.sml`: the Prop_Logic subset +
the cdclite CDCL SAT solver, in-process, JVM-free, dependency-free
(PLAN_M4 §5 first bullet, M4-D2), with unit tests.

## Steps

1. Read PLAN_M4 §2 (M4-D2), §5, minor decision 5;
   `research/m4-mono.md` §5, §12.4, §13 (module layout);
   `.agent-files/source/prop_logic.ML` and
   `.agent-files/source/sat_solver.ML` lines 387–578 (cdclite).
2. Port `prop_formula` (True/False/BoolVar/Not/Or/And), the smart
   constructors (`SNot`/`SOr`/`SAnd`), `exists`/`all`, `eval`, and
   `defcnf` (definitional CNF).
3. Port cdclite (sat_solver.ML:387–578) faithfully; models as
   `int -> bool option`. Add the BSD-license provenance comment
   (the source file's license), plus HOL4-side attribution.
4. Keep the module free of HOL/Kodkodi dependencies (loads before
   the Forl/HOL modules; Holmakefile load order per PLAN_M4 §12:
   Util → PropSat → Forl → …). Add the explicit dependency stanza.
5. Unit tests in `selftest.sml` (JVM-free, always run, §13.1):
   cdclite on fixed CNF sets — SAT instances with model check via
   `eval`, UNSAT instances, unit-propagation cases; `defcnf`
   equisatisfiability spot checks.

## Out of scope

The monotonicity calculus (TASK_03/04) — this task delivers the SAT
substrate only. No config changes.

## Acceptance criteria

- `Refute_PropSat` compiles standalone (no JVM, no Kodkodi, no MF
  module dependencies); signature file present.
- Unit tests pass JVM-free; SAT models verified by `eval`; UNSAT
  cases confirmed.
- `Holmake` in `src/HolRefute` green; full selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §2 (M4-D2), §5, §12, minor decisions
  1, 5.
- `.agent-files/source/prop_logic.ML` (whole),
  `.agent-files/source/sat_solver.ML` (387–578 only).
- `.agent-files/research/m4-mono.md` §5, §12.4, §13.
- `src/HolRefute/Holmakefile`, an existing small module for style
  (e.g. `Refute_ModelFinder_Util.sml`).
