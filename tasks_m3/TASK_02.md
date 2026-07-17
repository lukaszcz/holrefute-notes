# TASK_02 — Race semantics (M3-D2) + expectation refinement (M3-D6)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick, plus a
front-end restructure so a non-executable-goal backend can
participate. M3 exit criteria (PLAN_M3 §16): MF refutes the classic
Nitpick demo corpus (certified Genuine where executable); JVM-free
suites green without Kodkodi; QC behavior byte-identical to M2 when
Kodkodi is absent; zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_01 (preprocess split landed; instance/backend records final).

## Objective

Make the backend race genuine-decisive (M3-D2, PLAN_M3 §5.2) and
refine the `expectation` type (M3-D6, §5.3), with selftest pins.

## Steps

1. Read PLAN_M3 §2 (rows M3-D2, M3-D6), §5.2, §5.3, §13.4.
2. In `Refute_Core.sml`, make `decisive` certainty-aware: a result
   wins iff it holds a counterexample with certainty `Genuine` or
   `QuasiGenuine`, or `abort_potential` is set (then any cex is
   decisive). Potential-only results are stored in the job ref as
   today and the race continues.
3. Outcome merging with no decisive result: if any job holds a
   counterexample, report the best list (certainty rank Genuine >
   QuasiGenuine > Potential, ties by backend weight); else the
   existing NoCounterexample/Unknown rules.
4. Extend `expectation`:
   `NoExpectation | ExpectNone | ExpectUnknown | ExpectCex |
    ExpectGenuine | ExpectQuasiGenuine | ExpectPotential`.
   `check_expect` compares against the best reported certainty.
5. Migrate the QC selftest corpus's
   `ExpectCex` + `cex_is_genuine_certified` cases to `ExpectGenuine`
   (behavior identical, declarative). Remove the ad-hoc predicate if
   now unused.
6. Add selftest pins (§13.4): genuine-decisive racing via stub
   backends (an "MF-like" stub returning Potential must not
   interrupt a QC genuine), refined-expectation checks.
7. Update `Refute.sig`/`Refute.sml` re-exports as needed.

## Out of scope

The `mf` config sub-record (TASK_03). Any MF backend code.
`Refute.nitpick` preset (TASK_18).

## Acceptance criteria

- Full QC selftest corpus passes (after the mechanical
  `ExpectGenuine` migration, with identical observable behavior).
- New racing/expectation pins pass.
- `Holmake` in `src/HolRefute` succeeds; selftest runs clean.
- h4pedant-clean (no TABs / trailing whitespace, < 80 cols).

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §§2, 5.2, 5.3, 13.4.
- `.agent-files/research/m3-integration-state.md` (merge/race
  sections).
- `src/HolRefute/Refute_Core.sml` (race/merge/expect code),
  `Refute.sig`/`Refute.sml`, the expect-related parts of
  `selftest.sml`.
