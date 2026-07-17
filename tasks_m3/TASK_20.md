# TASK_20 — Differential, soundness, theory hygiene, interrupt smoke

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. A hard
invariant: the MF backend performs no runtime theory mutation.
M3 exit criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo
corpus (certified Genuine where executable); JVM-free suites green
without Kodkodi; QC behavior byte-identical to M2 when Kodkodi is
absent; zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_19 (acceptance corpus in; selftest structure settled).

## Environment

Prepared offline Kodkodi host per PLAN_M3 §0 — no network, install
nothing; run the §0 preflight first.

## Objective

Land the remaining M3 test suites: QC-vs-MF differential testing,
the MF soundness corpus, the theory-hygiene pair, and the
no-orphaned-JVM interrupt smoke test (PLAN_M3 §13.3, §13.5, §16).

## Steps

1. Read PLAN_M3 §13.3, §13.5, §16; the M2 conformance driver in
   `selftest.sml` (the stated template) and the existing
   `theory_tests/` pair pattern.
2. Differential (§13.3): QC and MF run sequentially on a shared
   corpus of executable finite-scope goals; assert agreement on
   counterexample *existence* (bindings may differ). Gated on
   `is_configured`.
3. Soundness corpus on MF: run the existing soundness corpus (true
   theorems) through the MF backend; any MF counterexample fails
   the build. (The §3.8 sound-`Discarded` telemetry backs this at
   runtime — verify the warning path is exercised by at least one
   artificial case if practical, else note why not.)
4. Theory hygiene (§13.5): add the MF pair to `theory_tests/` — a
   script calling `Refute.refute` with `backends := SOME ["kodkod"]`
   on a small goal, gated on `is_configured`; checker asserts zero
   new constants/bindings in the export.
5. Interrupt smoke (§16): start an MF solve sized to run for a few
   seconds, interrupt/timeout it, assert no `java`/Kodkodi child
   survives (e.g. poll the process table for the launcher's argv
   marker). Keep it robust and skippable when not configured.
6. Fix any pipeline bugs these suites expose (minimal, cited).

## Out of scope

README, full-tree build, h4pedant sweep (TASK_21).

## Acceptance criteria

- Differential agreement holds on the shared corpus; MF soundness
  corpus clean; theory-hygiene pair green; interrupt smoke shows no
  orphaned JVM.
- All new suites skip cleanly without Kodkodi; full selftest green.
- `Holmake` succeeds (including `theory_tests/`); h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §0, §13.3, §13.5, §16, decision 8.
- M2 conformance driver + soundness corpus in `selftest.sml`.
- `src/HolRefute/theory_tests/` (existing pair pattern).
