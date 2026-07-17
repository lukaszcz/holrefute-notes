# TASK_04 — Refute_ModelFinder_Util (nitpick_util.ML port)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. M3 exit
criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo corpus
(certified Genuine where executable); JVM-free suites green without
Kodkodi; QC behavior byte-identical to M2 when Kodkodi is absent;
zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

Nothing hard (new file). Run after TASK_03 to avoid selftest churn.

## Objective

Create `src/HolRefute/Refute_ModelFinder_Util.sml`: a port of Isabelle's
`nitpick_util.ML` (308 lines) — the shared utility layer every MF
module depends on (PLAN_M3 §4).

## Steps

1. Read `.agent-files/source/nitpick_util.ML` in full and PLAN_M3
   §4 (file map row for Refute_ModelFinder_Util).
2. Port: exceptions (`ARG`/`BAD`/`TOO_SMALL`/`TOO_LARGE`/
   `NOT_SUPPORTED`/`SAME`), the `polarity` datatype, combinatorics
   (`nat_falling_product` etc.), `reasonable_power`,
   `double_lookup`/`triple_lookup`, list/string helpers actually
   used downstream. Map Isabelle library facilities to HOL4
   (`Portable`, `Lib`, `AList`-style helpers) — see the facility
   table in `.agent-files/research/m3-forl-kodkod.md` §7.
3. Drop Isabelle-only pieces (Pretty/PIDE/serial/spying); note each
   drop with a one-line comment only where an omission would puzzle
   a reader comparing against upstream.
4. Add a small JVM-free selftest section exercising the arithmetic
   helpers (`reasonable_power` edge cases, combinatorics on fixed
   inputs, `double_lookup`/`triple_lookup` precedence).
5. Confirm `Holmake` picks up the new module (no Holmakefile edits
   expected — Holmake compiles the directory; PLAN_M3 §4).

## Out of scope

Any FORL/Kodkod code (TASK_05+). Any nitpick_hol content.

## Acceptance criteria

- `Refute_ModelFinder_Util.sml` compiles; new unit tests pass; full existing
  selftest still green.
- Every exported helper is one that a later M3 module actually needs
  (spot-check against the plan's module list — no speculative API).
- h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_util.ML` (full).
- `.agent-files/PLAN_M3.md` §4.
- `.agent-files/research/m3-forl-kodkod.md` §7 (facility mapping).
- `src/HolRefute/selftest.sml` test-helper conventions (testutils:
  `tprint` + `OK`/`die`, `test`).
