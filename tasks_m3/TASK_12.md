# TASK_12 — Refute_ModelFinder_Scope (nitpick_scope.ML port, M3-D4)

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

TASK_10 (Refute_ModelFinder_HOL: recognizers, cardinality arithmetic).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Scope.sml`: scope enumeration with
the M3-D4 fundamental-mono shortcut, plus arithmetic/enumeration
unit tests (PLAN_M3 §9, §2 row M3-D4, minor decision 27).

## Steps

1. Read PLAN_M3 §2 row M3-D4, §9, minor decision 27, §13.1;
   `.agent-files/research/m3-scope-rep-nut.md` (scope sections, Q2,
   Q3, Q4); `.agent-files/source/nitpick_scope.ML` in full.
2. Port scope types and enumeration: `all_scopes`, cost ordering,
   truncation, card repair. Card default `1-10`; keep the
   `skipped > 0` warning path (data for the driver).
3. Mono partition per M3-D4: user `mono` override *orelse*
   `is_type_fundamentally_monotonic` (datatypes/records/numbers,
   TypeBase recognizers only) *orelse* the calculus **stubbed to
   `false`** (cite nitpick.ML:363 in a comment). Only type variables
   become extra Cartesian scope factors.
4. Keep the facto pair structure (`complete`/`concrete` as
   `bool * bool`, `finitizable_dataTs = []` makes both equal in M3)
   so M4 slots in without type changes (decision 27). Port the three
   upstream FIXMEs bug-for-bug with comments preserved.
   `pseudo_frees` hardwired `[]` (decision 22).
5. Unit tests (§13.1): card/offset computations; scope enumeration
   counts + cost ordering on fixed inputs; card repair cases
   (`card unit = 3` ⇒ 1, unfillable datatype decrements); mono
   partition on representative types (tyvar vs datatype vs num).

## Out of scope

Rep/nut layers (TASK_13/14); the M4 monotonicity calculus.

## Acceptance criteria

- Scope unit tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §2 (M3-D4), §9, decision 27.
- `.agent-files/research/m3-scope-rep-nut.md` (scope parts).
- `.agent-files/source/nitpick_scope.ML` (full).
- `src/HolRefute/Refute_ModelFinder_HOL.sml` exports.
