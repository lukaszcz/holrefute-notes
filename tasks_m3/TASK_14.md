# TASK_14 — Refute_ModelFinder_Nut (nitpick_nut.ML port)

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

TASK_11 (Preproc — nut consumes its output terms) and TASK_13 (Rep).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Nut.sml`: the nut IR,
`nut_from_term`, `choose_reps` (with the full Triad/three-valued
layer), and FreeRel/BoundRel renaming (PLAN_M3 §9, minor decisions
24, 28), with unit tests.

## Steps

1. Read `.agent-files/source/nitpick_nut.ML` in full;
   `.agent-files/research/m3-scope-rep-nut.md` §§3, 8, Q6, Q7;
   PLAN_M3 §9, minor decisions 24, 28.
2. Port the nut datatype and `nut_from_term` over HOL4 terms:
   constructors, selectors (via Refute_ModelFinder_HOL synthesis), built-in
   constants incl. the nat/int table, numerals as `Cst (Num j)` via
   direct syntax recognition (decision 24), sets as functions,
   `Less` only at num/int.
3. Port `choose_reps_in_nut` completely including the polarity
   machinery, `Op2 Triad`, and all three `unsound` switches
   (Unknown/Unrep boolean polarity flip; positive equality on
   non-concrete types; the omitted unrepified quantifier guard) —
   decision 28: the sound/unsound pair discipline requires this in
   M3. Free vars → non-opt; consts per the total/skolem/set/default
   rules; deep-datatype selectors.
4. Port the rename pass to FreeRels/BoundRels with the name pool.
5. M4-only inventory stubbed exactly as tabulated (word/bit
   branches, gcd/lcm/frac, bisim, iterator types dead by
   construction; `co` always false); each stub cites the report's
   M3-closure proof (PLAN_M3 §9 — this is the porting contract).
6. Unit tests: nut_from_term golden forms on a small corpus
   (datatype goal, quantified goal, set/function goal, numeral
   goal); choose_reps rep assignments pinned on fixed scopes for
   sound and unsound variants (Triad appearance pinned).

## Out of scope

FORL formula generation (TASK_15/16); model decoding (TASK_17).

## Acceptance criteria

- Nut unit tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_nut.ML` (full).
- `.agent-files/research/m3-scope-rep-nut.md` (nut/choose_reps
  parts + closure proof).
- `.agent-files/PLAN_M3.md` §9, decisions 24, 28.
- Signatures/exports of `Refute_ModelFinder_HOL`, `Refute_ModelFinder_Scope`,
  `Refute_ModelFinder_Rep`, `Refute_ModelFinder_Peephole`.
