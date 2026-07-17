# TASK_13 — Refute_ModelFinder_Peephole + Refute_ModelFinder_Rep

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

TASK_12 (Refute_ModelFinder_Scope). Also needs Refute_Forl's AST (TASK_05,
already landed by ordering).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Peephole.sml` (nitpick_peephole.ML
port: 31 smart constructors, name pool, atom codecs) and
`src/HolRefute/Refute_ModelFinder_Rep.sml` (nitpick_rep.ML port), with
arithmetic unit tests (PLAN_M3 §4, §9, §13.1).

## Steps

1. Read `.agent-files/source/nitpick_peephole.ML` and
   `.agent-files/source/nitpick_rep.ML` in full;
   `.agent-files/research/m3-scope-rep-nut.md` (rep sections) and
   `m3-kodkod-translation.md` (peephole references).
2. Refute_ModelFinder_Peephole: the 31 smart constructors over the FORL AST
   (gated by `peephole_optim`), the name pool, atom encode/decode
   codecs. Honor M4-only stub sites exactly as tabulated in the
   reports (cite the report at each stub).
3. Refute_ModelFinder_Rep: the five reps (`Any`/`Formula`/`Atom`/`Struct`/
   `Vect`/`Func`/`Opt` as upstream structures them), arity/card
   computations, `best_*_rep` functions, rep ordering/unification.
   Drop `binarize` threading where it was pure plumbing (PLAN_M3
   §9).
4. Unit tests (§13.1): rep arity/card computations on fixed
   scopes; atom codec round-trips; peephole smart-constructor
   identities (e.g. simplification of constant formulas) on
   hand-built FORL terms.

## Out of scope

Nut IR and choose_reps (TASK_14); kodkod translation (TASK_15/16).

## Acceptance criteria

- Unit tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_peephole.ML`, `nitpick_rep.ML`
  (full).
- `.agent-files/research/m3-scope-rep-nut.md` (rep parts),
  `m3-kodkod-translation.md` (peephole parts).
- `.agent-files/PLAN_M3.md` §9.
- `src/HolRefute/Refute_Forl.sml` (AST), `Refute_ModelFinder_Scope.sml`.
