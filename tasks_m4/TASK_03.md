# TASK_03 — Refute_ModelFinder_Mono part 1: mtypes + constraint solving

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

TASK_02 (`Refute_PropSat`).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Mono.sml` (loaded between
HOL and Scope, minor decision 5) with the calculus's data-structure
and constraint-solving half: mtypes, annotations, caches,
constraint generation, the Q6 fix (M4-D3), the SAT encoding, and
`solve` (PLAN_M4 §5).

## Steps

1. Read PLAN_M4 §2 (M4-D3), §5, minor decisions 1, 5;
   `research/m4-mono.md` §§1–4, §11.3 (the Q6 bug), §13
   (function-by-function map); `.agent-files/source/nitpick_mono.ML`
   (the corresponding regions; skim the rest).
2. Port mtypes (`MAlpha`/`MFun`/`MPair`/`MType`/`MRec`), the
   G/N/F/T annotations, `mtype_of_type` and the two mcaches with
   MRec repair.
3. Port comparison (`comps`) and assignment (`assign`) clause
   generation with the eager-contradiction `UNSOLVABLE` path.
4. Port `do_notin_mtype_fv` **with the Q6 fix**: the A-atom Minus
   case emits `Plus` domain constraints for a ∈ {G, N}, matching
   paper Def 6.3 and the file's own V-case. Comment cites
   [m4-mono §11.3]. Add the regression test (a constraint set where
   the unfixed code under-constrains).
5. Port the 2-bits-per-var SAT encoding onto `Refute_PropSat` and
   `solve` per minor decision 1: one solver call under the remaining
   `tac_timeout` budget (the two-stage 0.02 s dance is NOT ported —
   deviation comment in code); keep the trivial all-false/all-true
   valuation shortcut and forced-literal extraction.
6. JVM-free tests (§13.1): SAT-reduction goldens on fixed constraint
   sets; the Q6-fix regression; solve on trivially
   satisfiable/unsatisfiable constraint sets. Export enough surface
   for tests (or a test-only substructure), keeping the public
   signature minimal.

## Out of scope

Frames, `consider_term`/formula traversal, `formulas_monotonic`,
driver hookup, Mono_Nits (all TASK_04); finitization plumbing
(TASK_05). The module may compile with the traversal half absent —
keep it partial-but-compiling with a clearly marked continuation
point.

## Acceptance criteria

- Mtype/constraint/SAT-encoding port complete for the covered
  regions; Q6 regression passes and the fix site carries the
  required comment.
- JVM-free goldens pass; no Kodkodi needed.
- `Holmake` in `src/HolRefute` green (module in the Holmakefile
  stanzas at the Mono load position); full selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §2 (M4-D3), §5, minor decisions 1, 5.
- `.agent-files/source/nitpick_mono.ML` (data structures through
  solve; skim the traversal half).
- `.agent-files/research/m4-mono.md` §§1–4, §11.3, §13.
- `src/HolRefute/Refute_PropSat.sml` (TASK_02's surface).
