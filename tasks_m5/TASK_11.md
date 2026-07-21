# TASK_11 — SmartGen 4: Compute + cv `Enum`, conformance, hygiene

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick/Quickcheck-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends, M3 the Kodkod model-finder (MF) core, M4 full Nitpick
depth. M5 — specified in `.agent-files/PLAN_M5.md` — completes
parity: (1) native narrowing engines (plain + PNF) with
certification of hits; (2) smart generators — mode inference over
`Hol_reln`/Horn premises compiled to `Enum` plan nodes on all three
substrates; (3) bounded-num quantifier rewrites + the λ-gate
relaxation; (4) deferred MF parity (lbtree/path codatatypes, lazy DB
harvest, merge_type_vars, Frac/rat, inv/O coverage); (5) front-end
polish (`find_unused_assms`, `try_refute`, `certify`/`quiet`);
(6) documentation. Hard invariant (PLAN.md §0.1): Refute defines
nothing at runtime. M5 exit criteria are PLAN_M5 §13.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_10 (Enum live on native).

## Objective

The other two substrates (M5-D6, all-three-substrates decision) and
the two M5-D6 acceptance gates: three-way substrate conformance on
Enum plans, and the `theory_tests` hygiene regression for
enumerator definitions.

## Steps

1. Read PLAN_M5 M5-D6, §5.1 step 4, §11.2; the no-spurious-
   definitions invariant (PLAN.md §0.1) and the existing cv
   snapshot/revert bracket in `Refute_EvalCv.sml`.
2. Compute: for each (relation, mode), define the fueled HOL
   function (fuel argument ⇒ structurally terminating) and EVAL it.
   Definitions must respect the runtime-definition discipline the
   compute substrate already uses — follow its existing covered
   pattern exactly.
3. cv: `cv_auto_trans` the same fueled function inside the existing
   snapshot/revert bracket (per-call definitions are the cv
   substrate's covered pattern; the no-spurious-definitions
   invariant applies in full — any failure must revert, never leak).
4. Remove TASK_10's temporary `Inapplicable` answers.
5. Conformance gate: three-way substrate conformance on Enum plans
   — same goals, same solutions in the same order (the lockstep-
   determinism law), following the existing conformance-suite
   pattern in the selftest.
6. Hygiene gate: `theory_tests` regression — an Enum-bearing goal
   run through cv leaves zero export footprint (clone the existing
   theory_tests hygiene pattern).

## Out of scope

Smart-payoff end-to-end pins and the corpus reach probe (TASK_12).

## Acceptance criteria

- Enum plans run on all three substrates; three-way conformance
  green; `theory_tests` hygiene regression green.
- No runtime definition leaks (cv bracket verified by the hygiene
  test).
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D6, §5.1, §11.2.
- `src/HolRefute/Refute_EvalCompute.sml`, `Refute_EvalCv.sml`
  (snapshot/revert bracket, existing plan-node cases).
- `src/HolRefute/theory_tests/` (hygiene test pattern),
  `selftest.sml` (conformance suite pattern).
