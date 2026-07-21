# TASK_13 — Narrowing 1: `ffun`/`cfun` theory content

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

TASK_12 (sequencing; opens the narrowing track — PLAN_M5 §12
step 5).

## Objective

The static theory content for narrowing's function finitization
(PLAN_M5 §3 "`ffun`/`cfun`" bullet, §4.2 item 5's theory half): the
two finitization datatypes and their evaluators, defined once in
`refuteTheory` — never per goal.

## Steps

1. Read PLAN_M5 §3 (ffun/cfun bullet), §4.2;
   `research/m5-narrowing.md` (finitization section);
   `.agent-files/source/Quickcheck_Narrowing.thy` (:185-198 —
   `ffun`/`cfun` and their eval functions).
2. New part in `refuteScript.sml`: ordinary datatypes `ffun`
   (finite function: update list + default) and `cfun` (constant
   function), ports of thy:185-198, plus `eval_ffun`/`eval_cfun`
   with `[compute]` equations.
3. Selftest: statement-shape pins and EVAL sanity on closed
   `eval_ffun`/`eval_cfun` applications.

## Out of scope

The `finitize_functions` term pass, the `finite_functions` flag,
and `UPDATE`-chain display (TASK_19); the engines.

## Acceptance criteria

- Both datatypes + evaluators in `refuteTheory` with `[compute]`
  equations; EVAL sanity pins green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (ffun/cfun), §4.2.
- `.agent-files/source/Quickcheck_Narrowing.thy` (:185-198).
- `src/HolRefute/refuteScript.sml` (part structure).
