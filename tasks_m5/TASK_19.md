# TASK_19 — Narrowing 7: function finitization (`ffun`/`cfun` pass)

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

TASK_18 (backend live), TASK_13 (theory content).

## Objective

Function counterexamples for narrowing (PLAN_M5 §3 "ffun/cfun"
bullet, §4.2 item 5): the `finitize_functions` HOL-term pass, the
`finite_functions` flag, and `UPDATE`-chain display.

## Steps

1. Read PLAN_M5 §3 (ffun/cfun), §4.2 item 5;
   `.agent-files/source/narrowing_generators.ML` (:352-401 —
   `finitize_functions` + `eval_finite_functions`).
2. Port `finitize_functions` as a HOL-term pass over the narrowing
   instance: function-typed quantified variables become
   `ffun`-valued (via TASK_13's datatypes + `eval_ffun`);
   higher-order domains get `cfun` (constant functions only), as
   upstream. Flag `finite_functions : bool` (default true, Isabelle
   parity, §9) gates the pass.
3. Display: reconstructed function values render as
   `combinTheory.UPDATE` chains (PLAN.md §3.3 convention), through
   the reconstruction/display path TASK_18 extended.
4. Tests (§11.1): a goal refuted only by a non-trivial function
   counterexample, displayed as an `UPDATE` chain (golden); a
   higher-order-domain case producing a `cfun` (constant) display;
   `finite_functions := false` disables the pass (and the goal
   degrades as before).

## Out of scope

Certification of finitized hits beyond the existing EVAL path
(TASK_20/21 handle grounding/replay).

## Acceptance criteria

- Function counterexamples land and display as `UPDATE` chains;
  `cfun` covers HO domains; flag live with default true.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (ffun/cfun), §4.2, §9.
- `.agent-files/source/narrowing_generators.ML` (:352-401).
- `src/HolRefute/Refute_Narrow.sml`, `refuteScript.sml` (TASK_13
  part), the display/reconstruction path from TASK_18.
