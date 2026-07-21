# TASK_26 — MF parity 4: `merge_type_vars`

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

TASK_25 (sequencing in the MF track).

## Objective

The `merge_type_vars` MF option (PLAN_M5 §3 "merge_type_vars",
§7.3): scope fusion across type variables, Isabelle parity with
the sortless-HOL4 degeneration.

## Steps

1. Read PLAN_M5 §3 (merge_type_vars 3.5), §7.3, §11.4;
   `research/m5-mf-parity.md` §3;
   `.agent-files/source/nitpick_hol.ML` (:2375-2394),
   `nitpick.ML` (:257, :265 — evals coverage).
2. `mf_config` field `merge_type_vars : bool` (default false,
   Isabelle parity; §9). In sortless HOL4 the merge degenerates to
   "replace every goal tyvar by the alphabetically first"
   (nitpick_hol.ML:2375-2394 port).
3. Hook pre-`make_context` per instance
   (Refute_ModelFinder.sml:300-305); the substitution covers the
   instance's `evals` (parity, nitpick.ML:257, 265).
4. Certification: sound as a type instantiation under M4-D1's
   fake-atom rf-instantiation — verify, and add the cert-side
   compatibility test.
5. The "scope limit reached" hint gains the parity mention of
   `merge_type_vars` (ModelFinder.sml:819-821).
6. Tests (§11.4): fused-scope end-to-end case (a two-tyvar goal
   that only fits in the scope budget when merged); evals
   coverage; cert-side rf-instantiation compatibility; hint text
   golden.

## Out of scope

Frac/rat (TASK_27+); any default flip (stays false).

## Acceptance criteria

- Field live (default false), hook + evals coverage + hint text
  in place; all four test bullets green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (merge_type_vars), §7.3, §9, §11.4.
- `.agent-files/research/m5-mf-parity.md` §3.
- `.agent-files/source/nitpick_hol.ML` (:2375-2394), `nitpick.ML`
  (:257, :265).
- `src/HolRefute/Refute_ModelFinder.sml` (:300-305, :819-821).
