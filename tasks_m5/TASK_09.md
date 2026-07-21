# TASK_09 — SmartGen 2: mode inference + premise reordering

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

TASK_08 (module + intro triples exist).

## Objective

The mode-inference layer of `Refute_SmartGen` (M5-D6 pipeline step
1; minor decisions D-M5-SG4/SG5/SG7): mode datatype, the decreasing
fixpoint, per-clause checking, the five-criterion premise
reordering, and Generator-premise insertion.

## Steps

1. Read PLAN_M5 §3 (Smart generators — mode-inference scope,
   reordering, mutual groups), §5.1 step 1, §11.2;
   `research/m5-smart-generators.md` (mode-inference sections —
   it line-cites Isabelle's `mode_inference.ML`, which is not in
   `.agent-files/source/`; if the research doc's excerpts are
   insufficient, read the file from the Isabelle2025-2
   installation).
2. Mode datatype + inference: decreasing fixpoint over candidate
   modes (mode_inference.ML:470-546 shape), per-clause check
   (:373-426), five-criterion reordering (:313-349),
   Generator-premise insertion for missing variables (:400-423).
   The reordering and Generator-insertion ports are the substance —
   port them intact.
3. Scope limits (implement as decided): first-order positive-only
   modes; negated premises are always side conditions; no polarity
   split. Relations with higher-order parameters yield a
   degradation marker (the consumer will fall back to `Guard`).
4. Mutual groups: recover SCCs via the existing
   `joint_intro_triple_for` (Refute_ModelFinder_HOL.sml:1501-1519);
   cross-group references use previously compiled modes or degrade.
5. Config: `reorder_premises : bool` (default true, §9) consumed
   here (mirrors `no_topmost_reordering`); reordering includes the
   goal-level clause.
6. Unit tests (§11.2): mode assignment on a zoo of `Hol_reln`
   relations — linear, mutual, generator-insertion cases,
   HO-parameter degradation; reordering-criteria units;
   `reorder_premises := false` respected.

## Out of scope

Enumerator compilation, `Enum`, plan/trigger integration (TASK_10).

## Acceptance criteria

- Inference + reordering + Generator insertion pass the zoo units;
  degradation marker on HO parameters; mutual groups via SCC.
- `reorder_premises` field live with default true.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Smart generators), §5.1, §9, §11.2.
- `.agent-files/research/m5-smart-generators.md`.
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (:1501-1519).
- `src/HolRefute/Refute_SmartGen.sml` (as left by TASK_08).
