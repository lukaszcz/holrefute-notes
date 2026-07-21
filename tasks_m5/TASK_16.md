# TASK_16 — Narrowing 4: plain engine, prenexing, engine selection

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

TASK_15 (core types + refinement algebra).

## Objective

The plain narrowing engine, the PNF prenexing pass, and the
engine-selection rule (M5-D2; PLAN_M5 §3 "PNF normalization",
"Depth semantics"; §4.2 item 2).

## Steps

1. Read PLAN_M5 M5-D2, §3 (depth semantics, PNF normalization),
   §4.2; `research/m5-narrowing.md` §3;
   `.agent-files/source/Narrowing_Engine.hs` (:58-63),
   `narrowing_generators.ML` (:300-308, :406-422).
2. Plain driver in `Refute_Narrow.sml`: the `ref`/`refute` DFS
   (Engine 58-63) over the compiled lazy test; per-hit genuine-only
   retry at the next depth (ML 300-308 semantics).
3. Prenexing pass: port of ML 406-422 as a `Ho_Rewrite` pass
   (`ex_simps`/`all_simps` reversed + the `NOT_FORALL_THM` family),
   run on the already-universally-closed instance, producing the
   `Pnf` prefix/body.
4. Selection rule (M5-D2): plain engine when the prenexed goal is
   purely universal; PNF engine when existentials occur ∧
   `allow_existentials` (new qc field, default true — add it and
   its `show_config` line now). Depth semantics: the outer loop
   runs depth 0..`size` for both engines; shape construction uses
   the loop depth uniformly — Isabelle's hard-wired generator
   depth 100 (upstream FIXME) is **not** reproduced.
5. Unit tests: prenexing goldens (prefix + body pinned for mixed-
   quantifier goals); plain-engine runs against hand-built lazy
   test functions (hit, exhaustion, hole-in-hit); selection-rule
   units (purely-universal → plain; existential + flag → PNF;
   existential + ¬flag → plain-refusal path per M5-D2).

## Out of scope

The PNF engine itself (TASK_17); backend registration/scheduling
(TASK_18) — nothing user-visible fires yet.

## Acceptance criteria

- Plain driver + prenexing + selection unit-tested standalone;
  `allow_existentials` field live.
- No depth-100 constant anywhere (grep-clean).
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D2, §3, §4.2.
- `.agent-files/research/m5-narrowing.md` §3.
- `.agent-files/source/Narrowing_Engine.hs`,
  `narrowing_generators.ML` (:300-308, :406-422).
- `src/HolRefute/Refute_Narrow.sml` (as left by TASK_15).
