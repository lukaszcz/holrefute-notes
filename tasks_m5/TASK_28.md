# TASK_28 — MF parity 6 (Frac 2): registration + nut/Kodkod plumbing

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

TASK_27 (the ersatz suite).

## Objective

M5-D11's plumbing half (PLAN_M5 §7.4 items 2–3):
`register_frac_type`, the frac registry, the ersatz-table merge,
the built-in `rat` registration list, nut producers, and the
Kodkod `to_r` cases. Registration stays **opt-in** in this task
(the default flip is TASK_30's gated decision).

## Steps

1. Read PLAN_M5 M5-D11, §7.4 items 2–3; `research/m5-mf-parity.md`
   §4; `research/m5-implementation-state.md` §3.4 (stub
   inventory); `.agent-files/source/nitpick_hol.ML` (:606-617,
   :1955-1957, :1740-1745).
2. `register_frac_type` + the `frac_registry` store (a skeleton
   exists but is never assigned — find and complete it) +
   ersatz-table merge (the three nitpick_hol.ML port sites).
   Export `register_frac_type` through `Refute`.
3. Built-in registration list for `rat`: the Rat.thy:1140-1154
   analog over `ratTheory`'s operations (registered but **not**
   default-active).
4. Nut producers for the frac Csts
   (`Refute_ModelFinder_Nut.sml`); the four raising Kodkod `to_r`
   cases (Refute_ModelFinder_Kodkod.sml:2261-2270) — the
   gcd/lcm/norm_frac tabulation machinery already exists
   (:387-446); reuse it.
5. Tests (§11.4): serializer/tabulation goldens for the frac
   encoding; binary-ints blocker pins — Preproc.sml:109-121
   already forces unary ints when frac constants occur and the
   driver warns (ModelFinder.sml:338-344): pin both, **no code
   change** there.

## Out of scope

Model display/postprocessor (TASK_29); the ExpectNone corpus and
default decision (TASK_30); `real` (explicitly deferred).

## Acceptance criteria

- Opt-in frac registration works end-to-end to the Kodkod
  encoding on a toy rat goal (solver-gated); goldens + blocker
  pins green.
- `Holmake` + selftest green (JVM-free parts unconditional);
  h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D11, §7.4.
- `.agent-files/research/m5-mf-parity.md` §4,
  `m5-implementation-state.md` §3.4.
- `.agent-files/source/nitpick_hol.ML` (cited lines), `Nitpick.thy`.
- `src/HolRefute/Refute_ModelFinder_{HOL,Nut,Kodkod}.sml` (frac
  skeleton, :2261-2270, :387-446),
  `Refute_ModelFinder_Preproc.sml` (:109-121),
  `Refute_ModelFinder.sml` (:338-344).
