# TASK_14 — Narrowing 2: lazy extraction mode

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

TASK_13 (sequencing within the narrowing track).

## Objective

The lazy extraction mode of `Refute_Extract` (PLAN_M5 §3 "Lazy
extraction" + "Sentinel protocol", §4.2 item 6): the substrate-side
machinery narrowing needs before any engine can run — laziness is
what makes partial (holed) values testable.

## Steps

1. Read PLAN_M5 §3 (Lazy extraction, Sentinel protocol), §4.2;
   `research/m5-narrowing.md` §5.1–5.2.
2. Second mode of `Refute_Extract` emitting: `Susp`-thunked
   constructor fields (the in-tree memoizing `Susp` from
   `src/portableML/poly` is the thunk type), forcing matches, lazy
   structural equality, and `exception Hole of int list` sentinels
   (position payload — replaces GHC's `ErrorCall`-with-encoded-
   position; Poly/ML's precise exceptions make the
   re-run-from-scratch loop deterministic).
3. Plug into the existing `extract_tests_hook` seam
   (Refute_EvalSML.sml:326-345); compilation goes through the
   existing `PolyML.compiler` install (:245-289) and deadline
   machinery (:300-330). Existing (strict) mode is untouched — no
   behavior change for current backends.
4. Unit tests: thunked extraction forces only what a test demands;
   `Hole` propagates its position; lazy structural equality on
   partially-forced values; deadline still honored in lazy mode.

## Out of scope

Engines, shapes, refinement (TASK_15+); everything strict-mode.

## Acceptance criteria

- Lazy mode compiles and passes its unit tests; strict-mode
  behavior bit-identical (full selftest green unchanged).
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Lazy extraction, Sentinel
  protocol), §4.2.
- `.agent-files/research/m5-narrowing.md` §5.1–5.2.
- `src/HolRefute/Refute_Extract.sml`, `Refute_EvalSML.sml`
  (:245-289, :300-330, :326-345 — verify lines).
- `src/portableML/poly` `Susp` module.
