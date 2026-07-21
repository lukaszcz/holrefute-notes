# TASK_05 — `try_refute`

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

TASK_04 (`quiet` field; sequencing for selftest edits).

## Objective

Add `Refute.try_refute` (PLAN_M5 §3 items 2.b–2.d, §8): the
Isabelle `try`-protocol entry point for use by automation.

## Steps

1. Read PLAN_M5 §3 (`try_refute` 2.b-2.d), §8, §11.5;
   `research/m5-frontend-polish.md` §2; `.agent-files/source/try.ML`
   (protocol shape).
2. Implement `try_refute` with result type
   `(string * outcome) option` (winning backend name + outcome,
   the `try.ML` protocol). It forces `sequential`, a fixed seed,
   and `NoExpectation`; runs quiet.
3. Whole-call budget: an outer `Timeout.apply` around
   `refute_problem`. Leave a comment recording deadline threading
   into backends as the Nitpick-style future refinement (per plan).
4. Backend weights are already try-parity (20/30/50, ordering at
   Refute_Core.sml:1055-1059); narrowing will slot in at 40 in
   TASK_18 — nothing to do here beyond not breaking that ordering.
5. Export through `Refute.sig`/`Refute.sml`.
6. Tests (§11.5): produces no output; deterministic across two
   runs (fixed seed + sequential); result protocol pinned on a hit
   and a miss; whole-call budget honored (a deliberately slow call
   returns NONE within the budget rather than overrunning).

## Out of scope

`find_unused_assms` (TASK_06); the narrowing backend itself.

## Acceptance criteria

- `try_refute` exported with the exact result protocol; forces
  sequential/fixed-seed/NoExpectation; budget honored via
  `Timeout.apply`.
- All four §11.5 try_refute test bullets green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (try_refute), §8, §11.5.
- `.agent-files/research/m5-frontend-polish.md` §2.
- `.agent-files/source/try.ML`.
- `src/HolRefute/Refute.sig`/`.sml` (entry-point conventions),
  `Refute_Core.sml` (:1055-1059 weight ordering).
