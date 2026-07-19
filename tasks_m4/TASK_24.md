# TASK_24 — Supplements, differential + soundness corpora, timing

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

TASK_23.

## Objective

Complete the M4 test surface (PLAN_M4 §13.2 supplements, §13.3):
HOL4-authored supplements not already landed with their features,
the QC-vs-MF differential extensions, the soundness-corpus
extensions, and the corpus wall-time measurement with
pre-authorized re-tiering.

## Steps

1. Read PLAN_M4 §13.2 (supplements list), §13.3, M4-D11 (timing);
   `research/m4-examples-corpus.md` §5 Q10; the wall-time numbers
   reported by TASK_21–23.
2. Supplements — audit which already landed with their features
   (multi-model cases in TASK_20, `bits = 9` overflow in TASK_09,
   mutual-group cases in TASK_13, the bisim recheck case in
   TASK_16, refusal flips in TASK_21) and add the rest: `iter`
   pins, `whack`/`need`/`atoms`/`finitize` smokes, and anything
   from the list still missing. Do not duplicate landed tests —
   reference them.
3. Differential (§13.3): extend the QC-vs-MF corpus with
   executable inductive-predicate goals and specialization/box
   on-off pairs (same verdict under both configurations —
   Special_Nits' own discipline); cex *existence* remains the
   contract for polymorphic goals.
4. Soundness (§13.3): extend the `ExpectNone` true-theorem corpus
   per feature — mutual predicates, codata equalities,
   quotient/typedef laws, binary arithmetic identities. Any MF
   counterexample there fails the build.
5. Timing: measure total level-2 corpus wall time on the prepared
   host; if it exceeds ~10 min, re-tier per M4-D11
   (pre-authorized) and record what moved where in the test
   file's header comment.

## Out of scope

README, PLAN bookkeeping, full build, final sweep (TASK_25).

## Acceptance criteria

- Supplement audit documented (comment or test-file header);
  missing supplements landed; no duplicated pins.
- Differential + soundness extensions green at level 2; soundness
  failures fail the build.
- Measured wall time recorded; ≤ ~10 min at level 2 or re-tiered.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §13.2 (supplements), §13.3, M4-D11.
- `.agent-files/research/m4-examples-corpus.md` §5 Q10.
- The M3 differential/soundness corpus sections in
  `src/HolRefute/selftest.sml` (structure to extend);
  TASK_21–23's corpus sections.
