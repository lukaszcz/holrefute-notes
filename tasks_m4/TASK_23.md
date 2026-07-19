# TASK_23 — Corpus 3: Core/Refute/Manual/Hotel groups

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

TASK_22.

## Objective

Port the Core_Nits (35), Refute_Nits (40), Manual_Nits (31, incl.
the llist bisim triple, quotient, eval, and mono-option cases), and
Hotel_Nits (1, pinned cards — the records × inductive × format
combination) acceptance groups (PLAN_M4 §13.2, M4-D11) under the
TASK_21 conventions.

## Steps

1. Read PLAN_M4 §13.2, minor decision 44; the group inventories in
   `research/m4-examples-corpus.md` §2.3, §3.3, §5 Q3; the
   corresponding `.thy` files (incl. `Hotel_Nits` and its
   invocation) from the local Isabelle2025-2 distribution.
2. Core_Nits (35) and Refute_Nits (40): port; `The` lemmas dropped
   (~40 across Core/Manual/Refute per minor decision 44); the Eps
   twins port via `$@` — `safe_The` handling is exercised through
   Eps only.
3. Manual_Nits (31): port, pinning the llist bisim triple
   (genuine / quasi-genuine-at-depth-−1 / none — §15 exit line),
   the quotient case (registration in test setup), the eval case,
   and the mono-option case.
4. Hotel_Nits: the single pinned-cards invocation with
   `format = 2` (the TASK_19 machinery's acceptance consumer).
5. Keep per-group wall-time reporting.

## Out of scope

Supplements, differential and soundness extensions, re-tiering
(TASK_24); README/bookkeeping (TASK_25).

## Acceptance criteria

- All four groups green at level 2 on the prepared host and
  cleanly skipped without Kodkodi; re-baseline policy applied;
  executable Genuine cases carry `cert = SOME`.
- The Manual_Nits bisim triple and the Hotel format case pinned.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §13.2, M4-D11, minor decision 44.
- `.agent-files/research/m4-examples-corpus.md` §2.3, §3.3, §5.
- Isabelle2025-2 `Core_Nits.thy`, `Refute_Nits.thy`,
  `Manual_Nits.thy`, `Hotel_Nits` (+ the hotel key-card theory it
  loads).
- The TASK_21/22 corpus sections + harness.
