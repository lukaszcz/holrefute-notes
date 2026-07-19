# TASK_22 — Corpus 2: Integer/Datatype/Record/Typedef groups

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

TASK_21 (harness conventions).

## Objective

Port the Integer_Nits (40), Datatype_Nits (14), Record_Nits (15,
flat), and Typedef_Nits (14) acceptance groups (PLAN_M4 §13.2,
minor decision 45) under the TASK_21 conventions.

## Steps

1. Read PLAN_M4 §13.2, minor decisions 45; the group inventories in
   `research/m4-examples-corpus.md` §3.3, §5 Q4; the corresponding
   `.thy` files from the local Isabelle2025-2 distribution; the
   TASK_21 harness section.
2. Integer_Nits: port the 40 invocations; the unary/binary pairs
   must agree (§15 exit line). Where `binary_ints = smart` fails to
   fire because a Suc-free restatement is missing, extend the
   refuteScript restatement set empirically (per §9 — determined
   against `should_use_binary_ints`/`may_use_binary_ints`); each
   addition extends the pinned theorem-set lists in the selftest.
3. Datatype_Nits: port the 14 invocations.
4. Record_Nits: port the 15 as flat records (minor decision 45 —
   extension lemmas flattened, verdicts preserved).
5. Typedef_Nits: port the 14, registering the needed typedefs via
   `register_typedef` in the test setup (the unportable Typedef
   corpus cases are covered by the guard — expect Unknown where the
   plan says so).
6. Keep per-group wall-time reporting.

## Out of scope

Core/Refute/Manual/Hotel (TASK_23); supplements and
differential/soundness (TASK_24).

## Acceptance criteria

- All four groups green at level 2 on the prepared host and
  cleanly skipped without Kodkodi; re-baseline policy applied;
  executable Genuine cases carry `cert = SOME`.
- Integer unary/binary agreement holds; restatement-set pins
  updated for any additions.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §13.2, §9 (restatement growth), minor
  decision 45.
- `.agent-files/research/m4-examples-corpus.md` §3.3, §5.
- Isabelle2025-2 `Integer_Nits.thy`, `Datatype_Nits.thy`,
  `Record_Nits.thy`, `Typedef_Nits.thy`.
- The TASK_21 corpus section + harness; `refuteScript.sml`
  (restatement lists).
