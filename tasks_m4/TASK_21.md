# TASK_21 — Corpus 1: harness + Induct/Special/Pattern + refusal flips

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

TASK_20 (all features live).

## Objective

Start the ported `Nitpick_Examples` acceptance corpus (PLAN_M4
§13.2, M4-D11): the per-source-file `mf_acceptance_case` group
conventions for M4, plus the Induct_Nits (21), Special_Nits (21),
and Pattern_Nits (21) groups, and the two M3 refusal flips (minor
decision 46).

## Steps

1. Read PLAN_M4 §2 (M4-D11), §13.2, minor decisions 44–46;
   `research/m4-examples-corpus.md` §3.3 (the per-file inventory
   for Induct/Special/Pattern), §5 Q1/Q2/Q6; the corresponding
   `Induct_Nits.thy`, `Special_Nits.thy`, `Pattern_Nits.thy` from
   the local Isabelle2025-2 distribution.
2. Extend the M3 acceptance harness conventions for M4:
   MiniSat_JNI primary, `sat4j_smoke` flags kept, 30 s per-case
   cap, `HOLSELFTESTLEVEL = 2` gating; the re-baseline policy
   (M4-D11) encoded — Isabelle's flagged "unfortunate" potentials
   pin our empirically observed verdict with a loosened
   `{Genuine, Potential}` expectation only for those flagged
   cases; semantic potentials stay pinned. Every `ExpectGenuine`
   on an executable goal must carry `cert = SOME` (incl.
   polymorphic goals ≤ card 6).
3. Port the three groups (~63 invocations), translating each lemma
   + nitpick invocation to HOL4 (schematic-goal lemmas dropped,
   minor decision 48; `The` lemmas dropped, Eps twins via `$@`,
   minor decision 44).
4. Rewrite the two M3 `ExpectUnknown` refusal cases (`RTC` and
   GSPEC-over-inductive) to their real M4 verdicts (minor
   decision 46).
5. Record per-group wall time in the test output (feeds TASK_24's
   re-tiering measurement).

## Out of scope

Integer/Datatype/Record/Typedef groups (TASK_22);
Core/Refute/Manual/Hotel (TASK_23); supplements +
differential/soundness extensions (TASK_24).

## Acceptance criteria

- The three groups + refusal flips green at level 2 on the
  prepared host (MiniSat_JNI, 30 s/case) and cleanly skipped
  without Kodkodi.
- Expect verdicts follow the re-baseline policy; executable
  Genuine cases carry `cert = SOME`.
- `Holmake` green; full selftest green (level 0/1 unaffected);
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D11, §13.2, minor decisions 44–46,
  48.
- `.agent-files/research/m4-examples-corpus.md` §3.3, §5.
- Isabelle2025-2 `Induct_Nits.thy`, `Special_Nits.thy`,
  `Pattern_Nits.thy`.
- The M3 acceptance-corpus selftest section (existing
  `mf_acceptance_case` harness and config pattern).
