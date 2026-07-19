# TASK_01 — Front-end `input` field: native tyvars for MF (M4-D1)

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

Nothing (first M4 task; starts from the M3 tip).

## Objective

Implement PLAN_M4 §4 (implementation-order step 1): the backend
`input` declaration (`MonoInstances`/`PolyOriginal`), the singleton
polymorphic instance for MF, production wiring of the naming passes
(minor decision 31), and cert-side rf instantiation of fake-atom
models (§4.3).

## Steps

1. Read PLAN_M4 §2 (M4-D1), §4 in full, minor decision 31;
   `research/m4-implementation-state.md` §3.2, §4;
   `research/m4-mono.md` §12.5 (why native tyvars).
2. Add `datatype goal_form = MonoInstances | PolyOriginal` and the
   `input` field to the backend record in `Refute_Core`; update the
   two registration sites (QC → `MonoInstances`, MF →
   `PolyOriginal`).
3. In `Refute_Core.preprocess`, compute the singleton polymorphic
   instance (assumption-folded `original` before tyvar
   instantiation; `goal`/`qc_gate` computed on it as usual;
   `card = 0`). `refute_problem` dispatches by `input`. Goals
   without tyvars must produce identical inputs for both forms.
4. Wire `rename_colliding_goal_vars` and `assert_user_goal` into
   `run_instance` (they exist and are unit-tested but are never
   called — m4-impl §3.2); they run on the polymorphic goal.
5. MF scope/display: confirm `ground_types` handles tyvars (already
   test-pinned); tyvar atoms display as fake atoms `a1, a2, …`
   (M3-D5 markers); `show_types` lists tyvar cards.
6. Cert-side rf instantiation (§4.3): the certification copy
   instantiates each tyvar to `rf_k` and maps the k fake atoms to
   the k distinct `rf_k` constructors (extending the M3 cert-side
   `ARB` rewrite); display keeps fake atoms. Models at card > 6
   yield Genuine with `cert = NONE` (legitimate per M3 §3.8).
7. Tests: a polymorphic executable goal refutes Genuine with
   `cert = SOME`; a card > 6 polymorphic case pins
   Genuine-with-`cert = NONE`; fake-atom display pin; re-pin any
   existing polymorphic MF cases; QC selftest corpus green
   unchanged (byte-identical behavior).

## Out of scope

The monotonicity calculus itself (TASK_02–04) — tyvar blocks are
not yet mono-fused; `merge_type_vars` (M5 follow-on); any config
unlocks.

## Acceptance criteria

- Backend `input` dispatch works; monomorphic goals unaffected;
  QC corpus green unchanged.
- Naming passes wired into `run_instance`; the naming production pin
  (§13.1: a goal with a `refute$`-prefixed free is renamed, not
  mangled) passes.
- Polymorphic MF goals run as a singleton instance; certification
  pins above pass on the prepared Kodkodi host.
- `Holmake` in `src/HolRefute` green; full M3 selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §2 (M4-D1), §4, minor decision 31.
- `.agent-files/research/m4-implementation-state.md` §3.2, §4.
- `src/HolRefute/Refute_Core.sml` (preprocess, backend record).
- `src/HolRefute/Refute_ModelFinder.sml` (run_instance),
  `Refute_ModelFinder_Model.sml` (certification path),
  `Refute_ModelFinder_Names.sml`.
