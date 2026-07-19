# TASK_19 — `whack` unlock + `format` implementation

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

TASK_18.

## Objective

Unlock `whack` and implement the `format` model transformation
(PLAN_M4 §10 last bullets, §14 step 10 second half, minor decisions
38, 43).

## Steps

1. Read PLAN_M4 minor decisions 38, 43;
   `research/m4-driver.md` §7 Q3;
   `research/m4-implementation-state.md` §1.11;
   `research/m4-examples-corpus.md` §2.3 (Hotel's `format = 2`);
   `.agent-files/source/nitpick_model.ML`
   (const_format/format_term_type), `nitpick_hol.ML` (whack path).
2. `whack`: guard deleted; matching per minor decision 38 —
   `{Thy,Name}` + type-instance matching for constants (upstream
   `term_match` semantics), `aconv` for non-constants —
   post-monomorphization goals can hold several instances of one
   polymorphic constant.
3. `format`: the model output transformation (argument grouping via
   `const_format`/`format_term_type`) into
   `Refute_ModelFinder_Model`'s display path; lookups key on
   unboxed types (the TASK_07 helper).
4. Config: `whack` guard deleted (default stays `[]`, live);
   guard-list pin updated. `format` already has its field — it
   gains its consumer.
5. Tests: whack — whacked constant shows as unknown in the model,
   verdict unaffected, the free-var case; format — argument
   grouping unit goldens incl. a Hotel-style `format = 2` shape
   (display-level, JVM-free where possible; one gated end-to-end
   whack smoke).

## Out of scope

Multi-model (TASK_20); the Hotel_Nits corpus case itself
(TASK_23).

## Acceptance criteria

- Whacked constants degrade to unknown without changing verdicts;
  matching covers multiple type instances.
- `format` transforms displayed functions per the goldens.
- Unlock paired with tests; `Holmake` green; full selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` minor decisions 38, 43.
- `.agent-files/source/nitpick_model.ML` (format machinery),
  `nitpick_hol.ML` (whack).
- `.agent-files/research/m4-driver.md` §7 Q3,
  `m4-implementation-state.md` §1.11, `m4-examples-corpus.md` §2.3.
- `src/HolRefute/Refute_ModelFinder_Model.sml`,
  `Refute_ModelFinder.sml`, `Refute_Core.sml`.
