# TASK_04 — Mono part 2: term traversal, driver hookup, Mono_Nits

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

TASK_03 (Mono part 1); TASK_01 (polymorphic goals reach MF).

## Objective

Complete `Refute_ModelFinder_Mono` (frames, `consider_term`,
formula/axiom traversal, `formulas_monotonic`), hook the calculus
into the driver's scope partitioning, and land the ported Mono_Nits
unit suite. `mono` becomes live; `finitize` stays guarded
(PLAN_M4 §5, §14 step 2).

## Steps

1. Read PLAN_M4 §5, minor decisions 2, 3, 4, 6, 8;
   `research/m4-mono.md` §§6–10, §12.1, §14;
   `research/m4-examples-corpus.md` §5 Q7 (Mono_Nits);
   `.agent-files/source/nitpick_mono.ML` (traversal half).
2. Port frames (bound/connective/application incl. 3APP/SWAP/
   arg-order) and the full `consider_term` dispatch with the HOL4
   constant respelling: sets are functions, so the four `set`
   reroutes collapse; `IN x A` is the application `A x`.
   Hand-written mtypes per minor decision 2 (`FINITE`, `SUBSET`,
   `If`, pairs, selectors/constructors, equality/quantifiers);
   `inv`/`O`/`Id` stay unfolded; `fin_fun_body` uses the existing
   `refute$unknown`/`is_unknown` constants.
3. Port formula/axiom traversal (meta/object cases collapse), the
   harmless/bounteous axiom filter (minor decision 8:
   `harmless_consts` respelled to `<`/`≤` analogs by
   `original_name`; `bounteous_consts = [bisim]` is a placeholder
   until codata lands), and `formulas_monotonic`.
4. Wrapper per minor decision 3: `MTYPE`/`BAD` caught in
   `is_type_actually_monotonic` — trace-level report, return
   `false` (deviation comment: upstream crashes). `num`/word types
   classified `is_data_type_deep` (minor decision 4).
5. Driver hookup per minor decision 6: build `actually_monotonic`
   with `Timeout.apply` under `tac_timeout` and pass it through the
   existing `mono_partition_with`
   (Refute_ModelFinder_Scope.sml:588–602) — no Scope change. Add
   `is_type_kind_of_monotonic` (user `SOME false` blocks, else the
   calculus without the fundamental shortcut). Port the verbose
   monotonicity messages. `tac_timeout` gains its first consumer.
6. Tests (§13.1, JVM-free): the ported Mono_Nits suite — 69
   assertions, minus the two `THE` terms, one replaced by `@`
   (minor decision 47) — as a Mono unit suite, not Kodkodi-gated;
   timeout-degradation case; a pin that M3 corpus verdicts are
   unchanged; a multi-tyvar goal shows block fusion (scope count
   pinned — §15 mono exit line, moved up here as the feature's own
   test).

## Out of scope

Finitization plumbing and the `finitize` unlock (TASK_05); the
`binarize` argument's real callers (threads as a constant until
TASK_08).

## Acceptance criteria

- `formulas_monotonic` complete; Mono_Nits suite green JVM-free.
- Driver partitions scope blocks via the calculus; verbose messages
  ported; `mono` rows honored; M3 corpus verdict pin green.
- Block-fusion scope-count pin green on the prepared host.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §5, minor decisions 2–4, 6, 8, 47.
- `.agent-files/source/nitpick_mono.ML` (traversal half),
  `nitpick.ML` lines 360–367 (timeout wrapper, kind_of shortcut).
- `.agent-files/research/m4-mono.md` §§6–10, §12.1, §14.
- `src/HolRefute/Refute_ModelFinder_Mono.sml` (TASK_03 state),
  `Refute_ModelFinder_Scope.sml` (mono_partition_with, 588–602).
- Isabelle `Mono_Nits.thy` from the local Isabelle2025-2
  distribution (test list source).
