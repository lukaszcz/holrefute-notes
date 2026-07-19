# TASK_12 — Star trick + relation built-ins (TC/inv/O)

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

TASK_11.

## Objective

The star trick for linear inductive predicates (PLAN_M4 §7.4) and
the relation built-in promotions it rides on (minor decision 15):
`relation$TC` as a nut built-in (`Op1 (Closure, …)`), `inv`/`O`
promotion, and the `RTC = RC (TC r)` unfold entries in
`refuteTheory`. `star_linear_preds` unlocked (default true).

## Steps

1. Read PLAN_M4 §7.4, §9 (RTC entry), minor decisions 2 (TC mtype
   condition), 15; `research/m4-inductive.md` §4, §8 Q7;
   `.agent-files/source/nitpick_hol.ML` (linearity/star region).
2. refuteScript slice: `refute_unfold` entries `RTC r = RC (TC r)`
   from `relationTheory.TC_RC_EQNS` + `RC_DEF` unfold; pinned
   theorem-set lists extended.
3. Nut built-ins: `relation$TC` → `Op1 (Closure, …)` (translation
   already ported and golden-tested); `relation$inv` → Converse,
   `relation$O` → Composition in the same commit. Update the
   hand-written mono mtypes per minor decision 2: `relation$TC`
   gets the fragile-set-op mtype now that it is a nut built-in
   (mono and translation must agree on unfolding); `inv`/`O`/`Id`
   stay unfolded.
4. Star trick: gate = Pos ∧ lfp ∧ `star_linear_preds` ∧ linear ∧
   good type; linearity/type checks port verbatim onto the cases
   RHS; base/step reserved constants
   (`refute$base$p`/`refute$step$p`) with `add_simps` equations;
   replacement term `RTC {(y,z). step} `` {y. base}` predicatified
   and unfolded via the RTC entry down to `Closure`. Exact — no
   iterator. Singleton groups only (M4-D6). Display: `base$p`/
   `step$p` as `p.base`/`p.step` (minor decision 26 slice).
5. Config: `star_linear_preds` guard deleted, default true;
   guard-list pin updated.
6. Tests (§13.1 + gated): star linearity/type-gate unit cases
   (linear accepted, non-linear falls back to unrolling); a gated
   end-to-end pin — a linear predicate (e.g. RTC-style
   reachability) refutes exactly via Closure with no iterator row
   in the scope printout; a direct `RTC` goal refutes (unit-level
   precursor of the corpus refusal flip).

## Out of scope

Mutual groups (TASK_13); coinductive (TASK_14); the corpus
`ExpectUnknown` flip commits themselves (TASK_21).

## Acceptance criteria

- TC/inv/O produce nut built-ins with mono agreement; RTC unfolds
  to Closure end-to-end.
- Star gate cases pinned; starred goals show no iterator row;
  non-linear predicates still unroll correctly.
- `star_linear_preds` unlocked with tests; `Holmake` green; full
  selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §7.4, §9, minor decisions 2, 15, 26.
- `.agent-files/source/nitpick_hol.ML` (star/linearity region).
- `.agent-files/research/m4-inductive.md` §4, §8 Q7.
- `src/HolRefute/refuteScript.sml`, `Refute_ModelFinder_Nut.sml`
  (built-in table), `Refute_ModelFinder_Mono.sml` (mtype table),
  `Refute_ModelFinder_HOL.sml`.
