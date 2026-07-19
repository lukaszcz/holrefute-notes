# TASK_16 — Codatatypes 2: cyclic models, recheck, `bisim_depth` unlock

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

TASK_15.

## Objective

The model/verdict half of codatatypes (PLAN_M4 §8, §14 step 8
second half): cycle-cutting reconstruction with ω display, the
`bisimilar_values` post-hoc recheck, the `codatatypes_ok` verdict
conjunct, and the `bisim_depth` unlock (default `[9]`).

## Steps

1. Read PLAN_M4 §8 (model bullet), minor decisions 34, 35, 36;
   `research/m4-codata-quot-typedef.md` §5.5, §7 Q8;
   `research/m4-driver.md` §7 Q4;
   `.agent-files/source/nitpick_model.ML` (cycle handling,
   bisimilar_values).
2. Reconstruction (minor decision 36): `term_for_data_type` gains
   the `seen`-cut + cyclic variable + `safe_The (λω. ω = t[ω])`
   wrap; `ω` with ASCII fallback `"w"`.
3. Recheck (minor decision 34): `bisimilar_values` +
   `is_codatatype_wellformed` when `bisim_depth = −1`, with
   `max_depth = Σ codatatype cards` (sound by the atom-counting
   argument).
4. Verdict (minor decision 35): static `genuine_means_genuine`
   conjuncts stay precomputed per instance; `MFM.certify` conjoins
   the per-reconstruction `codatatypes_ok` where the data already
   flows; the `bisim_depth` hint joins `authenticity_reasons`
   (complete the TASK_05 stub if one was left);
   `bisim`/`bisim_iterator_max` filtered from displayed constants.
5. Config: `bisim_depth` guard deleted; default `[~1] → [9]`;
   guard-list pin updated.
6. Tests (§13.1 + gated): `bisimilar_values` unit cases; the
   capped-sync selftest (iterator card ≤ Σ codata cards, visible in
   scope printouts); gated end-to-end — `xs ≠ LCONS a xs` refutes
   Genuine with the cyclic value displayed via ω (§15 exit demo,
   landed as this feature's test); a `bisim_depth = [~1]`
   quasi-genuine + recheck case (§13.2 supplement, landed here);
   soundness entries (true codata equalities → `ExpectNone`).

## Out of scope

Quotients/typedefs (TASK_17); the Manual_Nits bisim triple corpus
pin (TASK_23).

## Acceptance criteria

- Cyclic countermodels reconstruct and display with ω; no
  reconstruction loop on `co` types.
- Recheck + `codatatypes_ok` live; the depth −1 case yields the
  pinned quasi-genuine/recheck behavior.
- `bisim_depth` unlocked (default 9) with tests; `Holmake` green;
  full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §8, minor decisions 34–36.
- `.agent-files/source/nitpick_model.ML` (cycle/recheck regions).
- `.agent-files/research/m4-codata-quot-typedef.md` §5.5, §7,
  `.agent-files/research/m4-driver.md` §7 Q4.
- `src/HolRefute/Refute_ModelFinder_Model.sml`,
  `Refute_ModelFinder.sml` (verdict assembly),
  `Refute_Core.sml` (config).
