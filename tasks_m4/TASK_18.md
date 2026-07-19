# TASK_18 — `need` (value pinning) unlock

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

TASK_17.

## Objective

The `need` option end-to-end (PLAN_M4 §10 `need` bullet, §14
step 10 first half, minor decision 40): needed-value terms through
preprocessing, name extraction, bounds, and the datatype axioms;
guard deleted.

## Steps

1. Read PLAN_M4 §10 (need bullet), minor decision 40;
   `research/m4-driver.md` §7 Q7;
   `.agent-files/source/nitpick_preproc.ML` (need path),
   `nitpick_kodkod.ML` (needed_values_for_data_type,
   atom_equation_for_nut, needed_value_axioms_for_data_type,
   sym-break need filter), `nitpick.ML` (need threading).
2. Preproc: `need_ts` gets real content (unfold + `do_middle`
   only), replacing the TASK_08 stub in the 6-tuple.
3. Driver: convert need terms (`Eq`), add to name extraction,
   `choose_reps` + renames per scope; `need_us`/`need_vals` into
   `assembly_params`, `bound_for_sel_rel` (replacing
   `empty_need_values`), and
   `declarative_axioms_for_data_types`.
4. Kodkod: port `needed_values_for_data_type`,
   `atom_equation_for_nut`, `needed_value_axioms_for_data_type`,
   and the sym-break need filter (sym-break suppressed for
   datatypes occurring in needed values). Need overflow
   (constructor atom range exhausted) yields the `[KK.False]`
   unsatisfiable-scope behavior — never a user error.
5. `need` inference stays unimplemented (upstream FIXME parity;
   `NONE` ⇒ no needed-value reasoning) — comment recording it.
6. Config: `need` guard deleted (default stays `NONE`); guard-list
   pin updated.
7. Tests (gated): a need smoke — pinned value appears in the model
   at its atom; the overflow case produces an unsatisfiable scope
   (not an error); sym-break suppression visible in a golden;
   verdicts on a small corpus sample unchanged with `need = NONE`.

## Out of scope

`whack`/`format` (TASK_19); multi-model (TASK_20).

## Acceptance criteria

- `need` rows pin values end-to-end on the prepared host; overflow
  behaves as unsatisfiable scope; `NONE` is byte-identical to M3
  behavior.
- Guard removal paired with the tests; `Holmake` green; full
  selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §10 (need bullet), minor decision 40.
- `.agent-files/source/nitpick_kodkod.ML` (need machinery),
  `nitpick_preproc.ML` (need path), `nitpick.ML` (threading).
- `.agent-files/research/m4-driver.md` §7 Q7.
- `src/HolRefute/Refute_ModelFinder_Preproc.sml`,
  `Refute_ModelFinder.sml`, `Refute_ModelFinder_Kodkod.sml`.
