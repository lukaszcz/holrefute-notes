# TASK_03 — `mf` config sub-record

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. M3 exit
criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo corpus
(certified Genuine where executable); JVM-free suites green without
Kodkodi; QC behavior byte-identical to M2 when Kodkodi is absent;
zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_02 (front-end restructure complete; core files stable).

## Objective

Add the `mf` configuration sub-record beside `qc` in `Refute_Core`
(PLAN_M3 §6), fields inert (no consumer yet), following the
established updater pattern.

## Steps

1. Read PLAN_M3 §6 and `.agent-files/research/m3-driver.md` §3
   (Isabelle defaults); skim the existing `qc` sub-record pattern in
   `Refute_Core.sml` (`map_qc`, `upd_qc`, per-field `upd_*`,
   defaults, `show_config`) and `m3-integration-state.md` §2.2.
2. Add the `mf` record with the M3-live fields and defaults exactly
   as listed in §6: `card`, `max`, `mono`, `wf`, `sat_solver`,
   `batch_size`, `falsify`, `user_axioms`, `destroy_constrs`,
   `total_consts`, `peephole_optim`, `datatype_sym_break`,
   `kodkod_sym_break`, `max_potential`, `max_genuine`, `atoms`,
   `format`, `show_types`, `show_skolems`, `show_consts`, `debug`,
   `overlord`, `max_threads`, `tac_timeout`.
3. Add the reserved M4 fields (`specialize`, `box`,
   `binary_ints`/`bits`, `star_linear_preds`, `iter`, `bisim_depth`,
   `finitize`, `whack`, `need`); a non-default value raises
   `"<field>: not implemented until M4"`, as do
   `max_potential`/`max_genuine` > 1. Core-level fields (`timeout`,
   `evals`, `expect`, `no_assms`, trace) are reused, not duplicated.
4. Wire `map_mf`/`upd_mf`/per-field updaters, `show_config` output,
   and `Refute.sig`/`Refute.sml` facade re-exports.
5. Extend the updater-locality selftest to the `mf` record; add a
   test pinning the "not implemented until M4" error.

## Out of scope

Any consumer of these fields; `Refute.nitpick` preset (TASK_18);
MF backend code.

## Acceptance criteria

- Full existing selftest green; new updater-locality + M4-error
  tests pass.
- `show_config` displays the mf record.
- `Holmake` in `src/HolRefute` succeeds; selftest runs clean.
- h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §6.
- `.agent-files/research/m3-driver.md` §3;
  `m3-integration-state.md` §2.2.
- `Refute_Core.sml` (qc config region), `Refute.sig`,
  `Refute.sml`, updater-locality section of `selftest.sml`.
