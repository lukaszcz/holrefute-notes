# TASK_18 — Refute_ModelFinder driver, registration, `Refute.nitpick`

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

TASK_17 (model reconstruction + certification functions).

## Environment

Prepared offline Kodkodi host per PLAN_M3 §0 — no network, install
nothing; run the §0 preflight before gated smoke tests.

## Objective

Create `src/HolRefute/Refute_ModelFinder.sml` — the driver (nitpick.ML port
under M3's degeneracies) — register the backend, and add the
`Refute.nitpick` preset so the pipeline works end to end
(PLAN_M3 §11, §6 last paragraph, minor decisions 1–9).

## Steps

1. Read `.agent-files/source/nitpick.ML` (driver structure);
   `.agent-files/research/m3-driver.md` §1.13 pseudocode, §§3–5, 7,
   and Q1–Q6; PLAN_M3 §11, minor decisions 1–9.
2. Port `pick_them_nits_in_term`'s structure: goal setup (negation
   per instance from `#original` — the MF backend negates, per
   decision 5; `falsify` gates negation and wording), table +
   mf_context assembly, preprocess, nut conversion + name extraction
   once, mono partition, solver selection, `all_scopes`,
   `chunk_list batch_size`, `run_batches`/`run_batch`/
   `solve_any_problem` with the sound/unsound pair discipline and
   `co_js` UNSAT-sibling pruning, per-model reconstruction +
   certification (TASK_17's functions), verdict table →
   `Counterexample`/`NoCounterexample`/`Unknown`.
3. Deadline threading (decision 1): own absolute deadline
   (`now + timeout − 1 s`), timeout verdict (`potential` if
   `met_potential > 0`, else `unknown`) before the core `Timeout`
   backstop; Kodkodi gets remaining time minus the 250 ms fudge.
4. Decisions to honor: batching/delay/dedup defaults (2);
   `max_potential`/`max_genuine` clamped to 1 (2); simplified
   upstream dead code with citations (4); `NoCounterexample` mapping
   and generalized wording (6); inductive predicates refused via
   `IndDefLib.rule_induction_map()` with the "unsupported until M4"
   reason (7); the full certainty protocol (8); stats keys and
   `substrate = "kodkod"` (9).
5. Per-instance iteration (§11): monomorphic instances in `card`
   order under the shared deadline, stop at first decisive-per-D2
   result; instance `card` reported in stats.
6. Registration: backend record `{name = "kodkod", weight = 50,
   requires = AnyGoal, configured = Refute_Forl.is_configured, ...}`;
   `Refute.sml` forces `Refute_ModelFinder.register_backends ()` at load (QC
   precedent); `Refute.nitpick` preset =
   `backends := SOME ["kodkod"]`; sig/facade re-exports.
7. Selftests: "kodkod not configured" outcome pin (§13.4);
   `Refute.nitpick` preset pin; a minimal gated end-to-end smoke
   (one refutable goal through `Refute.refute` with
   `backends := SOME ["kodkod"]`).

## Out of scope

The full MF acceptance corpus (TASK_19); differential/hygiene/
interrupt suites (TASK_20); README/build sweep (TASK_21).

## Acceptance criteria

- Gated end-to-end smoke finds and reports a counterexample on the
  prepared host; without Kodkodi the backend reports
  not-configured and all existing tests are unaffected.
- Preset + not-configured pins pass; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick.ML`.
- `.agent-files/research/m3-driver.md` (cited sections).
- `.agent-files/PLAN_M3.md` §0, §11, §6 (last paragraph), minor
  decisions 1–9.
- Exports of `Refute_ModelFinder_Model`, `Refute_ModelFinder_Kodkod`,
  `Refute_Forl`, `Refute_ForlSat`, `Refute_Core` backend API;
  `Refute.sml` registration precedent.
