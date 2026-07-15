# TASK_04 — Refute_Core: types, config, backend registry, reporting

## Context

This task is one step of milestone M1 of the **Refute** project: a HOL4
library `Refute` providing counterexample generation with feature parity
to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 delivers the QC backend (random + exhaustive strategies
with smart-quantifier premise pruning) on the computeLib/EVAL substrate,
plus framework, generator derivation, public API, support theory, build
wiring, and selftest. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M1.md` (M1 — **read it before starting**).

All work must be a step toward these goals, but the ultimate plan goals
are NOT acceptance criteria for this task — only the criteria below are.

## Dependencies

- TASK_02 (skeleton). Independent of TASK_03.

## Objective

Fill `src/HolRefute/Refute_Core.sml` with the core types, config
record + updaters, backend registry, trace flag, and report printing.
NO orchestration/preprocessing yet (those are TASK_07/TASK_12).

## Specification

Implement per PLAN_M1.md:
- **§6.1 core types**: `certainty`, `counterexample`, `outcome`,
  `problem`, `backend` — exactly as written (including the notes on
  `NoCounterexample` semantics, which strategies enforce later).
- **Backend registry** (§6.1 notes): `register_backend`,
  module-level alist ordered by `(weight, name)`; re-registration
  under the same name replaces. Expose a lookup/selection function
  (name-filtered + `configured()` — used by TASK_12).
- **§6.2 config**: `expectation`, `substrate_choice`, `qc_config`,
  `config` records with the listed defaults; `default_config`;
  `the_config : config ref`; `show_config`; per-field functional
  updaters `upd_*` for every field, qc fields flattened
  (`upd_size : int -> config -> config` updates `qc.size`, etc.).
  Follow the in-tree `metisTools.parameters`/`update_*` pattern
  (`src/metis/metisTools.sig:28-33`).
- **Trace** (§3.4): `Feedback.register_trace ("Refute", ref, 4)`;
  levels 0–4 as documented. Provide an internal `say`-style helper
  gated on the level so callers at trace 0 get pure values.
- **§6.11 reporting**: report formatting for outcomes — bindings in
  goal-variable order, `evals`, stats line
  `(size 3, card 2, 412 tests, 0.4s)`, potential-cex reasons + the
  "…continuing search for a genuine counterexample" hint, `Unknown`
  reasons one per line, `tag` appended verbatim. Output via
  `Feedback`-respecting `HOL_MESG`-style printing gated on trace ≥ 1.
  (PLAN.md §3.6 has the format sketch; keep it simple and adjust in
  TASK_13 if corpus output looks poor.)

Since `.sml`-only modules export everything, keep internal helpers in
a local scope or clearly-named private substructure; the public facade
comes in TASK_12.

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section (append to `selftest.sml`): updater round-trips
  (`upd_size 5` changes only `qc.size`); registry replace-on-same-name
  and `(weight, name)` ordering with dummy backends; a smoke call of
  the report printer on a hand-built `counterexample` at trace 0
  (silent) — checked with `check_result`/`require_msg` style helpers.

## Acceptance criteria

- Module compiles; selftest sections green; no orchestration code.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_04 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
