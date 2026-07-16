# TASK_01 — Substrate seam refactor (no new behavior)

## Context

This task is one step of milestone M2 of the **Refute** project: a
HOL4 library `Refute` providing counterexample generation with feature
parity to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 (complete) delivered the QC backend on the
computeLib/EVAL substrate. M2 delivers the fast substrates: the
substrate seam redesigned so substrate (compute/cv/native) is
orthogonal to strategy (exhaustive/random); one unified PRNG so the
same seed yields bitwise-identical candidate streams on every
substrate; `Refute_Extract` (HOL→SML) plus the native in-process
substrate (target ≥10⁵ tests/sec); the cv substrate on the kernel's
`Thm.compute` with a full snapshot/revert protocol; `Auto` substrate
selection; and a substrate conformance suite. **Hard invariant
(owner):** no Refute-originated definition may ever remain in a user's
theory, on any path — revert fully or report `Inapplicable`, never
leak. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M2.md` (M2 — **read it before starting**); primary
evidence in `.agent-files/research/m2-*.md`.

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- None (M1 complete on this branch).

## Objective

PLAN_M2.md §13 step 1: refactor the substrate seam per §5 (M2-D1) with
**no behavior change** — the riskiest refactor lands first, alone.

## Specification

1. **`Refute_Eval.sig` / `Refute_Eval.sml`** (new) per §5.1: move
   `plan`, `candidate`, `run_result` verbatim from `Refute_QC`
   (lines 5-11, 193-207); add `strategy` (`Exhaustive | Random of
   {seed : IntInf.int}`), `run_input`, `compiled_test`,
   `compile_result` (`Compiled | Inapplicable of string list`),
   `substrate` (with `priority` and
   `compile : config -> strategy -> plan list -> compile_result`);
   real registry: `register_substrate` (replace-by-name),
   `get_substrates` (priority order, lower wins). Delete the M1
   dead-code `substrates` ref and hard-coded `selected_substrate`.
   Only `Refute_Eval` gets a `.sig`; other modules stay unconstrained
   structures (minor decision 12).
2. **`Refute_EvalCompute.sml`** (new): relocate the M1 interpreter —
   `traverse`, `eval_rhs`/`eval_boolean`, `exhaustive_values`/
   `numeric_terms`/`exhaustive_function`, the random-value family —
   behavior-unchanged; implement the compute substrate (`compile` for
   both strategies, priority 30). For `Random {seed}` in THIS task,
   seed portableML `Random` exactly as M1 does; the PRNG rewrite is
   TASK_02. `ignored` filtering stays in `traverse`.
3. **`Refute_QC.sml`** slimmed (minor decision 12): keeps plan
   compiler, schedule, `record_candidate`; `exhaustive_run` and
   `random_run` merge into one `strategy_run : strategy -> config ->
   instance list -> outcome` per §5.2 — both backends now dispatch
   through the seam (fixes the M1 random bypass). Backend
   registrations: `strategy_run Exhaustive` (weight 20),
   `strategy_run (Random ...)` (weight 30). Random chunking: chunk
   size = `iterations` for compute (per §5.2 step 3).
4. **Reasons plumbing** (minor decisions 1-2): applicability is the
   outcome of attempting compilation; `NoGenerator (ty, why)` at
   compile time ⇒ `Inapplicable ["no generator for :ty — why"]` for
   all substrates (removes the M1 random-`GaveUp` / exhaustive-
   `Unknown` asymmetry); explicit requested substrate that is
   inapplicable ⇒ backend `Unknown` carrying the reasons (no silent
   fallback); `GaveUp` reason strings merged into the backend's
   `Unknown` when no counterexample is found. Random gains the `msec`
   stat.
5. **`substrate : string` field** added to
   `Refute_Core.counterexample` (minor decision 11), value
   `"compute"` for now; reporting prints it alongside the backend.
6. Selftest: update internal pokes to the new module layout; no
   expectation changes (this step is behavior-preserving, including
   seeded random results).

## Verification

- `Holmake` in `src/HolRefute/` green; `./selftest.exe` exits 0 at
  `HOLSELFTESTLEVEL=2` (full M1 corpus is the safety net).
- Seeded random expectations pass UNCHANGED — if a pinned expectation
  must move, the refactor broke behavior; fix the code, not the pin.

## Acceptance criteria

- New module split exactly as §4's file map (Refute_Eval.sig/.sml,
  Refute_EvalCompute.sml; Refute_QC slimmed); registry real and
  consulted; both strategies flow through `compile`; reasons plumbed;
  `substrate` field present; full selftest green with unchanged
  expectations.
- Style: no tabs, no trailing whitespace, < 80 columns
  (`tools/h4pedant` clean on touched files).

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_01 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
