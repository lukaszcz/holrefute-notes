# TASK_10 — Random strategy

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

- TASK_09 (interpreter, schedule, seam — random reuses all of it).

## Objective

In `src/HolRefute/Refute_QC.sml`: the random strategy over the same
plan interpreter, and registration of backend `"random"` (PLAN_M1.md
§6.7 "Random"; seed policy §3.1).

## Specification

- **Two-parameter scheme**
  (`.agent-files/source/random_generators.ML:190-272`):
  `rnd : genspec -> {budget : int, size : int} -> rng -> term`.
  Weighted constructor choice: non-recursive weight 1; recursive with
  zero-min-depth args weight `budget`; recursive needing depth `k > 0`
  weight `beyond k budget = if budget > k then budget else 0`.
  Recursive args recurse at `budget − 1`, non-recursive at full
  `size`. Entry point floors the budget at the type's `min_size`
  (the ML:249-272 `max l i`). Weighted selection via `Random.range`
  (portableML `Random`, Paulson LCG).
- **Numerics** (§6.7): `Num` uniform `0..size`; `Int` uniform
  `−size..size`; `char` uniform over 256; words uniform `0..2ⁿ−1`.
- **Functions**: eager graph generation **[deviation, documented in
  §6.7]** — enumerable domain → total UPDATE chain over a drawn
  default; non-enumerable → `size` random points over a random
  default. `allow_function_inversion = false`: reject goals whose
  premises require inverting a generated function (flag reserved).
- **Seed policy** (§3.1): one module-level generator from
  `Random.newgenseed 42.0`, advanced across calls; `qc.seed = SOME s`
  re-seeds a private generator for that call (exact reproduction).
- **Loop**: per size `1..qc.size`, `iterations` draws; each draw = one
  interpreter run where `Gen` nodes draw; guard-failed draws cost one
  iteration (Isabelle semantics). `GenCustom` uses the user `random`
  override.
- **Registration**: backend `"random"`, weight 30 (exhaustive wins
  races, §3.5).

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section: with `seed := SOME 1`, refute `REVERSE xs = xs`
  and an arithmetic non-theorem (`x − y + y = x` on num) via the
  random backend directly; same seed twice ⇒ identical outcome/stats
  (reproducibility); distinct seeds may differ (do not assert they
  do); a run with the session generator completes; recursive-datatype
  draws respect min_size floors (draw many `'a list` values at small
  budget without exceptions).

## Acceptance criteria

- Random strategy per spec; both backends registered and runnable;
  reproducibility under explicit seed; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_10 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
