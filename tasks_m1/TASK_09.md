# TASK_09 — Interpreter, exhaustive strategy, schedule, substrate seam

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

- TASK_06 (enumerate/cardinality/custom gens), TASK_07 (preprocessed
  instances), TASK_08 (plan IR + compiler).

## Objective

In `src/HolRefute/Refute_QC.sml`: the compute-substrate plan
interpreter, the exhaustive strategy, the (card, size) schedule, the
frozen substrate seam, and registration of backend `"exhaustive"`.
This is the largest task; the random strategy is deliberately split
out (TASK_10).

## Specification

- **Interpreter** (§6.5 semantics table — implement it exactly,
  including the `genuine` flag): "EVAL" =
  `computeLib.CBV_CONV (computeLib.the_compset())` on the
  env-instantiated term; "stuck" = RHS not of expected shape or
  conversion raised. Stuck `Guard`/`Bind`/`Test` follow Isabelle
  (`genuine := false` paths, `genuine_only` pruning); stuck `Split`
  scrutinee prunes + increments `match_failures` (§3.8 deviation).
  Candidates are `(env, genuine)`. Until TASK_11 lands, wrap
  candidates as `Potential` counterexamples with `cert = NONE`
  (TASK_11 replaces this with certification; leave a clear seam,
  e.g. a `certify` function hook defaulting to identity).
- **Substrate seam** (§6.7, frozen now): `compiled_test`,
  `run_result` (`CexFound`/`Exhausted {complete}`/`GaveUp`),
  `substrate` record; register the single `compute` substrate;
  `Auto` resolves to it; `applicable` = the §6.6 executability check.
- **Exhaustive strategy** (§6.7): CPS enumeration
  `exh : genspec -> int -> (term -> verdict) -> verdict`;
  `GenDatatype`: budget 0 yields nothing; else per constructor in
  TypeBase order, args left-to-right, EVERY arg at budget `i − 1`
  (§3.3 size convention, uniform — including pairs/records);
  `GenNum Num` enumerates `0..size`, `Int` `−size..size`, words
  `0..min(size, 2ⁿ−1)`; `check_all`: a `Gen` at an enumerable type
  iterates the complete list independent of size; `GenFun`:
  enumerable `a→b` → complete graph list, else the `exhaustive_fun'`
  port (`.agent-files/source/Quickcheck_Exhaustive.thy:236-254`) —
  constant functions then up to `size` UPDATE layers; `GenCustom`
  uses the user `enumerate` override. Size loop `1..qc.size`, plan
  interpreted fresh per size.
- **Schedule** (§6.8 tail): if some free variable's type is not
  check_all-enumerable (`size_matters`), test
  `(card ∈ 1..n) × (size ∈ 1..qc.size)` sorted ascending by
  `card + size` (stable, lower card first); else each card once at
  nominal size. Sequential first-hit over the schedule; per-entry
  results feed `stats` (tests, match_failures, size, card, msec).
- **Decisiveness**: `Exhausted {complete = true}` only when every
  `Gen` was check_all AND no stuck-node prune/potential-skip occurred;
  feeds `NoCounterexample` (§6.1 note). Otherwise budget exhaustion ⇒
  `Unknown ["search space not exhausted"]`.
- **Registration**: backend `"exhaustive"`, weight 20 (§3.5), via
  Refute_Core's `register_backend` at module load; honors
  `max_counterexamples` (keep searching after a hit if > 1).

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section driving the backend directly (no orchestration):
  refute `REVERSE xs = xs` (`:num list`) — cex found, bindings EVAL to
  a genuinely non-palindromic list; a `check_all`-decidable true bool
  goal → `Exhausted {complete = true}`; a stuck-scrutinee case (goal
  using a partial function under a `case`) bumps `match_failures`;
  premise pruning works: a guarded goal that the naive plan cannot
  crack inside the budget is refuted with the smart plan (compare
  both `smart_quantifier` settings); function-variable goal produces
  an UPDATE-chain witness.

## Acceptance criteria

- Interpreter matches the §6.5 table; exhaustive strategy + schedule
  + seam per spec; backend registered; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_09 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
