# TASK_07 — Preprocessing, monomorphization, executability check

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

- TASK_03 (rf types), TASK_04 (Refute_Core types/config),
  TASK_06 (`enumerate`/`cardinality`).

## Objective

In `src/HolRefute/Refute_Core.sml`: the per-problem preprocessing
pipeline (PLAN_M1.md §6.8 steps 1–5) and the executability check
(§6.6). Plan compilation (step 6) is TASK_08; the (card, size)
schedule consumer is TASK_09.

## Specification

Preprocessing (§6.8), producing a list of monomorphic instances:
1. Build `asms ⇒ goal` (respect `no_assms`); strip an outer `∀` prefix
   to frees. (§3.10: `refute tm` treats frees of `tm` as test
   variables — universal closure implicit.)
2. Normalization rewrites (Isabelle `preprocess` set, HOL4 names):
   `NOT_EXISTS_THM`, `NOT_FORALL_THM`, `AND_IMP_INTRO`, `FUN_EQ_THM`
   (extensionality on equations between function-typed terms),
   quantifier pulling (reversed miniscoping: `∃` out of premises to
   outer `∀`, `∀` out of conclusions) — a fixed small rewrite list
   with `Conv.TOP_DEPTH_CONV`; then re-strip `∀`.
3. **Finite quantifier expansion** (M1-D3): bottom-up conversion
   replacing `∀x:τ. P` / `∃x:τ. P` with iterated `∧`/`∨` over
   `enumerate τ` when defined. Remaining binders (incl. `SELECT`, set
   comprehensions with binders over infinite types) ⇒ goal marked
   non-executable with a reason.
4. **Monomorphization**: remaining tyvars — with `finite_types`: one
   instance per `rfᵢ`, `i = 1 .. finite_type_size` (clamped 1..6),
   ALL tyvars mapped to the same `rfᵢ`; without: one instance per
   `default_type` member (default `[``:num``]`, §3.2). Card index =
   1-based position.
5. Conclusion an equation with non-variable sides ⇒ add both sides as
   eval terms (`add_equation_eval_terms` parity).

Executability check (§6.6): collect all constants of goal+evals;
each must be a TypeBase constructor (`TypeBase.is_constructor`) or
have a nonempty transform list in
`computeLib.listItems (computeLib.the_compset())` (key `(name, thy)`;
`computeLib.unmapped` alone is NOT sufficient — constants can be
absent from the dict entirely). Failure ⇒
`Unknown ["not executable: <consts>"]` without running anything.
Constants introduced by quantifier expansion are checked after that
pass.

Expose a typed entry point (e.g.
`preprocess : config -> problem -> instances-or-Unknown`) that
TASK_08/09/12 consume; pick a result type that carries per-instance
goal + eval terms + card index and the "size_matters" facts needed by
the §6.8 schedule.

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section (term-level, no execution): `∀x:bool. P x` expands
  to a 2-way conjunction, `∃y:rf2. Q y` to a 2-way disjunction;
  `∀n:num. …` inside the body ⇒ non-executable with reason;
  `¬∃x. P` normalizes to `∀`-then-strip; a polymorphic goal at
  `finite_type_size := 3` yields 3 instances with all tyvars at the
  same `rfᵢ`; `finite_types := false` yields the `num` instance; an
  equational conclusion contributes 2 eval terms; a goal mentioning a
  constant with no compset entry (define one without `computeLib`
  registration) ⇒ `Unknown ["not executable: …"]`.

## Acceptance criteria

- Pipeline + executability behave per spec on the cases above; green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_07 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
