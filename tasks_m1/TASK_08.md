# TASK_08 — Plan IR and smart-quantifier plan compiler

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

- TASK_04 (config), TASK_05 (genspec availability check for `Bind`
  fallbacks), TASK_06 (`predicate_of` for abstract-generator guards).

## Objective

In `src/HolRefute/Refute_QC.sml`: the test-plan IR datatype (M1-D2)
and the smart-quantifier plan compiler — a unit-testable pure function
term → plan (PLAN_M1.md §6.5 "Plan compilation"). The interpreter is
TASK_09.

## Specification

- The `plan` datatype exactly as §6.5 (`Test`, `Gen`, `Bind` with
  optional fallback, `Split`, `Guard`, `Prune`).
- The compiler is the `mk_smart_test_term'` port
  (`.agent-files/source/exhaustive_generators.ML:260-315` — read it;
  §11 requires the pseudocode be kept comment-adjacent in the
  implementation). Input: preprocessed goal split by `strip_imp` into
  `(assms, concl)`. Follow the §6.5 pseudocode exactly:
  - `optimise_equality` handling of premises `l = r`: `try_eq` both
    orientations; free-variable case → `Bind` (fallback = `SOME (Gen …)`
    iff the variable's type has a genspec — probe `spec_of`, catching
    `NoGenerator`); fully-applied TypeBase-constructor case → `Split`
    with one branch and the argument equations pushed onto the premise
    list; else the `Guard` default.
  - `gen_all` wraps `Gen` nodes in `Term.free_vars_lr` order.
  - `smart_quantifier := false` ⇒ naive plan: `gen_all (all frees)
    (Test goal)` with premises folded into the tested term
    (Isabelle `mk_naive_test_term`).
  - Abstract-generator predicates (TASK_06 `predicate_of`): prepend
    `Guard ⌜P x⌝` immediately after each `Gen x` whose type has one.
- Provide a plan pretty-printer (used by trace level 3 "plan dump" and
  by selftest shape assertions).

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section asserting compiled plan SHAPES (constructor
  skeleton, not full terms) for: a premise `x = e` with `x` free
  (→ `Bind` with fallback); `lhs = C a b` with `C` a constructor
  (→ single-branch `Split`); a generic premise (→ `Guard`); the
  LPAR-18 examples per §11 — fmap-lookup shape
  (`m1 k = SOME v ⇒ …`) and a distinct/zip goal; the naive plan under
  `smart_quantifier := false`; guard insertion for an
  abstract-generator predicate.

## Acceptance criteria

- Compiler is a pure function matching the §6.5 pseudocode; shape
  assertions green; pseudocode kept as comments next to the code.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_08 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
