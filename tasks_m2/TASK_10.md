# TASK_10 — cv regressions: export cleanliness, timeout, revert paths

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

- TASK_09 (cv substrate operational).

## Objective

PLAN_M2.md §11.4: the cv-specific regression suite — the tests that
ENFORCE the hard no-leak invariant (M2-D3) rather than trusting it.

## Specification

1. **`src/HolRefute/theory_tests/`** (new directory, §4/§12):
   - a script theory that calls `Refute.refute` with
     `substrate := Cv` on a datatype-bearing goal (encoders derived,
     loop synthesized) and exports;
   - a checker script that loads the exported theory and asserts —
     by DB inspection — no `refute_cv_`-named constants/theorems and
     no unexpected `from_/to_` constants exist: export cleanliness,
     zero residue in `.sig`/`.dat`;
   - own Holmakefile, entered from the main one under
     `HOLSELFTESTLEVEL ≥ 2` (HolSmt/cv_compute precedent — follow an
     existing gated-subdir pattern in-tree).
2. **Timeout smoke test** (§11.4): a deliberately huge cv chunk is
   interrupted by `Timeout.apply` within the deadline; the backend
   returns `Unknown`; the session stays healthy (a subsequent cv run
   succeeds) and the theory diff is empty.
3. **Revert-under-exception test**: synthesis made to fail mid-way
   (a non-translatable goal reached after some definitions land)
   leaves the theory diff empty and reports `Inapplicable`.
4. **Racing exercise** (§9.3 end): a selftest section running cv
   inside the racing orchestration (both backends live, cv selected
   explicitly) — no crashes, no leaked definitions, clean outcomes;
   plus the same under `sequential := true`.

## Verification

- `Holmake` in `src/HolRefute/` and in `theory_tests/` green with
  `HOLSELFTESTLEVEL=2`; `./selftest.exe` green; the checker script
  FAILS if seeded with a deliberately leaked constant (sanity-check
  the checker once during development — it must be able to fail).

## Acceptance criteria

- All four regression families implemented and green; export
  cleanliness demonstrated on a real exported theory; gating correct
  (level ≥ 2; level 0/1 builds unaffected).
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_10 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
