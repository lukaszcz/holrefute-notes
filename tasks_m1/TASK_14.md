# TASK_14 — Integration: full build, h4pedant, M1 exit checklist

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

This is the FINAL M1 task: its acceptance criteria are the M1 exit
criteria (PLAN_M1.md §10), verified against the integrated tree.

## Dependencies

- TASK_13 (everything landed).

## Objective

Validate the whole milestone against the full build and style gates;
fix whatever falls out. Expect mostly fix-up work, not new features.

## Specification

1. Full sanity build:
   `bin/build -t --seq=tools/sequences/upto-parallel` (this enters
   `src/parallel_builds/` and hence `src/HolRefute` on Poly; `-t`
   runs selftests). Budget for a long run; use a generous Bash
   timeout and background execution.
2. Style gate: run `tools/h4pedant` over all new/changed files
   (ParList + all of src/HolRefute + parallel_builds edit); fix tabs,
   trailing whitespace, ≥ 80-column lines.
3. Walk the §10 acceptance list explicitly and check each item:
   - Default-config `Refute.quickcheck` refutes every §8.1–8.2 case
     with `Genuine` + attached cert.
   - All selftest sections green at `HOLSELFTESTLEVEL=2`; soundness
     corpus produces zero counterexamples.
   - Build green; non-Poly builds unaffected (verify by inspection:
     the only non-Poly-visible edit is inside `ifdef POLY`).
   - No oracle tags anywhere: grep the sources for `mk_oracle_thm`
     (must be absent) and assert Tag-cleanliness of cert theorems in
     the selftest (should exist from TASK_11 — verify).
   - The substrate record type (§6.7) compiles with exactly one
     registered instance (the M2 insertion point).
4. Fix everything found; re-run until green. If a fix requires a
   design change (not a fix-up), STOP and record the issue in
   PROGRESS.md instead of improvising a redesign.
5. Leave the tree bisectable and commit-ready, but do NOT commit or
   create a PR — the owner does that.

## Verification

The §10 checklist above, executed and reported item by item.

## Acceptance criteria

- Every §10 item verified and reported with evidence (command +
  result); build and h4pedant clean; no uncommitted debris (scratch
  files removed).

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_14 done, refresh
statuses ("next unblocked task": none — M1 complete), and append
exactly ONE line to the completion log.
