# TASK_07 — Build-time cv theory (refute_cvScript.sml) + build wiring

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
evidence in `.agent-files/research/m2-*.md` (cv mechanics:
`m2-cv-substrate.md`).

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- TASK_02 (the LCG exists in `refuteTheory`).

## Objective

PLAN_M2.md §9.1 + §12: the new theory `refute_cv` — build-time
`cv_trans` of the LCG and pre-translated generators for the common
monomorphic type table (M2-D2) — plus the Holmakefile/heap wiring that
brings cv_compute into `src/HolRefute`.

## Specification

1. **Build wiring** (§12): Holmakefile `INCLUDES` +=
   `$(HOLDIR)/src/num/theories/cv_compute` and
   `.../cv_compute/automation`; `refuteheap` gains `cv_transLib` and
   `cv_stdTheory` ancestry. Note: `cv_compute/automation` is in NO
   build sequence — the INCLUDES line is what triggers its on-demand
   build (first build ~41 s; verified §12). `refute_cvScript.sml`
   builds in-directory. `refuteTheory` itself must NOT grow cv
   parents (§4 deviation note: the separate theory keeps the base
   light; only `Refute_EvalCv` loads it).
2. **Theory `refute_cv`** (parents: `refute`, `cv_std`):
   - `cv_trans` of `rand_next`/`rand_below` (the `new_definition`
     path — no termination or precondition obligations expected;
     verified m2-claim-verification §A7);
   - per table type τ, define AND translate two functions following
     §6's discipline (rnd) and the M1 enumeration order (exh):
     `exh_τ : num -> τ list` (all values at size ≤ s; GenEnum types:
     complete list) and `rnd_τ : num -> num -> τ # num`
     (size → state → (value, state'));
   - table (M2-D2): `num`, `int`, `char`, `bool`, `rf1..rf6`,
     `string`, words at widths {8, 16, 32, 64}, and monomorphic
     `num list`, `num # num`, `num option`, `char list` (= string,
     shared);
   - recursive enumerators fuel-recursive (auto-terminating under
     `cv_trans`'s measure machinery).
3. **Naming**: theory-level definitions here are permanent build-time
   content (NOT runtime definitions — the leak invariant governs
   per-goal definitions, which are TASK_08/09 territory); still, keep
   names clearly namespaced (`refute_cv` prefix or similar).

## Verification

- Selftest additions (gate cv-heavy parts at `HOLSELFTESTLEVEL ≥ 2`
  if latency warrants): `cv_eval` of five `rand_below 1000` draws
  from seed 1 yields `[423; 509; 648; 382; 795]` — bitwise-identical
  to the `Refute_Eval` SML stream (§6.1 pin, third implementation);
  spot-check `exh_τ`/`rnd_τ` for a few table types against the
  compute substrate's enumeration order / random stream (EVAL or
  cv_eval vs the M1 interpreter order).
- `Holmake` in `src/HolRefute/` green from a state where
  cv automation was not previously built (verifies the on-demand
  INCLUDES recursion); directory-band check: plain `Holmake`
  suffices (no `--holstate`).

## Acceptance criteria

- Theory builds by plain `Holmake`; all table generators defined and
  translated; stream pin green on cv; base `refuteTheory` ancestry
  unchanged; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_07 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
