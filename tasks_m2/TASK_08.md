# TASK_08 — cv substrate: snapshot/revert bracket + generator synthesis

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
theory, on any path (success, exception, interrupt) — revert fully or
report `Inapplicable`, never leak. Keeping encoders is NOT a fallback
under any circumstances. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M2.md` (M2 — **read it before starting**); primary
evidence in `.agent-files/research/m2-*.md`.

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- TASK_06 (cv_memLib fix — without it, revert breaks retranslation).
- TASK_07 (`refute_cv` theory + cv build wiring).

## Objective

PLAN_M2.md §9.3 + §9.2 item 1: `Refute_EvalCv.sml` foundations — the
`with_clean_theory` bracket (M2-D3 full revert) and per-goal generator
synthesis. This is the ONE concurrency-sensitive region of M2; the
loop/evaluation layers are TASK_09.

## Specification

1. **`with_clean_theory : (unit -> 'a) -> 'a`** (§9.3):
   - before: record `Term.constants "-"`, `Type.types` likewise, and
     the current segment's binding names;
   - after — on normal return, ANY exception, and backend interrupt
     (racing loser-kill): `Theory.delete_const` every new constant,
     `delete_binding` every new binding, `Theory.scrub()` — exactly
     the kernel's `try_theory_extension` revert
     (Theory.sml:1192-1207), in a `Finally` discipline;
   - the cleanup is masked non-interruptible (`Thread_Attributes`
     uninterruptible section around the revert); the body must
     tolerate interruption anywhere;
   - any `HOL_ERR` from translation inside the bracket is caught and
     reported as `Inapplicable ["cv: <origin>"]` AFTER the revert
     runs.
2. **Hygiene** (minor decision 16): `cv_memLib.verbosity_level :=
   Silent` around all cv substrate work; every runtime definition
   gensym-named (`refute_cv_<n>_...`) so rebinding rules never
   trigger.
3. **Per-goal generator synthesis** (§9.2 item 1): for goal types not
   in the TASK_07 table, synthesize HOL definitions of the same
   `exh_τ`/`rnd_τ` shapes (M1 enumeration order; §6 discipline) and
   `cv_auto_trans` them, inside the bracket. Demand-derived
   `from_/to_` encoders are created inside the bracket and reverted
   too (~300 ms/datatype re-derivation accepted). Types outside the
   cv fragment (function types in data positions, `real`,
   custom/abstract generators) ⇒ `Inapplicable` with a cv-prefixed
   reason.
4. **Session synthesis cache** (§9.3): ML-level cache keyed by type
   retaining the derivation work products (synthesized definitions'
   quotations) so repeat calls skip re-synthesis; re-definition +
   re-translation per call is the accepted cost.
5. Expose the bracket and synthesis entry points for TASK_09; no
   substrate registration yet (the substrate cannot run without the
   loop layer).

## Verification

Selftest sections (gate cv-latency-heavy parts at
`HOLSELFTESTLEVEL ≥ 2`):

- bracket revert on success AND on a forced mid-body exception:
  constant/type/binding sets after = before (empty theory diff);
- synthesis for a sample user datatype (e.g. a small tree) inside the
  bracket: translation succeeds, values enumerate/draw in the same
  order as the compute substrate on a few probes, and after the
  bracket the theory diff is empty;
- repeatability: run the same synthesis twice in a row — second run
  re-derives cleanly (exercises the TASK_06 fix end-to-end), cache
  observably skips re-synthesis (e.g. via trace or a counter);
- out-of-fragment type ⇒ `Inapplicable`, theory diff empty.

## Acceptance criteria

- Bracket + synthesis per spec; zero theory footprint in every tested
  path; translate⇄revert cycle stable across repeated calls; selftest
  green; `Holmake` green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_08 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
