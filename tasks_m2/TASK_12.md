# TASK_12 — Full conformance matrix + stream conformance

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

- TASK_11 (all substrates + Auto in place).

## Objective

PLAN_M2.md §11.1-§11.3 in full — the M2 acceptance core: the
substrate conformance suite, the stream conformance test, and the
differential-soundness runs.

## Specification

1. **Conformance driver** (§11.1):
   `conform : {name, cfg, tm, inapplicable} -> unit` runs the same
   problem on `[Compute, Cv, NativeSML]` × {exhaustive,
   random × seeds {1,2,3}} and asserts:
   - identical `outcome` constructors; for `Counterexample`,
     identical `bindings` up to aconv (exact, not statistical —
     deterministic strategies + unified streams);
   - declared inapplicability is the ONLY tolerated divergence: each
     case carries the set of substrates expected `Inapplicable`
     (e.g. cv on partial-function goals, native/cv on
     custom-generator cases) and the driver asserts EXACTLY that set
     diverges, with the expected reason prefix.
2. **Corpus**: the M1 corpus re-used (already plain functions over
   `Refute.refute`, parameterizable via `upd_substrate`), plus
   M2-specific cases: HO goals (`MAP`/`FILTER` properties —
   native-only vs cv-specialization), word-heavy goals, record goals,
   a deep-datatype goal (rose tree). Gated at `HOLSELFTESTLEVEL ≥ 2`
   (cv latency), with a smoke slice at level 1.
3. **Stream conformance** (§11.2, M2-D4 pinned): using each
   substrate's selftest-only candidate-dump hook (first N candidates
   as terms for a given (plan, seed, size)), assert list equality
   across the three substrates for seeds {1,2,3} over the type zoo:
   num, int, char, word8, num list, a record, a rose tree, a function
   type with enumerable domain. This catches consumption-discipline
   drift the outcome-level suite can miss. (The compute hook exists
   since TASK_02; add native/cv dump modes here if TASK_04/09 did not
   already provide them.)
4. **Differential soundness** (§11.3): the `ExpectNone` soundness
   corpus runs on all three substrates — any counterexample fails the
   build; every `ExpectCex` conformance case asserts `cert = SOME _`
   (certification remains the only path to `Genuine`).

## Verification

- `./selftest.exe` green at `HOLSELFTESTLEVEL=2` (full matrix) AND at
  the default level (smoke slice only — check the gating actually
  skips the heavy parts);
- deliberately break agreement once during development (e.g. perturb
  a seed on one substrate) to confirm the driver fails loudly, then
  restore.

## Acceptance criteria

- Conformance suite green: all three substrates agree
  (outcomes + bindings) on the corpus, exactly the declared
  inapplicability sets diverge; stream dumps identical across
  substrates for the seed/type matrix; soundness corpus clean on all
  substrates; all `ExpectCex` certified. `Holmake` green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_12 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
