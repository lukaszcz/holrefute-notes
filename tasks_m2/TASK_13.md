# TASK_13 — Integration, full build, M2 exit checklist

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
below are. (This task is the exception that comes closest: it walks
the M2 exit checklist — but its criteria are still only the items
listed below, not future milestones.)

## Dependencies

- TASK_10 (cv regressions).
- TASK_12 (conformance matrix).

## Objective

PLAN_M2.md §13 step 7 (remainder) + §14: documentation, full-tree
build, style sweep, and the M2 exit checklist walked item by item.

## Specification

1. **README/docs**: update `src/HolRefute/README` (or the in-tree doc
   the M1 tasks established) for the three substrates, `Auto`, seeds,
   and the no-leak guarantee. Do NOT cite `.agent-files/` paths in
   committed docs — fold any needed plan substance inline.
2. **Build hygiene** (§12): confirm Poly-only gating
   (`parallel_builds/core` `ifdef POLY`) still correct with the new
   files; non-Poly builds unaffected (Moscow ML must simply skip the
   directory as before); `theory_tests/` gating correct.
3. **Full build**: `bin/build -t --seq=tools/sequences/upto-parallel`
   green from clean-enough state; run the HolRefute selftest at
   `HOLSELFTESTLEVEL=2` explicitly.
4. **Style sweep**: `tools/h4pedant` clean across `src/HolRefute/`
   and the cv_memLib diff.
5. **Exit checklist** (§14) — verify and record each item:
   - conformance suite green at level 2 (outcomes + bindings agree;
     exactly the declared inapplicability sets diverge; `ExpectCex`
     certified; soundness corpus clean on all substrates);
   - stream conformance green for the seed/type matrix;
   - native throughput ≥10⁵ tests/sec on the list/nat benchmark
     (record the measured number for the PR description);
   - export-cleanliness `theory_tests` green;
   - `substrate := Cv/NativeSML` affects both backends; Auto
     selection visible at trace ≥ 2 and in the `substrate` field;
   - no oracle tags anywhere; certification the only path to
     `Genuine`.
6. **Fix-ups**: anything the full build or checklist surfaces; keep
   fixes minimal and within M2 scope (defer genuine scope changes to
   the owner via the progress notes rather than deciding silently).

## Verification

The full build and the checklist ARE the verification. Record
benchmark numbers (native tests/sec; cv relative order of magnitude)
in the completion log line and/or a PR-description draft note.

## Acceptance criteria

- Every §14 item verified and explicitly recorded (a short checklist
  transcription in the task's completion notes is fine); full build
  green; h4pedant clean; docs updated without `.agent-files`
  references.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_13 done, refresh
the statuses ("None — M2 complete" if so), and append exactly ONE line
to the completion log.
