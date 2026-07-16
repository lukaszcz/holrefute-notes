# TASK_06 — cv_memLib stale-live-list fix (standalone upstream bugfix)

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
evidence in `.agent-files/research/m2-*.md` (**this task's exact
verified diff: `m2-claim-verification.md` §D**).

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- None (independent of the Refute code; own bisectable commit).

## Objective

PLAN_M2.md §9.3 prerequisite / §13 step 5 first commit: fix
`src/num/theories/cv_compute/automation/cv_memLib.sml` so deleted
theorems can never be served from the cv ThmSetData live lists. This
is an upstream bug regardless of Refute; without it, M2-D3's full
revert makes any datatype untranslatable for the rest of the session
(deleted-encoder theorems survive in `AncestryData`'s
`global_value_ref` — never pruned on `delete_const` — get reused, and
the next save dies with a kernel out-of-date error).

## Specification

Per PLAN_M2.md M2-D3 amendment / §9.3 and the verified diff in
m2-claim-verification §D:

1. `register_ThmSetData_list` (the registration for `cv_rep`,
   `cv_pre`, `cv_inline`, `cv_from_to`, cv_memLib.sml:60-73) gains a
   per-set `uptodate` predicate applied in the getter closure, so
   lookups filter stale entries at read time:
   `Theory.uptodate_thm` for thm-valued sets, `Theory.uptodate_thm o
   snd` for `cv_rep`'s `(term * thm)` pairs.
2. Do NOT touch `uptodate_delta` — verified insufficient (it gates
   only the persistent delta store, not the live ref), and
   `delete_binding` + `scrub` already prune the persistent store.
3. Match the exact verified form in m2-claim-verification §D; keep
   the change minimal (it should be upstreamable on its own).

## Verification

- `Holmake` in `src/num/theories/cv_compute/automation/` green;
  the cv automation selftests green (run the directory's selftest per
  its Holmakefile).
- A manual regression exercised from a scratch script or selftest
  extension: `cv_trans` a definition over a datatype (deriving
  `from_/to_` encoders), delete the created constants/bindings +
  `Theory.scrub()` (the `try_theory_extension` pattern,
  Theory.sml:1192-1207), then `cv_trans` the same shape again —
  succeeds with fresh re-derivation instead of dying out-of-date;
  repeat the cycle at least twice (stability).

## Acceptance criteria

- Fix in place in the verified form; cv automation selftests green;
  translate⇄revert⇄retranslate cycle stable; nothing else in
  cv_compute changed; committed as its own commit.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_06 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
