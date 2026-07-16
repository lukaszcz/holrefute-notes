# TASK_11 — Auto substrate selection, reporting, trace polish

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

- TASK_05 (native substrate registered).
- TASK_09 (cv substrate registered).

## Objective

PLAN_M2.md §13 step 6: `Auto` selection over the registry (§10),
reporting, and the trace-level scheme (minor decision 15).

## Specification

1. **`Auto`** = try the registry in priority order (native 10 → cv 20
   → compute 30), first `Compiled` wins; every skipped substrate's
   `Inapplicable` reasons logged at trace ≥ 2. The compute substrate
   is total for gate-passing problems (its compile only fails on
   `NoGenerator`, which fails all substrates), so Auto always
   terminates with a substrate.
2. **Explicit selection**: `substrate := Cv/NativeSML/Compute`
   selects exactly that substrate for BOTH backends;
   `Inapplicable rs` ⇒ backend `Unknown` with the specific reasons
   (M1's generic `"requested substrate is unavailable"` upgraded).
3. **Config**: no new fields (`substrate` exists since M1; `seed` per
   §6; `use_subtype`/`allow_function_inversion`/`depth` stay
   reserved); `show_config` unchanged.
4. **Reporting** (§10): counterexample line gains the substrate —
   `Refute found a counterexample (backend: exhaustive, substrate:
   native, size 3, 0.4s)`; `Unknown` reasons include substrate
   inapplicability and `GaveUp` texts.
5. **Trace levels** (minor decision 15): 2 = substrate selection with
   Inapplicable reasons + per-schedule-entry timing; 3 = generated
   SML dump / synthesized HOL loop dump / plan dump; 4 =
   per-candidate tracing (compute substrate only).
6. **Public API**: `Refute.sig`/`Refute.sml` gain `register_substrate`
   re-export and a substrate report (§4 file map); `Refute_Core`
   registry re-export as needed.

## Verification

Selftest sections:

- Auto picks native on a native-friendly goal, falls through to cv or
  compute on goals where earlier substrates are `Inapplicable`
  (custom-generator case ⇒ compute; a HO-goal case per the corpus);
  the `substrate` field on the counterexample names the substrate
  that actually ran;
- explicit inapplicable substrate ⇒ `Unknown` with the expected
  reason prefix, for both backends;
- trace ≥ 2 output contains the skip reasons (capture via
  `Feedback`/trace redirection as the M1 selftest does).

## Acceptance criteria

- Auto + explicit selection per spec for both backends; reporting
  line format as specified; trace levels implemented; API exports in
  place; selftest + `Holmake` green at `HOLSELFTESTLEVEL=2`.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_11 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
