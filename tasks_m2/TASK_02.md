# TASK_02 — Unified PRNG specification and rewrite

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

- TASK_01 (seam refactor; `Refute_Eval`/`Refute_EvalCompute` exist).

## Objective

PLAN_M2.md §13 step 2: the unified PRNG (M2-D4) — one normative LCG +
consumption discipline (§6), HOL spec + SML implementation, and the
compute random strategy rewritten over it. `Random.generator`
disappears from Refute entirely.

## Specification

1. **`refuteScript.sml` part 2**: define `rand_next`, `rand_out`,
   `rand_below` (and `rand_split` if the discipline needs it — §4 file
   map) as plain num arithmetic per §6.1 (64-bit MMIX LCG; `rand_below`
   returns `(value in [0,n), successor state)` via multiply-shift; the
   `n ≤ 2**32` precondition stated in a comment). Only `*`, `+`,
   `MOD`, `DIV` — keep the definitions cv-primitive-friendly (they are
   cv-translated in TASK_07). Theory ancestry must stay plain-Holmake
   buildable (no cv parents here).
2. **SML implementation** in `Refute_Eval.sml` on `IntInf.int` with
   the identical equations; exported for all substrates.
3. **Rewrite the random-value family** in `Refute_EvalCompute` to
   thread explicit `IntInf.int` state per the §6.2 normative
   discipline: draws in plan order, `Gen` nodes only; `GenDatatype` =
   one `rand_below (Σ weights)` constructor pick then argument draws
   left-to-right (weights/`beyond`/budget arithmetic unchanged from
   M1); `GenNum` mappings per §6.2(3); `GenFun` default first then
   points in the M1 eager-graph order; portableML `Random` leaves the
   seam.
4. **Custom-generator API migration** (minor decision 9): `random`
   spec becomes `int -> IntInf.int -> term * IntInf.int` (explicit
   PRNG state). No compatibility shim (registry is young). Update the
   `abstract_generator`/`GenCustom` plumbing and any selftest
   registrations.
5. **Session seed** (minor decision 10): module-level
   `IntInf.int ref` initialized to 42, advanced by each unseeded
   random run; `qc.seed = SOME s` starts a private stream at `s`.
6. **Stream-dump scaffolding** (selftest-only hook, §11.2): a mode
   dumping the first N generated candidates as terms for a given
   (plan, seed, size) — compute substrate only for now; the
   cross-substrate assertion arrives with the other substrates.
7. **Re-pin seeded selftest expectations once** — this task is the
   sanctioned expectation change (M2-D4).

## Verification

- Pin test in selftest: the SML `rand_below 1000` stream from seed 1
  yields `[423, 509, 648, 382, 795]` (verified reference,
  §6.1 / m2-claim-verification §A7), and EVAL of the HOL definitions
  produces the same values — HOL spec ≡ SML implementation.
- `Holmake` + `./selftest.exe` green at `HOLSELFTESTLEVEL=2` with the
  newly pinned expectations; determinism: two runs with the same seed
  give identical outcomes.

## Acceptance criteria

- LCG defined in `refuteTheory` and implemented identically in
  `Refute_Eval`; compute random strategy fully on the §6 discipline;
  no `Random.generator` anywhere under `src/HolRefute/`; custom-gen
  API migrated; session seed per spec; stream-dump hook present; pin
  test green; full selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_02 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
