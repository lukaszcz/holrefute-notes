# TASK_09 — cv substrate: loop synthesis, evaluation, seam wiring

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

- TASK_08 (bracket + generator synthesis).

## Objective

PLAN_M2.md §9.2 items 2-4: compile the plan IR to a fuel-bounded HOL
loop (M2-D2 hybrid whole-loop), execute it through
`cv_computeLib.cv_compute`, and register the cv substrate in the seam.

## Specification

1. **Loop synthesis** (§9.2 item 2), inside the TASK_08 bracket,
   lazily per card (minor decision 16 — first schedule entry at a
   card triggers that card's synthesis + translation):
   - exhaustive: per `Gen` node a recursive
     `find_<var> : τ list -> … -> res option` over `exh_τ size`;
     `Bind` → `LET`, `Split` → `case`, `Guard`/`Test` → `if`;
     innermost success returns `SOME (env tuple)`; a `skip : num`
     argument threads the ignore-count (minor decision 8 — sound for
     deterministic enumeration);
   - random: a fuel loop threading PRNG state, one candidate per fuel
     step, returning `INL final_state | INR env` so the stream
     resumes across chunks (post-hit state resume for ignored);
   - all primitive/fuel recursion — `cv_trans` must need no
     interaction.
2. **Property inlining** (§9.2 item 3): the plan's `Test`/`Guard`
   terms are inlined in the loop body; reachable constants translated
   by `cv_auto_trans`'s worklist. A nontrivial precondition anywhere
   (partial functions — `HD`, `EL`, …) ⇒ `Inapplicable
   ["cv: precondition for <const>"]` — cv never tests
   potential-counterexample territory, so cv candidates always carry
   `genuine = true`.
3. **Execution** (§9.2 item 4): build a curried evaluator
   `cv_computeLib.cv_compute (cv_eqs_for loop_tm)` ONCE per card,
   reuse across chunks (verified ≈0 ms build and per call,
   m2-claim-verification §A4/§A5); one evaluation per `run` call with
   fuel = `draws`; decode the small result cv-literal
   (`NONE`/`SOME env` in `to_τ <cv literal>` form) via one EVAL of
   the decoder application; chunk runs under the backend's
   `Timeout.apply` (`Thm.compute` interruptibility verified §A11);
   a lost chunk costs `draws` tests.
4. **Seam wiring**: substrate `"cv"`, priority 20, registered;
   `substrate := Cv` works for BOTH backends; driver random chunk
   size for cv = 1024 (§5.2 step 3); counterexample `substrate` field
   reports `"cv"`. Certification re-checks hits with EVAL as always.
5. **Racing discipline** (§9.3 end): gensym'd names make concurrent
   collisions impossible; the bracket's masked cleanup (TASK_08)
   protects theory mutation from `ParList.get_some` interrupt-kills.

## Verification

Selftest (cv-heavy parts at `HOLSELFTESTLEVEL ≥ 2`, smoke at 1),
under `sequential := true` AND a racing section:

- `substrate := Cv` finds and certifies counterexamples on a slice of
  the M1 corpus (list property, datatype property, table-type and
  synthesized-type goals), exhaustive and random (seeds {1,2,3});
  outcomes + bindings match the compute substrate exactly;
- random stream resumes correctly across chunks (a cex beyond the
  first chunk is found and matches compute's candidate index);
- partial-function goal ⇒ `Inapplicable` with the precondition
  reason; theory diff empty after every call, including failures.

## Acceptance criteria

- cv substrate fully operational through the seam for both
  strategies; zero theory footprint on all exercised paths;
  corpus-slice agreement with compute; selftest + `Holmake` green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_09 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
