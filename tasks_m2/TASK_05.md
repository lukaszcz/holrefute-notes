# TASK_05 — Native substrate harness (Refute_EvalSML)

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

- TASK_04 (`extract_tests` complete).

## Objective

PLAN_M2.md §13 step 4: the native substrate proper (§8) — hooks,
compile/install protocol, deadline, seam wiring, compute-vs-native
conformance smoke, benchmark report.

## Specification

1. **Hooks in `Refute_EvalSML`** (§7.4/§8): typed hook refs for the
   installed dispatch closure, the deadline, and the ignored-filter
   callback (`continue?`-style — on a hit the generated code
   reconstructs the env and consults the filter, resuming the search
   in place; minor decision 8).
2. **Compile/install protocol** (minor decision 6, verified in
   m2-claim-verification §B1): ONE `PolyML.compiler` compilation per
   goal-set (quse-string loop), gensym-named structure, final
   declaration installs the closure into the hook ref; chatter
   silenced via `CPOutStream (fn _ => ())`; errors captured via
   `CPErrorMessageProc` — JOIN ALL chunks (the first prettyPrint
   chunk can be blank framing) into `Inapplicable
   ["native: internal: …"]` (a compile error on generated code is a
   Refute bug, reported at trace ≥ 2, never a crash). Bounded
   shadowing leak per goal-set: accepted, documented in a comment.
3. **`compile cfg strat plans`** (§8): `extract_tests` (⇒
   `Inapplicable` on `NotExtractable`); compile+install; wrap as
   `compiled_test`: `run` sets the deadline hook from the backend's
   remaining budget, the ignored-filter, per-strategy state (PRNG ref
   for `Random` so successive `run` calls continue the stream);
   result conversion — `NONE` ⇒ `Exhausted {complete}`,
   `SOME (thunks, genuine)` ⇒ force ⇒ `CexFound {env, genuine}`,
   deadline ⇒ `GaveUp "deadline"`; `last_stats` gets
   `tests`/`match_failures` from generated counters.
4. **Deadline** (minor decision 7): `Timeout.apply` is the primary
   mechanism (verified: Poly/ML interrupts land on loop back-edges);
   the generated loop ALSO checks a deadline hook every 2¹²
   candidates as belt-and-braces. No `Thread.kill`.
5. **Seam registration**: substrate `"native"`, priority 10, via
   `register_substrate`. Counterexample `substrate` field reports
   `"native"`. Certification re-checks every hit with EVAL (unchanged
   M1 flow) — the extractor stays untrusted.
6. **Conformance smoke** (subset of §11.1, full matrix is TASK_12):
   run a slice of the M1 corpus with `substrate := NativeSML` on both
   strategies; assert outcome + bindings agreement with compute
   (exact, seeds {1,2,3}); custom-generator cases assert
   `Inapplicable` with the expected reason prefix.
7. **Benchmark report** (§11.5, minor decision 14): a level-2
   selftest section timing the native substrate on the classic
   list/nat corpus, PRINTING tests/sec — report only, no asserted
   rate. (Measured reference: 17-41 M tests/sec,
   m2-claim-verification §B2.)

## Verification

- `Holmake` + `./selftest.exe` green at `HOLSELFTESTLEVEL=2`
  (conformance smoke + benchmark section included).
- Timeout smoke: a deliberately huge native search returns `GaveUp`/
  `Unknown` within the deadline, session healthy afterwards.

## Acceptance criteria

- Native substrate registered and selectable via
  `substrate := NativeSML` for BOTH backends; compile errors surface
  as reasons, never exceptions; conformance smoke green; benchmark
  line printed; observed dev-machine throughput ≥10⁵ tests/sec
  (record the number in the PROGRESS log line).
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_05 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
