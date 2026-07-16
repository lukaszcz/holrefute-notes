# TASK_04 — Refute_Extract: generator and plan compilation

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
evidence in `.agent-files/research/m2-*.md` (Isabelle codegen
mechanics: `m2-isabelle-qc-codegen.md`).

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- TASK_02 (unified PRNG — generated random draws follow §6).
- TASK_03 (type/constant extraction layers).

## Objective

Second half of PLAN_M2.md §13 step 3: generator compilation, plan
compilation, reconstruction thunks, and the term-building helpers —
completing `extract_tests` (§7.4).

## Specification

1. **Term helpers in `Refute_EvalSML`** (§7.4 last para): extend the
   TASK_03 stub with what generated code references for
   reconstruction: `con_term : int -> term list -> term` over an
   installed constructor vector, `num_term`, `int_term`, `char_term`,
   `string_term`, `word_term : int -> IntInf.int -> term`, `fun_term`
   building `UPDATE` chains. (Hook refs for the run protocol are
   TASK_05.)
2. **Generator compilation** (§7.4), per goal type from the same M1
   `genspec`:
   - exhaustive: CPS enumerators
     (`exh_ty : (ty * (unit -> term) -> result option) -> int ->
     result option`), constructor order and uniform `size − 1`
     argument budgets IDENTICAL to the M1 interpreter (conformance
     requires equal order, not just equal sets); enumerable types
     (`GenEnum`, enumerable words/chars, function graphs) iterate
     their complete value list and track check_all completeness
     exactly as M1 (feeds `Exhausted {complete}`);
   - random: seeded draws per the §6.2 discipline, weights/`beyond`/
     floors as generated arithmetic, PRNG shared from `Refute_Eval`;
   - both paired with `unit -> Term.term` reconstruction thunks built
     via the helpers, forced only on a hit (minor decision 4);
   - types with custom/abstract generators anywhere in their `Gen`
     closure ⇒ `NotExtractable ["custom generator registered for
     :ty"]` (minor decision 9: compute-only in M2).
3. **Plan compilation** (§7.4, minor decision 5): nested SML mirroring
   the M1 interpreter table — `Gen` → generator call (CPS body /
   draw + continuation); `Bind` → `let` wrapped in
   `handle Match/Stuck` running the fallback with `genuine = false`;
   `Split` → `case` with raising-scrutinee handler doing prune +
   `match_failures++`; `Guard`/`Test` → `if` with per-node handlers —
   each node's evaluation region wrapped individually.
4. **Structure layout** (§7.4): one structure per goal-set containing
   datatypes, `eq_ty`s, extracted constants, generators, and a
   per-card vector of test functions; the `entry` expression installs
   the dispatch closure (protocol details are TASK_05's; here emit
   the closure so it can be installed). `extract_tests cfg strat
   plans` returns `{source, entry}`; all `NotExtractable` reasons
   propagate verbatim.

## Verification

- Extend §11.3 unit tests: extract-compile-run whole plans for a few
  small goals (list property, datatype property, word property) via
  the selftest compile helper, exhaustive and random; assert hit/miss
  agreement with the compute substrate on the same plans, and that a
  forced thunk rebuilds exactly the witness term compute finds
  (aconv).
- Stream check: dump the first N random candidates from generated
  code (seed 1..3) and assert term-list equality with the TASK_02
  compute stream-dump — the consumption discipline is shared.
- `Holmake` + `./selftest.exe` green at `HOLSELFTESTLEVEL=2`.

## Acceptance criteria

- `extract_tests` complete for both strategies; thunks lazy;
  per-node partiality semantics as specified; generated-vs-compute
  stream and outcome checks green; full selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns (including
  inside generated-source string literals).

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_04 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
