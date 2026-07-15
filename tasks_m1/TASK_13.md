# TASK_13 — Full selftest corpus

## Context

This task is one step of milestone M1 of the **Refute** project: a HOL4
library `Refute` providing counterexample generation with feature parity
to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 delivers the QC backend (random + exhaustive strategies
with smart-quantifier premise pruning) on the computeLib/EVAL substrate,
plus framework, generator derivation, public API, support theory, build
wiring, and selftest. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M1.md` (M1 — **read it before starting**).

All work must be a step toward these goals, but the ultimate plan goals
are NOT acceptance criteria for this task — only the criteria below are.

## Dependencies

- TASK_12 (full public API; all previous functionality landed).

## Objective

Turn `src/HolRefute/selftest.sml` into the full §8 corpus: the
`expect`-driven driver plus corpus sections 1–10, with level gating.
Earlier tasks' unit-test sections stay (reorganize freely).

## Specification

Driver (§8): helper `tc {name, cfg, tm, expect}` = `tprint` + run
with `upd_expect expect cfg` and catch — expect mismatches raise, so
each case is one line. Global test config: `sequential := true`,
`qc.seed := SOME 1`, `timeout := 5.0`. Level gating: full corpus at
`HOLSELFTESTLEVEL ≥ 2` (read the env var directly — grep for the
`integer/testing` pattern); level 1 runs a smoke subset. Reminder
(§3.9): no `testutils.test`; use `tprint` + `require_msg` /
`check_result`, `diemode := Remember erc`, `exit_count0 erc`.

Corpus — implement ALL ten §8 sections as specified there (read §8 in
full; every `ExpectCex` case must also assert `cert = SOME _`):
1. Classics (REVERSE/ALL_DISTINCT/nub mutations, num and int
   arithmetic non-theorems).
2. Smart-quantifier effectiveness (SORTED-insert mutations, fmap
   `m1 k = SOME v ⇒ …` shape — must refute within default budget) +
   a `let`/`case` plan unit check on the compiled IR.
3. Genuine/potential (`HD`-analog potential-only; `HD (MAP f xs)`
   upgrade; `abort_potential` and `genuine_only` behavior).
4. Polymorphism (refuted at `rf1`; true-at-card-1/false-at-card-2
   goal exercising the card+size schedule; `finite_types := false`
   num fallback).
5. Function variables (`MAP f xs = MAP g xs ⇒ f = g` mutation; cex
   displays an UPDATE chain).
6. Finite quantifier expansion (`∀x:bool` / `∃y:rf2` in the body;
   `∀n:num` inside → ExpectUnknown).
7. HOL4-specific (record-type goal; 8-bit word goal
   `w2n (a + b) = w2n a + w2n b`; quotient-type goal →
   ExpectUnknown with the quotient message).
8. Soundness corpus (true theorems → ExpectNone; check_all-decidable
   bool/rf goals → NoCounterexample; ANY cex here fails the build).
9. Registries (abstract_generator over a sorted-list stand-in with
   characteristic predicate; a register_generator custom instance).
10. ParList: rerun a corpus slice with `sequential := false`,
    asserting outcome equality with the sequential run (this is also
    ParList's permanent regression coverage — include a couple of
    direct `get_some`/`get_first` semantic checks).

Per §11 (risks): if a corpus case is too slow under EVAL throughput,
shrink that case's per-case config (size/iterations), never the
defaults.

## Verification

- `bin/Holmake` in `src/HolRefute/` green;
  `HOLSELFTESTLEVEL=2 ./selftest.exe` exits 0 (all sections);
  plain `./selftest.exe` (level-1 smoke) exits 0 quickly.

## Acceptance criteria

- All ten sections implemented and green at level 2; every ExpectCex
  case asserts an attached cert; soundness corpus yields zero
  counterexamples; total level-2 runtime kept reasonable (minutes,
  not tens of minutes).
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_13 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
