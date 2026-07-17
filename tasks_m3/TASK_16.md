# TASK_16 — Refute_ModelFinder_Kodkod part 2: translation + e2e

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. M3 exit
criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo corpus
(certified Genuine where executable); JVM-free suites green without
Kodkodi; QC behavior byte-identical to M2 when Kodkodi is absent;
zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_15 (bounds/axioms half of Refute_ModelFinder_Kodkod).

## Environment

Prepared offline Kodkodi host per PLAN_M3 §0 — no network, install
nothing; run the §0 preflight before the gated tests.

## Objective

Complete `Refute_ModelFinder_Kodkod.sml`: `kodkod_formula_from_nut`
(`to_f`/`to_r` and friends), settings, problem assembly — and prove
it with the first end-to-end gated harness (hand-driven scope →
formula → Kodkodi → tuples), per PLAN_M3 §9, §15 step 7, minor
decision 30.

## Steps

1. Read the translation half of
   `.agent-files/source/nitpick_kodkod.ML`;
   `.agent-files/research/m3-kodkod-translation.md` Q5, Q6, Q8 and
   the M3-closure proof; PLAN_M3 §9, decisions 26 (Kodkod side), 30.
2. Port `kodkod_formula_from_nut`: `to_f`/`to_r`/`to_integer` etc.
   over all M3-reachable nut constructs, through the peephole smart
   constructors. Binary-relation special cases ported but only
   `Closure` reachable in M3 (decision 26).
3. `FINITE` on opt-rep sets is conservative **[deviation]**
   (decision 30): treat like `Cst Unknown` at bool for opt-rep
   arguments; exact-rep arguments translate as upstream. Cite in a
   comment.
4. Settings and problem assembly (per scope × unsound pair), the
   `TOO_LARGE` recovery ladder, arity/univ guards.
5. M4-only stubs cite the closure proof (PLAN_M3 §9 contract).
6. Gated end-to-end harness in selftest (§15 step 7): hand-drive a
   few small problems through scope → nut → choose_reps → formula +
   bounds → Kodkodi → parsed tuples, asserting SAT/UNSAT as
   expected. Suggested cases: a refutable list goal, an
   unsatisfiable datatype constraint, a nat arithmetic refutation.
   Use `max_threads = 1`; skip cleanly when not configured.
7. JVM-free translation tests: pinned FORL output for fixed
   nut/scope inputs.

## Out of scope

Model reconstruction (TASK_17); the driver loop (TASK_18).

## Acceptance criteria

- JVM-free translation goldens pass; gated end-to-end harness
  passes on the prepared host; both skip/degrade cleanly without
  Kodkodi.
- Full selftest green; `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_kodkod.ML` (translation half).
- `.agent-files/research/m3-kodkod-translation.md` (cited parts).
- `.agent-files/PLAN_M3.md` §0, §9, decisions 26, 30.
- Exports of `Refute_ModelFinder_Kodkod` (part 1), `Refute_ModelFinder_Nut`,
  `Refute_ModelFinder_Peephole`, `Refute_Forl`.
