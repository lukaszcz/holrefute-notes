# TASK_01 — Front-end preprocess split (M3-D1)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline (a faithful port of Isabelle's Nitpick under
`specialize=false, box=false, binary_ints=false`), plus a front-end
restructure that lets a non-executable-goal backend participate.
M3 exit criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo
corpus (certified Genuine where executable); JVM-free suites green
without Kodkodi; QC behavior byte-identical to M2 when Kodkodi is
absent; zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

Nothing (first task).

## Objective

Implement the M3-D1 orchestration seam in `Refute_Core.sml`
(PLAN_M3 §5.1): split `preprocess` into a shared backend-agnostic
pass and a per-instance QC pass carried as data, so a future MF
backend can consume the pre-normalization goal while QC backends
keep their executability gate.

## Steps

1. Read PLAN_M3 §2 (row M3-D1), §5.1, §13.4, and
   `.agent-files/research/m3-integration-state.md` (§2, §10).
2. Refactor `Refute_Core.preprocess`:
   - shared pass: assumption folding (`no_assms`,
     `original = list_mk_imp (assumptions, goal)`) +
     monomorphization over rf types, applied to `original` and evals;
   - QC pass per instance: `normalize` + `expand_quantifiers`
     producing the QC `goal`, and the executability verdict as data
     (`qc_gate : string list option`, `NONE` = executable; keep the
     exact reason strings — selftests assert them).
3. Extend the `instance` record to
   `{original, goal, qc_gate, evals, card, size_matters}` per §5.1.
4. Add `requires : requirement` (`ExecutableGoal | AnyGoal`) to the
   backend record; declare all existing QC backends `ExecutableGoal`.
5. Rework `refute_problem`: compute instances unconditionally;
   filter selected backends by `requires` against the gate.
   `NotExecutable` no longer short-circuits — it only excludes QC
   backends. Gate reasons log at trace ≥ 2 and merge into the final
   `Unknown` when nothing else answers, so a QC-only configuration
   reproduces today's messages exactly.
6. Update `Refute.sig`/`Refute.sml` for any signature fallout.
7. Add selftest cases pinning: gate-excluded-QC reason merging, and
   an `AnyGoal` stub backend receiving instances for a
   non-executable goal (§13.4 subset relevant to D1).

## Out of scope

Race semantics (M3-D2) and expectation refinement (M3-D6) — TASK_02.
Any MF code. The `mf` config sub-record — TASK_03.

## Acceptance criteria

- The full existing QC selftest corpus passes unchanged (same
  verdicts, same reason strings).
- New gate/stub selftest cases pass.
- `Holmake` in `src/HolRefute` succeeds; selftest runs clean
  (`Holmake selftest.exe && ./selftest.exe`).
- No TABs, no trailing whitespace, < 80 columns (h4pedant-clean).

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §§1–2, 5.1, 13.4 (skim the rest).
- `.agent-files/research/m3-integration-state.md`.
- `src/HolRefute/Refute_Core.sml`, `Refute.sig`, `Refute.sml`.
- Relevant sections of `src/HolRefute/selftest.sml` (search for the
  executability-gate and reason-string tests; do not read all 3.3k
  lines up front).
