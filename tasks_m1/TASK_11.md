# TASK_11 — Certification (Refute_Cert) and the potential/retry flow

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

- TASK_09 (candidates from the interpreter; the `certify` seam).

## Objective

Implement `src/HolRefute/Refute_Cert.sml` (PLAN_M1.md §6.9) and wire
the genuine/potential/retry flow (§6.5 tail) into the strategies.

## Specification

Certification, input = ORIGINAL (pre-transformation, pre-expansion)
problem closure `∀x₁…xₙ. body`, candidate `env`, eval terms:
1. `EVAL ⌜body[env]⌝`. RHS `F` → proceed. RHS `T` → false positive of
   the pipeline: DISCARD the candidate (count in stats). Stuck →
   `Potential ["evaluation stuck on: <head const of stuck subterm>"]`.
2. Forward proof: `th1 = EQF_ELIM (EVAL ⌜body[env]⌝)`; assume the
   closure, `SPECL` the witnesses, `F` by `MP (NOT_ELIM th1)`,
   discharge: `⊢ ¬(∀x₁…xₙ. body)` via `NOT_INTRO o DISCH`. No oracle
   path, no `mk_oracle_thm`, anywhere (project decision D6). The
   resulting theorem must be Tag-clean.
3. Eval terms: `EVAL ⌜e[env]⌝` each; stuck evals display as `?`
   without affecting certainty.
4. Success ⇒ `{certainty = Genuine, cert = SOME thm, …}`.

Upgrade rule: a candidate with `genuine = false` still runs step 1;
if certification succeeds it becomes `Genuine` (deliberately stronger
than Isabelle — §6.9 last paragraph).

Retry flow (§6.5 tail — replace TASK_09's placeholder): with defaults
(`genuine_only = false`, `abort_potential = false`), a candidate that
certifies only as `Potential` is printed (trace ≥ 1) and the SAME
search continues with `genuine_only := true` from the current
position (`with_size`/`test_term_with_cardinality` retry semantics,
`.agent-files/source/quickcheck_common.ML:117-132, 191-206`).
`abort_potential` returns it immediately; `genuine_only` never
surfaces potentials.

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section: refuting `REVERSE xs = xs` yields `Genuine` with
  `cert = SOME th`, `th` proves the negated closure, and
  `Tag.isEmpty`-style check confirms no oracle tag (inspect
  `Thm.tag`); the `HD (MAP f xs) = f (HD xs)` case certifies to
  Genuine despite a stuck-HD path (the upgrade rule); an
  `hd`-style genuinely-stuck case stays `Potential` and — with
  defaults — the search continues genuine-only; `abort_potential`
  returns the potential immediately; `genuine_only` surfaces nothing
  on the potential-only case; a pipeline false positive is discarded
  (craft via a custom generator producing an out-of-spec value, or
  skip with a comment if not craftable — do not force it).

## Acceptance criteria

- Certification per §6.9 including the upgrade rule and discard gate;
  retry flow per §6.5; no oracles; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_11 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
