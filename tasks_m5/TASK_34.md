# TASK_34 — Text refresh + full M5 acceptance sweep

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick/Quickcheck-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends, M3 the Kodkod model-finder (MF) core, M4 full Nitpick
depth. M5 — specified in `.agent-files/PLAN_M5.md` — completes
parity: (1) native narrowing engines (plain + PNF) with
certification of hits; (2) smart generators — mode inference over
`Hol_reln`/Horn premises compiled to `Enum` plan nodes on all three
substrates; (3) bounded-num quantifier rewrites + the λ-gate
relaxation; (4) deferred MF parity (lbtree/path codatatypes, lazy DB
harvest, merge_type_vars, Frac/rat, inv/O coverage); (5) front-end
polish (`find_unused_assms`, `try_refute`, `certify`/`quiet`);
(6) documentation. Hard invariant (PLAN.md §0.1): Refute defines
nothing at runtime. M5 exit criteria are PLAN_M5 §13.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_33 (everything else landed).

## Objective

Close out M5: the remaining stale-text corrections and the full
milestone-standard gate sweep against PLAN_M5 §13, itemized (the
M4 precedent is `.agent-files/M4_ACCEPTANCE_SWEEP.md`).

## Steps

1. Read PLAN_M5 §1 (stale-text paragraph), §13 in full;
   `.agent-files/M4_ACCEPTANCE_SWEEP.md` (format precedent).
2. Text refresh: `src/HolRefute/README`'s deferral list
   (:157-169) updated for every landed item (and the recorded
   follow-ons from §1 stay listed as deferred: compute-hosted
   residual narrowing, full function flattening, HO/negative
   modes, `real` via Frac, offset intervals, eager harvest);
   PLAN.md §4's M5 bullet finalized; confirm the TASK_31/30 PLAN
   notes are in place; delete any interim comments referencing
   tasks by number from the source tree.
3. Gate sweep, itemized against §13.1–13.7 in
   `.agent-files/M5_ACCEPTANCE_SWEEP.md`: full selftest at
   `HOLSELFTESTLEVEL=2` (configured and no-Kodkodi runs),
   `tools/h4pedant` clean,
   `bin/build -t --seq=tools/sequences/upto-parallel` green
   (covers the upstream pathScript change), `theory_tests`
   export-cleanliness including the new cv enumerator coverage.
4. Any red gate: fix if small, otherwise stop and report — do not
   paper over.

## Out of scope

New features; anything a red gate reveals that needs a design
decision (report instead).

## Acceptance criteria

- `M5_ACCEPTANCE_SWEEP.md` present with every §13 bullet checked
  and evidence (test names/log lines) cited.
- README/PLAN text current; no interim task-number comments left
  in `src/`.
- All four standard gates green.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §1, §13.
- `.agent-files/M4_ACCEPTANCE_SWEEP.md` (format).
- `src/HolRefute/README` (:157-169), `.agent-files/PLAN.md` §4.
