# TASK_23 — MF parity 1: `path_case` upstream (pathScript.sml)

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

TASK_22 (sequencing; opens the MF-parity track — PLAN_M5 §12
step 6). No HolRefute code dependency: this task touches upstream
`src/coalgebras/` only.

## Objective

M5-D9's upstream half: define `path_case` in
`src/coalgebras/pathScript.sml` with `[compute]` equations and
TypeBase registration — following the llist/ltree 2019-2023
modernization precedent (the omission is un-modernized 2002 code,
not a design decision).

## Steps

1. Read PLAN_M5 M5-D9, §7.1, §14 (upstream-change risk);
   `src/coalgebras/pathScript.sml` (:55-88 area — `stopped_at`/
   `pcons`, the rep pair); the llist modernization commits
   (2c8f26411, c7ac62ae2, 64ee5d998) as the pattern.
2. Define `path_case` via the rep pair, prove the two case
   equations from `stopped_at`/`pcons` constructor distinctness;
   mark equations `[compute]`.
3. TypeBase registration for `path` following the llist precedent
   (case constant, case equations — the same shape ltree/llist
   register).
4. Rebuild dependents:
   `bin/build -t --seq=tools/sequences/upto-parallel` (the standard
   gate covers the dependent rebuild). Check `src/coalgebras`'s own
   selftest, if any, stays green.
5. Do NOT touch `src/HolRefute` in this task (the registration
   rows are TASK_24) — keeps the upstream change bisectable.

## Out of scope

`builtin_codatatypes` rows, HolRefute selftests (TASK_24).

## Acceptance criteria

- `path_case` defined + `[compute]` + TypeBase-registered,
  llist-pattern-consistent; additive only (no existing theorem
  renamed/removed).
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  h4pedant clean on the touched file.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D9, §7.1.
- `src/coalgebras/pathScript.sml`, `llistScript.sml` /
  `ltreeScript.sml` (case-constant + TypeBase modernization
  pattern; `git show` the three cited commits if helpful).
