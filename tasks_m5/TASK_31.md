# TASK_31 — MF parity 9: mono `inv`/`O` coverage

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

TASK_30 (sequencing; closes the MF track).

## Objective

M5-D12 — coverage-only for the M4-promoted mono `inv`/`O` support:
four test layers, the soundness comment, and the stale-text fixes.
**No production code change.**

## Steps

1. Read PLAN_M5 M5-D12, §3 (inv/O extras 5.5 Q2/Q3), §7.5, §11.4;
   `research/m5-mf-parity.md` §5;
   `research/m5-implementation-state.md` §4 (the promotion landed
   in M4).
2. Four test layers: calculus-verdict units (mtype verdicts for
   `inv`/`O` occurrences); scope-fusion end-to-end; an ExpectNone
   soundness corpus over true `inv`/`O` theorems; certified-Genuine
   argument-order cases (goals falsifiable only if the curried
   argument adaptation is right).
3. Write the curried-adaptation soundness argument as a comment at
   `relation_mtype` (Refute_ModelFinder_Mono.sml:871-889), citing
   Blanchette & Krauss, JAR 2011. Note in the comment that `Id`
   stays unfolded (no nut builtin) — and add that note to the
   parity table (wherever the README/docs parity table lives).
4. Stale-text fixes: PLAN.md §4's M5 bullet "Revisit monotonicity
   handling …" re-worded to coverage-only (the promotion landed in
   M4); the corresponding README line if it exists.

## Out of scope

Any mono production code; `Id` promotion (explicitly rejected).

## Acceptance criteria

- Four layers green (solver-gated parts skip cleanly); comment +
  citation in place; PLAN/README wording fixed; diff shows zero
  production-code change in Mono beyond the comment.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D12, §3 (inv/O), §7.5, §11.4.
- `.agent-files/research/m5-mf-parity.md` §5,
  `m5-implementation-state.md` §4.
- `src/HolRefute/Refute_ModelFinder_Mono.sml` (:871-889),
  `.agent-files/PLAN.md` §4, `src/HolRefute/README`.
