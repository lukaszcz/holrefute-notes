# TASK_24 — MF parity 2: lbtree/path codatatype registration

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

TASK_23 (`path_case` exists upstream).

## Objective

`lbtree` and `path` join `builtin_codatatypes` (PLAN_M5 §7.1,
mf-parity 1.5 Q2/Q3), with the four llist-pattern test layers each
and the guard-order test for path's new TypeBase visibility.

## Steps

1. Read PLAN_M5 §7.1, §11.4 (lbtree/path bullet);
   `research/m5-mf-parity.md` §1.
2. Two rows in `builtin_codatatypes`
   (Refute_ModelFinder_HOL.sml:1973-1981), theory-availability-
   gated like the existing four: `lbtree` (`lbtree_case`, `Lf`/`Nd`
   — lbtreeScript.sml:162-164, 259) and `path` (`path_case`,
   `stopped_at`/`pcons`). `lbtree` gets **no** new TypeBase entry
   (not required; avoids reclassification churn). Bisim axioms are
   generated (HOL.sml:4012-4066) — no new theorems needed.
3. Guard-order re-verification: a dedicated selftest that the
   registration-clash guard order (`is_data_type`,
   HOL.sml:3069-3072; guards :2263, :2401) makes the codatatype
   builtin win over free-datatype misclassification for `path`
   (whose TypeBase entry is new).
4. Selftest: clone the four llist layers for each type —
   registration rejections, bisim goldens, ExpectNone soundness
   corpus, solver-gated acceptance (selftest.sml:416-519,
   2444-2516, 11382-11400, 14117 patterns).

## Out of scope

DB harvest (TASK_25); any further coalgebra upstream work.

## Acceptance criteria

- Both rows live and availability-gated; four test layers per type
  green (solver-gated parts skip cleanly without Kodkodi);
  guard-order test green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §7.1, §11.4.
- `.agent-files/research/m5-mf-parity.md` §1.
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (:1973-1981,
  :2263/:2401/:3069-3072 guards, :4012-4066 bisim).
- `src/HolRefute/selftest.sml` (the four llist-layer patterns at
  the cited lines).
