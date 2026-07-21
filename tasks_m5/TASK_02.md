# TASK_02 — Bounded-num rewrite pass + λ-gate relaxation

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

TASK_01 (the lemmas).

## Objective

Wire the bounded-quantifier equivalence rewrite into preprocessing
and relax the λ clause of `has_unexpanded_binder` (M5-D8, PLAN_M5
§6): the dominant idiom `∀i. i < LENGTH l ⇒ P (EL i l)` becomes
testable.

## Steps

1. Read PLAN_M5 §3 (Bounded-num / λ gate), §6, §11.3;
   `research/m5-frontend-polish.md` §4.
2. Rewrite pass: TASK_01's lemmas join the `normal_rewrites` pass
   (Refute_Core.sml:690-696); it runs in `preprocess_forms`
   immediately after `normalize` (Refute_Core.sml:872-874 slot),
   before plan compilation — generation untouched, no lockstep
   obligation, certification still targets `#original`. Recognizers
   via `numSyntax.dest_less`/`dest_leq`,
   `pred_setSyntax.dest_in`/`dest_count`, `listSyntax.dest_mem`.
   No closedness condition: a stuck `COUNT_LIST e` at test time is
   the existing stuck-`Test`/`Guard` case.
3. λ relaxation: the clause at Refute_Core.sml:754-761 changes from
   "λ over non-enumerable type ⇒ unexpanded binder" to recursing
   into the λ body; ∀/∃/`select` binders keep their current
   treatment.
4. Tests (§11.3): the M1-D3 anchors stay green — in particular
   `q (∀n:num. n = 0) = Unknown` (selftest.sml:9738-9750); new
   Genuine pins for each pattern row including the dependent-bound
   idiom `∀i. i < LENGTH l ⇒ P (EL i l)`; a true bounded statement
   under `ExpectNone`; preprocess unit tests (`qc_gate = NONE` +
   exact rewritten `#goal`).

## Out of scope

The full level-2 corpus sweep and the whitelist fallback decision
(TASK_03).

## Acceptance criteria

- All §11.3 pattern rows pinned Genuine (∀ and ∃, dependent bound
  included); M1-D3 anchors unchanged and green.
- Preprocess unit tests pin `qc_gate = NONE` and the exact
  rewritten `#goal` for each row.
- `Holmake` + selftest in `src/HolRefute` green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Bounded-num / λ gate), §6, §11.3.
- `.agent-files/research/m5-frontend-polish.md` §4.
- `src/HolRefute/Refute_Core.sml` (:690-696 normal_rewrites,
  :754-761 λ clause, :872-874 preprocess slot — verify lines).
- `src/HolRefute/selftest.sml` (:9738-9750 anchor and M1-D3
  anchor neighborhood).
