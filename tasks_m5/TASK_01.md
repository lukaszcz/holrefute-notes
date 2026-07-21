# TASK_01 — Bounded-quantifier lemmas in refuteTheory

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

Nothing (first task of M5).

## Objective

Prove the bounded-quantifier equivalence lemmas in
`refuteScript.sml` (M5-D8, PLAN_M5 §3 "Bounded-num / λ gate", §6):
the exact quantifier-form equalities that the TASK_02 rewrite pass
will use, executable via EVAL.

## Steps

1. Read PLAN_M5 §3 (Bounded-num / λ gate), §6, §11.3;
   `research/m5-frontend-polish.md` §4.3–4.4.
2. New part in `refuteScript.sml` covering the five-row pattern
   table, each with its ∃ dual:
   - `(∀n. n < e ⇒ P n) ⇔ EVERY P (COUNT_LIST e)`
   - `≤` form (bound `e + 1`)
   - `n IN count e` form
   - `MEM x l` form (any element type) over the list term itself
   - `∃` duals via `EXISTS`.
   Prove from `EVERY_MEM`/`EXISTS_MEM` + `MEM_COUNT_LIST`
   (rich_listScript.sml:3579); `COUNT_LIST_compute` (:4641) makes
   them executable. Exact statement shapes are ours — do not depend
   on upstream forms.
3. Name the lemmas so TASK_02 can add them to the
   `normal_rewrites` pass without restating them.
4. Selftest: statement-shape pins for each lemma (so upstream
   drift is caught by us, not by the rewrite pass silently failing)
   and EVAL executability checks on closed instances.

## Out of scope

The preprocess rewrite pass, recognizers, and the λ-clause
relaxation (TASK_02); the corpus sweep (TASK_03).

## Acceptance criteria

- All pattern-table lemmas (∀ and ∃ forms) proved and exported from
  `refuteTheory`.
- Selftest pins the statement shapes; EVAL reduces a closed
  instance of each form.
- `Holmake` in `src/HolRefute` green; selftest green; h4pedant
  clean (no tabs/trailing whitespace, < 80 cols).

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Bounded-num / λ gate), §6, §11.3.
- `.agent-files/research/m5-frontend-polish.md` §4.3–4.4.
- `src/list/src/rich_listScript.sml` (EVERY_MEM/EXISTS_MEM,
  MEM_COUNT_LIST :3579, COUNT_LIST_compute :4641 — verify lines).
- `src/HolRefute/refuteScript.sml` (existing part structure).
