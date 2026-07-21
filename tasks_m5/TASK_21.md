# TASK_21 — Narrowing 9: `certify_case_tree` (replay certification)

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

TASK_20 (grounding certifier), TASK_17 (PNF trees), TASK_01
(finite-enumeration lemmas).

## Objective

The beyond-Isabelle headline (M5-D3 second half, PLAN_M5 §4.3):
certify existential (PNF) narrowing hits by replaying the finite
refinement tree as a case-split + EVAL proof of `⊢ ¬instance`.
This is the hardest single piece of M5 (§14 first risk) — budget
accordingly.

## Steps

1. Read PLAN_M5 M5-D3, §4.3, §14 (risk paragraph — including the
   documented cut line); `research/m5-narrowing.md` (replay
   certification sections).
2. `Refute_Cert.certify_case_tree`: for each existential node over
   variable `y` of type τ refined to depth k, case-split via τ's
   nchotomy (TypeBase), recursing into subtrees; leaves close by
   EVAL. The depth bound is discharged by TASK_01's finite-
   enumeration lemmas (`EVERY`/`COUNT_LIST` shapes) — a
   depth-k-complete refinement of a finitely-branching type is a
   finite enumeration. Universal nodes contribute witness
   instantiations (`EXISTS`-chain); existential nodes contribute
   case splits. Output is an ordinary theorem — **no oracle**.
3. Failure at any step ⇒ `Potential` with the reason (soundness
   never at risk, only label strength).
4. Wire into the narrowing candidate path for PNF hits; respect
   `certify := false` (skip, Genuine, `cert = NONE`, marker).
5. Tests: an existential hit comes back Genuine with a replay cert
   theorem (checked by `Thm.hyp`/`Thm.concl` pins, no oracle tag);
   a forced replay failure degrades to Potential with reason;
   potential-flagged PNF results (stuck eval) never reach the
   replay path as genuine; TASK_18's interim-Potential pin for
   existential hits is replaced.
6. If, with evidence, full replay proves infeasible in budget: the
   shippable fallback is M5-D3's rejected-alternative
   (Potential-only existentials) — a documented cut line, not a
   redesign. Do NOT take it silently: record the evidence in the
   PROGRESS log and PLAN_M5, and leave the entry point stubbed
   with the failure path.

## Out of scope

The full ported needle set (TASK_22).

## Acceptance criteria

- Existential hits Genuine + ordinary-theorem cert under defaults
  (or the documented cut line explicitly taken and recorded);
  failure path pinned; certify-flag interaction green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D3, §4.3, §14.
- `.agent-files/research/m5-narrowing.md` (replay certification).
- `src/HolRefute/Refute_Cert.sml`, `Refute_Narrow.sml` (tree
  shapes from TASK_17), `refuteTheory` lemmas from TASK_01.
