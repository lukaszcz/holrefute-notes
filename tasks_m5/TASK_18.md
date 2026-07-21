# TASK_18 — Narrowing 6: backend registration + hole display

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

TASK_17 (both engines), TASK_14 (lazy extraction), TASK_07 (seam).

## Objective

Make narrowing a live, racing backend (PLAN_M5 §4.1, §4.4, M5-D5):
registration at weight 40, scheduling reuse, `Pnf` construction,
and hole display. Interim labels: ground universal hits certify via
the existing EVAL path; partial and existential hits are
`Potential` until TASK_20/21 land their certifiers.

## Steps

1. Read PLAN_M5 §4.1, §4.4, M5-D5, §3 (Hole display D12);
   `research/m5-narrowing.md` §4;
   `research/m5-implementation-state.md` §2.4 (certainty ceilings).
2. Register the `"narrowing"` backend like
   `exhaustive_backend`/`random_backend` (Refute_QC.sml:466-481):
   weight 40 (between random 30 and kodkod 50), active by default
   (M5-D5 — documented deviation from Isabelle's inactive default).
   Feed the per-backend certainty ceiling (the M4 mechanism every
   new backend must feed).
3. The narrowing path bypasses the smart-quantifier compiler
   (parity): build `Pnf` directly from the instance via TASK_16's
   prenexing; dispatch through the native substrate; compute/cv
   keep answering `Inapplicable`.
4. Scheduling: reuse `strategy_run`'s loop (sizes, chunking,
   `record_candidate`, Refute_QC.sml:334-464) with size ↦ depth.
5. Hole display: holes become reserved `_`-named free variables
   through the M3-D5 naming module (the marker discipline the MF
   display already uses); extend the native reconstruction tables
   with the hole case. Markers block EVAL, so an accidentally
   unground hit degrades to `Potential` for free — pin this.
6. Tests: backend registered/races at 40 (`try_refute` ordering now
   20/30/40/50); a ground universal hit comes back Genuine + cert
   through the unchanged `record_candidate` path; a partial hit
   displays `_` holes and labels `Potential` (interim — TASK_20
   upgrades it); an existential hit labels `Potential` (interim —
   TASK_21 upgrades it); `allow_existentials` respected end-to-end.

## Out of scope

`finitize_functions` (TASK_19); `ground_and_certify` (TASK_20);
`certify_case_tree` (TASK_21); the full needle set (TASK_22).

## Acceptance criteria

- Narrowing races by default at weight 40 with a certainty
  ceiling; ground hits Genuine+cert; holes display as `_`;
  interim Potential labels pinned as interim (comment referencing
  TASK_20/21).
- `Holmake` + full selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §4.1, §4.4, M5-D5, §3 (hole display).
- `.agent-files/research/m5-narrowing.md` §4,
  `m5-implementation-state.md` §2.4.
- `src/HolRefute/Refute_QC.sml` (:334-464, :466-481),
  `Refute_EvalSML.sml` (reconstruction tables), the M3-D5 naming
  module (find via `Refute_Util`/naming grep).
