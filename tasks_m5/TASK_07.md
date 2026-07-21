# TASK_07 — Seam widening: `qc_problem` + `Narrowing` (pure refactor)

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

TASK_06 (sequencing; no code dependency — PLAN_M5 §12 step 3).

## Objective

The M5-D1 problem-datatype widening, as a pure refactor kept
isolated for bisection: after this task everything compiles and all
existing tests are green with **zero** behavior change.

## Steps

1. Read PLAN_M5 M5-D1 and §4.1 (the exact signature is given
   there); `research/m5-narrowing.md` §4 (seam analysis).
2. `Refute_Eval.sig`/`.sml`: add
   `datatype quant = Forall | Exists`,
   `datatype qc_problem = Plans of plan list | Pnf of {prefix :
   (quant * term) list, body : term}`, extend
   `datatype strategy` with `Narrowing`, and change substrate
   `compile`'s third argument from a plan list to `qc_problem`.
3. Mechanically wrap every existing call site's plan list in
   `Plans`.
4. `Refute_EvalCompute.sml`/`Refute_EvalCv.sml`: match
   `Pnf _ => Inapplicable ["narrowing requires the native
   substrate"]`. `Refute_EvalSML.sml`: same `Inapplicable` for
   `Pnf` for now (the engine arrives in TASK_15–18). No substrate
   handles `Narrowing` specially yet; nothing produces `Pnf` or
   `Narrowing` yet — make match exhaustiveness explicit, not
   wildcard-swallowed.
5. Run the full selftest — it must be green with no pin changes
   (allowing only pins that literally enumerate the strategy or
   substrate signature, if any exist; note them).

## Out of scope

Backend registration, prenexing, `Enum` (TASK_10) — this task adds
no behavior.

## Acceptance criteria

- New seam types exactly per §4.1; all call sites wrapped;
  compute/cv/native answer `Inapplicable` on `Pnf`.
- Full selftest green with no behavioral pin changes; `Holmake`
  green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D1, §4.1.
- `.agent-files/research/m5-narrowing.md` §4.
- `src/HolRefute/Refute_Eval.sig`/`.sml`,
  `Refute_Eval{SML,Compute,Cv}.sml` (compile entry points),
  `Refute_QC.sml` (call sites, backend registry :466-481).
