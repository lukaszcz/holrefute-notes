# TASK_30 — MF parity 8 (Frac 4): ExpectNone rat corpus + default decision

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

TASK_29 (full frac pipeline).

## Objective

M5-D11's gate: the ExpectNone corpus over true `rat` theorems
(equality shapes included) that pins the normalization-faithfulness
argument, and the gated decision — registration flips default-on
**iff** the corpus is green, else ships opt-in. Either outcome is
recorded in PLAN.

## Steps

1. Read PLAN_M5 M5-D11, §7.4 item 5, §11.4 (Frac bullet), §13.4,
   §14 (Frac-unsoundness risk).
2. Build the ExpectNone corpus: a suite of true `rat` theorems
   from `ratTheory` (arithmetic identities, order facts, and —
   critically — equality shapes, where a non-1-1 atom encoding
   would fabricate counterexamples). Solver-gated (Kodkodi), at
   the level the other ExpectNone soundness corpora run.
3. Run it. Green → flip the `rat` registration default-on and pin
   the flip; not green → keep opt-in, pin that, and file the
   failures.
4. Record the outcome (either way) in `.agent-files/PLAN.md`'s M5
   section — one short dated line, per M5-D11.
5. `real` stays deferred: add the README note ("real via Frac
   deferred; certification of real literals is a real blocker" —
   m5-mf-parity §4.5 Q3) if not already present.

## Out of scope

Any `real` support; corpus expansion beyond rat.

## Acceptance criteria

- Corpus in the selftest at the standard solver-gated level; the
  default-on/opt-in decision executed per its outcome and recorded
  in PLAN.md; README note in place.
- `Holmake` + selftest green (with and without Kodkodi configured);
  h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D11, §7.4, §11.4, §13.4, §14.
- `.agent-files/research/m5-mf-parity.md` §4.5.
- `src/HolRefute/selftest.sml` (existing ExpectNone corpus
  patterns), `src/rational/ratScript.sml` (theorem inventory).
