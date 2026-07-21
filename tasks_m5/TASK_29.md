# TASK_29 — MF parity 7 (Frac 3): model display + term-postprocessor registry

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

TASK_28 (frac models exist to display).

## Objective

PLAN_M5 §7.4 item 4: the model postprocessor turning Frac atoms
into `rat` numerals, and the **term-postprocessor registry** it
rides on (PLAN.md §3.4's ML-level session-only registry — it does
not exist at the tip; this task creates it).

## Steps

1. Read PLAN_M5 §7.4 item 4, §3 (Frac details 4.5 Q4);
   `research/m5-mf-parity.md` §4;
   `.agent-files/source/nitpick_model.ML` (term-postprocessor
   pattern).
2. Create the term-postprocessor registry: session-only ML state
   (type-indexed), consulted by the model reconstruction path in
   `Refute_ModelFinder_Model.sml`. Keep the interface minimal —
   register/lookup — matching the other session registries'
   conventions.
3. Frac postprocessor: Frac atoms → `rat` numerals via `rat_cons`
   `//` (ratScript.sml:279), registered for `rat` by the built-in
   registration list from TASK_28.
4. Tests (§11.4): reconstruction goldens — a rat counterexample
   displays as `//` numerals, pinned; a registry unit test
   (register/lookup/absence falls through to raw display).

## Out of scope

The ExpectNone corpus + default decision (TASK_30).

## Acceptance criteria

- Registry live (session-only, no runtime definitions); `//`
  display goldens green (solver-gated where a real model is
  needed).
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §7.4, §3 (Frac details).
- `.agent-files/research/m5-mf-parity.md` §4.
- `src/HolRefute/Refute_ModelFinder_Model.sml` (reconstruction
  path), `src/rational/ratScript.sml` (:279 `rat_cons`).
