# TASK_20 — Narrowing 8: `ground_and_certify`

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

TASK_18 (holes exist in hits), TASK_15 (`total`).

## Objective

Upgrade partial (holed) narrowing hits from `Potential` to
certified `Genuine` (M5-D3 first half, PLAN_M5 §4.3): the
`ground_and_certify` entry point in `Refute_Cert`.

## Steps

1. Read PLAN_M5 M5-D3, §4.3; `research/m5-narrowing.md`
   (certification sections).
2. `Refute_Cert.ground_and_certify`: instantiate each hole with its
   minimal completion via TASK_15's `total` primitive, then run the
   existing EVAL certification on the grounded instance. Failure ⇒
   `Potential ["partial counterexample; grounding uncertifiable"]`
   (exact wording — soundness is never at risk, only label
   strength).
3. Wire into the narrowing candidate path (`record_candidate` side)
   for partial universal hits; respect the `certify` flag from
   TASK_04 (`certify := false` skips this too — Genuine,
   `cert = NONE`, uncertified marker).
4. Display note: the report still shows the holed (partial) value
   with `_` markers; the cert is over the grounded instance.
5. Tests: a partial hit becomes Genuine with a cert theorem; an
   uncertifiable grounding degrades with the pinned wording; the
   `certify := false` interaction; TASK_18's interim-Potential pin
   for partial hits is replaced (delete the interim comment).

## Out of scope

Existential (PNF) replay certification (TASK_21).

## Acceptance criteria

- Partial universal hits: Genuine + cert under defaults; pinned
  failure wording; certify-flag interaction green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D3/D4, §4.3.
- `.agent-files/research/m5-narrowing.md` (certification).
- `src/HolRefute/Refute_Cert.sml` (EVAL certification path),
  `Refute_QC.sml` (record_candidate), `Refute_Narrow.sml`
  (`total`, hit shapes).
