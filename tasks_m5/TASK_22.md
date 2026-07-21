# TASK_22 — Narrowing 10: needle set + deviation pins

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

TASK_21 (all narrowing machinery in place).

## Objective

The narrowing regression harness (PLAN_M5 §11.1 in full): the
ported Isabelle needle set, the certification-invariant pins, and
the deviation pins. This closes the narrowing track against the
§13.1 exit bullets.

## Steps

1. Read PLAN_M5 §11.1, §13.1; the Isabelle narrowing examples
   (via `research/m5-narrowing.md`'s example inventory; consult
   the Isabelle2025-2 installation's Quickcheck_Narrowing examples
   if needed).
2. Ported needle set: universal hits with partial values displayed
   with `_`; existential hits with case-tree display +
   replay-certified `cert`; `ffun`/`cfun` function counterexamples
   as `UPDATE` chains; recursion-under-function-type
   `Inapplicable`.
3. Certification pins: under default `certify = true`, every
   Genuine narrowing result carries `cert` (universal AND
   existential); `certify := false` produces Genuine with
   `cert = NONE` + "uncertified" marker, still race-decisive; the
   QC-Genuine⇒cert invariant pin is explicitly conditional on the
   flag (expect machinery per M3-D6).
4. Deviation pins: PNF potential-flag propagation (a stuck-eval
   existential hit is `Potential`, not genuine); no depth-100
   constant (grep-based or behavioral pin via shape sizes when
   `size < 100`).
5. Audit that engine unit tests from TASK_15–17 are JVM-free and
   always run (no Kodkodi gating).

## Out of scope

Docs (TASK_32/33); MF-parity items.

## Acceptance criteria

- All §11.1 bullets implemented and green; §13.1's exit bullets
  (needle set, Genuine⇒cert incl. existential, deviation pins,
  weight-40 racing) verifiably satisfied.
- Full selftest at `HOLSELFTESTLEVEL=2` green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §11.1, §13.1.
- `.agent-files/research/m5-narrowing.md` (examples inventory).
- `src/HolRefute/selftest.sml` (expect machinery, suite layout).
