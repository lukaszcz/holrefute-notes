# TASK_03 — Bounded-num/λ corpus sweep gate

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

TASK_02 (the rewrite pass and λ relaxation must be in the tree).

## Objective

Run the M5-D8 acceptance gate: the full level-2 selftest corpus
re-run must show no previously-passing goal newly stuck/noisy under
the λ relaxation and the bounded-num rewrites. This gate is
front-loaded on purpose (PLAN_M5 §12) — it is the highest-risk
piece of tracks 1–3.

## Steps

1. Read PLAN_M5 §3 (λ relaxation detail), §11.3 (sweep gate),
   §14 (λ-relaxation noise risk), M5-D8.
2. Run the full selftest at `HOLSELFTESTLEVEL=2` in
   `src/HolRefute`; capture the log (compare against
   `holrefute-selftest.log` if it is a current baseline, else
   against a fresh run of the pre-TASK_02 tip).
3. Triage every difference: a previously-passing goal that is now
   stuck-evaluation noise, `Unknown`, or slower-to-noise is a
   sweep failure.
4. If the sweep fails: implement the recorded fallback — a
   combinator whitelist for the λ clause (M5-D8's fallback), rerun
   the sweep, and record the decision + whitelist contents in
   PLAN_M5 (a short "sweep outcome" note under §3's λ-relaxation
   bullet).
5. If the sweep passes: record the green outcome the same way.

## Out of scope

Any new feature work; only triage, the whitelist fallback if
needed, and the outcome note.

## Acceptance criteria

- Level-2 selftest fully green.
- Either: no previously-passing goal newly stuck/noisy (recorded),
  or: the whitelist fallback consciously landed with the decision
  recorded in PLAN_M5.
- h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (λ relaxation), §11.3, §14, M5-D8.
- `src/HolRefute/selftest.sml` (level gating conventions) and the
  existing `holrefute-selftest.log` for baseline format.
