# TASK_04 — `certify` and `quiet` config fields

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

TASK_03 (sequenced to avoid concurrent selftest edits; no code
dependency).

## Objective

Land the two new cross-cutting config fields (M5-D4, PLAN_M5 §3
"find_unused_assms / try_refute / config", §9): the qc-wide
`certify : bool` (default true) certification opt-out, and the
common `quiet : bool` (default false) output suppressor.

## Steps

1. Read PLAN_M5 M5-D4 (including the 2026-07-21 amendment and its
   soundness rationale), §3 (Quiet 2.a), §4.3 last paragraph, §9,
   §11.1 (certification bullets).
2. `certify`: `certify := false` makes `record_candidate` skip
   `Refute_Cert.certify` entirely for all QC strategies; hits are
   labeled `Genuine` with `cert = NONE`; the report formatter marks
   them "uncertified" (MF convention: theorem absence lives in the
   `cert` field, not the certainty label). The existing
   "QC Genuine ⇒ cert attached" invariant pin becomes explicitly
   conditional on `certify = true` (expect machinery per M3-D6).
3. `quiet`: a scoped trace-level-0 bracket around the call —
   printing today is global-trace-gated (Refute_Core.sml:919-926,
   Refute_QC.sml:233-234).
4. `show_config` prints both new fields; while touching it,
   annotate the still-reserved `use_subtype` and
   `allow_function_inversion` as "reserved" (§9). Add the config
   updaters to `Refute.sig`/`Refute.sml`.
5. Tests: `certify := false` → Genuine, `cert = NONE`,
   "uncertified" marker in the report, still race-decisive;
   `quiet := true` produces no output around a refute call;
   `show_config` golden updated.

## Out of scope

`try_refute` (TASK_05), `Refute_Unused` (TASK_06), the narrowing
uses of `certify` (TASK_18+).

## Acceptance criteria

- Both fields live with defaults per §9; consumers as above.
- Conditional-invariant pin, uncertified-marker pin, quiet pin,
  and `show_config` golden green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D4, §3 (Quiet), §9, §11.1.
- `.agent-files/research/m5-frontend-polish.md` §2.
- `src/HolRefute/Refute_QC.sml` (record_candidate, :233-234),
  `Refute_Core.sml` (:919-926, config record + printing),
  `Refute.sig`/`Refute.sml` (updater conventions).
