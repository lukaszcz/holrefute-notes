# TASK_25 — MF parity 3: lazy typedef/quotient DB harvest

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

TASK_24 (sequencing in the MF track).

## Objective

M5-D10: lazy DB harvest at the MF detection guard — on meeting an
unregistered typedef/quotient, harvest that one type from its home
theory's DB, validated by the existing registration checks; cache
positive and negative results per session.

## Steps

1. Read PLAN_M5 M5-D10, §3 (Harvest mechanics 2.8 Q2-Q4), §7.2,
   §11.4; `research/m5-mf-parity.md` §2.
2. New `harvest_typedef`/`harvest_quotient` in
   `Refute_ModelFinder_HOL`, called from the two driver guard sites
   that currently degrade to Unknown. Scan the type's home theory
   plus the abs/rep constants' theories if different. Quotients by
   shape (`QUOTIENT R abs rep`, `dest_bare_quotient`,
   HOL.sml:2196-2209) with the `<tyname>_QUOTIENT` name as a fast
   path; typedefs by `<tyop>_TY_DEF` (complete for (ty, P)) + a
   bijections-shape scan validated by `register_typedef`'s existing
   `_TY_DEF` cross-check (HOL.sml:2405-2420) — harvest is
   sound-by-validation (false positives impossible by
   construction).
3. Results register through the normal `register_*` calls
   (validation included); negative results cached per session to
   avoid rescans; on harvest failure degrade to `Unknown` with the
   **unchanged** message.
4. Tests (§7.2, §11.4): positives — typedefs `frac`/`hreal`/`fmap`
   (+`metric`), quotients `rat`/`real`/`hrat`/`finite_set`;
   negative controls — `num`/`sum`/`llist` keep their existing
   classifications; cache behavior (second goal over the same type
   does not rescan — observable via trace or a scan counter);
   Unknown message unchanged on miss.

## Out of scope

Frac/rat semantics (TASK_27–30) — harvesting `frac`/`rat` here
only classifies them as typedef/quotient, nothing more.

## Acceptance criteria

- Both harvest functions live at the two guard sites; positives,
  negative controls, cache, and unchanged-message tests green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D10, §3 (Harvest mechanics), §7.2,
  §11.4.
- `.agent-files/research/m5-mf-parity.md` §2.
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (:2196-2209,
  :2405-2420, the two Unknown guard sites — grep the message).
