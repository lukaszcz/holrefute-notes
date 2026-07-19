# TASK_14 — CoIndDefLib registry + coinductive predicates (M4-D7)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends; M3 the model-finder (MF) Kodkod core. M4 — specified in
`.agent-files/PLAN_M4.md` — delivers full Nitpick depth: the
monotonicity calculus with datatype finitization, native type
variables in the MF backend, the specialize/box/binarize
preprocessing passes, (co)inductive predicates (wf check, unrolling,
star trick, mutual groups), codatatypes with bisimulation, quotients
and typedefs, `need`/`whack`, incremental multi-model, `format`, and
the ported `Nitpick_Examples` acceptance corpus. Hard invariant
(PLAN §0.1): Refute defines nothing at runtime — fabricated
constants/types use the reserved-name discipline, registrations are
session-level ML state, theory content is static in `refuteTheory`
only. M4 exit criteria are PLAN_M4 §15.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_13.

## Objective

The CoIndDefLib coinduction registry (M4-D7) and gfp support:
coinductive recognition, polarity-dual unrolling (`lbfp$`,
disjunction), coinductive mutual groups, and full removal of the M3
inductive-predicate refusal. The CoIndDefLib patch lands as its own
commit.

## Steps

1. Read PLAN_M4 §2 (M4-D7), §7.1, §7.3 (gfp lines), §7.6
   (coinductive groups bullet), §13.4 (registry hygiene note), §16
   (patch review surface); `research/m4-inductive.md` §2, §7.4;
   `src/IndDef/CoIndDefLib.sml` (hook site at 167–169) and
   `IndDefLib.sml` (`export_rule_induction` — the mechanism to
   mirror).
2. CoIndDefLib patch (~20 lines, separate commit): a coinduction
   ThmSetData registry mirroring `export_rule_induction` at the
   prepared hook site; every `Hol_coreln` registers from then on;
   signature addition to `CoIndDefLib.sig`. Its own regression: a
   `Hol_coreln` in the table-zoo theory appears in the registry.
   (Registry data is written at *definition* time — user-initiated,
   permitted by the hygiene contract.)
3. Refute side: gfp recognizer via the new registry (registry wins
   if a constant somehow appears in both); `fixpoint_kind_of_const`
   completed; Hol_coreln constants join the never-inline set.
   Hand-rolled gfp definitions remain unsupported — refused with a
   reason (no `register_coinductive_pred` API in M4).
4. Gfp unrolling duals: polarity flips first; Pos↔Neg swapped
   roles, `lbfp$p`/disjunction at Neut; `lbfp` assignments print
   with `≥`; `print_wf` "co" prefix. Coinductive wf check: the
   joint/singleton wf machinery applies dually (proved-wf gfp →
   direct equation, as upstream).
5. Coinductive mutual groups: gfp duals member-wise on the TASK_13
   machinery.
6. Delete the remaining M3 refusal paths
   (Refute_ModelFinder.sml:106–119, 663–665 and any TASK_10–13
   narrowed remnants); every (co)inductive class is now handled or
   refused only for the documented hand-rolled-gfp case.
7. Tests (§13.1 + gated): registry regression; recognition (gfp,
   mutual gfp); a coinductive predicate refuted end-to-end via the
   registry (gated — §15 exit demo, landed here as the feature's
   test); a coinductive mutual pair; soundness entries (true
   coinductive theorems → `ExpectNone`).

## Out of scope

Codatatypes/bisimulation (TASK_15/16) — coinductive *predicates*
only; the whole-tree rebuild that back-fills old theories'
registrations (noted for the final task's build).

## Acceptance criteria

- CoIndDefLib patch is a standalone reviewed commit with its own
  regression; no behavior change for non-Refute clients.
- Gfp singletons and mutual groups refute end-to-end (gated);
  refusal fully removed except hand-rolled gfp (reasoned).
- `Holmake` green in `src/IndDef` and `src/HolRefute`; full
  selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D7, §7.1, §7.3, §7.6, §13.4.
- `src/IndDef/CoIndDefLib.sml` (167–169), `IndDefLib.sml`
  (export_rule_induction), `CoIndDefLib.sig`.
- `.agent-files/research/m4-inductive.md` §2, §7.4.
- `src/HolRefute/Refute_ModelFinder_HOL.sml`,
  `Refute_ModelFinder.sml` (refusal sites),
  `Refute_ModelFinder_Preproc.sml` (skolemize branch).
