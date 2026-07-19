# TASK_10 — Inductive predicates 1: recognition, wf prover, direct equations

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

TASK_09.

## Objective

PLAN_M4 §7.1–§7.2 (§14 step 7 first slice): lfp/gfp/mutual
recognition and tables, the defn-free wf prover, and direct fixpoint
equations for proved-wf predicates. The M3 blanket refusal is
*narrowed*: wf-provable singleton lfp predicates are handled; non-wf
lfp, gfp, and mutual groups continue to refuse with a reason (their
tasks remove the rest).

## Steps

1. Read PLAN_M4 §7.1–§7.2, minor decisions 20–25, 27, §2 (M4-D6/D7
   for what stays refused here); `research/m4-inductive.md` §1, §3,
   §7.5, §8 Q2/Q3/Q4/Q9; `.agent-files/source/nitpick_hol.ML` (wf
   check region) and `nitpick.ML` 307–317 (`print_wf`).
2. Recognition/tables: lfp recognizer via
   `IndDefLib.rule_induction_map ()` (already used by the M3
   refusal); gfp recognizer stubbed against the future CoIndDefLib
   registry (TASK_14) — recognize-and-refuse for now; mutual
   detection (located `_cases` has n > 1 conjuncts) —
   recognize-and-refuse; `intro_table` from `NAME_rules` conjuncts;
   `fixpoint_kind_of_const`; Hol_reln constants join the
   never-inline set.
3. Fixpoint equation source is `NAME_cases` (minor decision 20):
   `DB.fetch thy (stem ^ "_cases")` fast path + `*_cases` scan
   fallback keyed by equation heads, cached in `mf_context` (minor
   decision 21). The raw impredicative definition is never
   unfolded.
4. WF prover (minor decision 22, PLAN §0.1): goal
   `∃R. WF R ∧ ⋀ constraints` from the intro triples; a local
   ~100-line candidate generator (whole-tuple TypeBase size
   measure, per-component measures, lex combinations of changed
   components); each candidate tried as `EXISTS_TAC cand THEN
   CONJ_TAC THENL [WF_TAC, SOLVES (TC_SIMP_TAC (termination_ss())
   [])]` under `Timeout.apply (#tac_timeout mf)`.
   `TotalDefn.guessR`/`proveTotal` must NOT be used (constructing a
   `defn` defines constants). Hard-wired wf list: `Nats`/
   `fold_graph'` dropped with a code comment (minor decision 25).
5. Caches: per-invocation `wf_cache` + a session-level prop cache
   (bound 50, flushed on `tac_timeout` change). `wf` user override
   keying per minor decision 24 (`{Thy,Name}` + type instance-of
   `const_match` analog on the existing `term option` keys);
   `none_true wfs` verdict conjunct is already ported (M3) —
   verify it fires. `print_wf` verbose dump (minor decision 27).
6. Proved-wf predicates: left in place; their `NAME_cases` equation
   enters `def_ts` (encoded like any recursive function — no
   iterator, exact).
7. Tests (§13.1): recognition cases (lfp/gfp/mutual, incl. the
   refuse-with-reason paths); wf-prover unit cases —
   provable/unprovable under timeout, with a zero-theory-footprint
   assertion around the call; an end-to-end pin: a wf-provable
   inductive predicate goal refutes via its direct equation.

## Out of scope

Unrolling/iterators (TASK_11), star trick (TASK_12), mutual joint
machinery (TASK_13), CoIndDefLib/coinductive (TASK_14). `iter`/
`star_linear_preds` stay guarded.

## Acceptance criteria

- Recognition tables + `_cases` location + caches work; wf prover
  proves the easy fixtures and times out cleanly on the hard one,
  with zero theory footprint asserted.
- Wf-provable lfp goals refute end-to-end (gated pin); everything
  else refuses with an accurate reason.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §7.1–§7.2, minor decisions 20–25, 27.
- `.agent-files/research/m4-inductive.md` §1, §3, §7.5, §8.
- `.agent-files/source/nitpick_hol.ML` (wf region), `nitpick.ML`
  307–317, 360–363.
- `src/HolRefute/Refute_ModelFinder_HOL.sml`,
  `Refute_ModelFinder.sml` (refusal at 106–119, 663–665),
  `src/IndDef/IndDefLib.sig` (rule_induction_map).
