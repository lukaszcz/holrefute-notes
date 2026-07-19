# TASK_06 — Specialization pass + `specialize` unlock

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

TASK_05.

## Objective

Port the specialization pass (`specialize_consts_in_term` +
`special_congruence_axioms`) with its display reconstruction and
unlock `specialize` (default true) — PLAN_M4 §6 first bullet, §14
step 4, minor decisions 9, 12, 16.

## Steps

1. Read PLAN_M4 §6 (specialization bullet), minor decisions 9, 12,
   16; `research/m4-preproc.md` §2, §8 Q4, Q6;
   `.agent-files/source/nitpick_preproc.ML` (specialization
   region).
2. Port the candidate filter (equational/defined, not
   built-in/constructor/choice-spec, not already special, not the
   constant under definition), `is_special_eligible_arg` with
   `typical_card_of_type` products, and the static-arg analysis
   over the constant's equational axioms (identity-threaded Vars /
   literal ground constants, intersected across axioms).
3. Mint `refute$sp<j>$<name>` reserved variables with extra leading
   context args; add the new `refute$b<i>$` (bound stand-ins) and
   `refute$c<j>$` (congruence vars) families to the Names module
   and `close_form`'s closable set (minor decision 9); shifted
   axiom Vars reuse the M3 value-var family.
4. `special_funs` cache (triple aconv); `add_simps` registration so
   specialized equations recurse through axiom collection; the
   two-pass congruence-axiom linking with
   `is_equational_fun_surely_complete` group dropping; no cap on
   congruence axioms (minor decision 12; `special_max_depth = 20`).
5. Pipeline placement per minor decision 16: Stage A on the
   skolemized goal, Stage B per collected axiom inside `add_axiom`,
   depth-capped at 20; congruence axioms appended to `def_ts`.
6. Display: `user_friendly_const` special branch (keyed on unboxed
   types — the unboxing half is inert until TASK_07 but the lookup
   goes through the shared helper).
7. Config: delete the `specialize` guard; default `false → true`;
   update the guard-list pin.
8. Tests (§13.1): preproc goldens — fixed-arg detection, congruence
   axioms, cache sharing; reserved-family round-trips in the naming
   suite; an end-to-end pin that a specialize-eligible goal still
   refutes with the same verdict.

## Out of scope

Uncurry/box (TASK_07), binarize (TASK_08/09); the QC-vs-MF
specialize on/off differential pairs (corpus, TASK_24).

## Acceptance criteria

- Pass ported per the closure inventory in m4-preproc §2; goldens
  pass JVM-free; reserved families round-trip.
- `specialize = true` default with guard removed, paired with tests;
  M3 corpus verdicts unchanged.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §6, minor decisions 9, 12, 16.
- `.agent-files/source/nitpick_preproc.ML` (specialization region;
  skim the rest).
- `.agent-files/research/m4-preproc.md` §2, §8.
- `src/HolRefute/Refute_ModelFinder_Preproc.sml`,
  `Refute_ModelFinder_Names.sml`,
  `Refute_ModelFinder_HOL.sml` (add_simps site, equational tables).
