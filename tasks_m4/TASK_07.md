# TASK_07 — Uncurrying + boxing + `box` unlock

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

TASK_06.

## Objective

Port uncurrying and boxing (PLAN_M4 §6 second bullet, §14 step 5),
add the `funbox`/`pairbox` datatypes to `refuteTheory` (§9), and
unlock `box` (default smart `[(NONE, NONE)]`). Minor decisions 11,
13, 17; M4-D4's reserved-variable replacement for retyped
constants.

## Steps

1. Read PLAN_M4 §6 (uncurry/box bullet), §9, §2 (M4-D4), minor
   decisions 11, 13, 17; `research/m4-preproc.md` §3, §7.2, §8
   Q1/Q5/Q7; `.agent-files/source/nitpick_preproc.ML` (uncurry/box
   regions, incl. lines 96–97, 1260–1263).
2. refuteScript part-4 slice: `Datatype`
   `funbox = FunBox ('a -> 'b)`; `pairbox = PairBox 'a 'b`
   (TypeBase-visible for `data_type_constrs` parity). Extend the
   pinned-ancestry/theory-content selftests.
3. Uncurrying: min-arity table (whole-`Const`-keyed, skipping
   built-ins/constructors/selectors), bool-prefix exception, the
   iterator-type first-argument exception written in from the start
   (minor decision 11 — live once unrolling lands),
   `refute$unc<k>@<j>$` naming. Uncurrying stays coupled to `box`
   (`box ? uncurry`).
4. Boxing: `box_type`/`should_box_type`/`is_boxing_worth_it` with
   the seven position markers; polarity-aware term pass (quantifier
   binder boxing at Neut/positive-∃ only, `do_equals` coercion to
   the smaller/LHS type, `box_var_in_def`, call-site FunBox
   projection); `coerce_term`/`construct_value`/`constr_expand`.
   Retyped constants outside the HOL4 type scheme become M3-D5
   reserved free variables carrying the original name (M4-D4);
   genuinely polymorphic applications retype by instantiation.
5. Verify downstream stays generic (zero nut/rep/kodkod
   special-casing — re-verify, per §6).
6. Card-row transfer (minor decision 13): the unboxing `type_match`
   + `repair_cards_assigns_wrt_boxing_etc` so user `card` rows on
   fun/pair types govern the matching boxed datatypes; dedicated
   selftest (silent ignoring is the failure mode).
7. Display (minor decision 17): `unarize_unbox_etc` erasure at
   reconstruction, `[boxed]` tags under `show_types`,
   `special_funs`/`format` lookups key on unboxed types.
8. Pipeline: `do_middle = binarize ? binarize #> box ? uncurry #>
   box ? box_fun_and_pair` slot inserted (binarize arm inert until
   TASK_08). Config: `box` guard deleted, default
   `[(NONE, SOME false)] → [(NONE, NONE)]`; guard-list pin updated.
9. Tests (§13.1): policy-table cases, coercion round-trips, card
   transfer, uncurry naming goldens; M3 corpus verdicts unchanged.

## Out of scope

Binarize (TASK_08/09); the bitword/bit types; iterator machinery
itself (the uncurry exception merely dormant-tested).

## Acceptance criteria

- Uncurry/box goldens pass; card-transfer selftest passes;
  downstream-generic re-verification noted in the task commit.
- `refuteTheory` builds with funbox/pairbox; theory-content pins
  updated; no new ancestors.
- `box` unlocked with tests; `Holmake` green; full selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §6, §9, M4-D4, minor decisions 11, 13,
  17.
- `.agent-files/source/nitpick_preproc.ML` (uncurry/box regions).
- `.agent-files/research/m4-preproc.md` §3, §7.2, §8.
- `src/HolRefute/refuteScript.sml`,
  `Refute_ModelFinder_Preproc.sml`, `Refute_ModelFinder_Model.sml`
  (reconstruction), `Refute_ModelFinder_Scope.sml` (card rows).
