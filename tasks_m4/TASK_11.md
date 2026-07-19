# TASK_11 — Inductive predicates 2: unrolling + iterator machinery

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

TASK_10.

## Objective

Unrolling of non-wf lfp predicates through iterator types
(PLAN_M4 §7.3, §7.5; §14 step 7 second slice): the skolemization
constant-replacement branch, reserved iterator type variables and
zero/suc variables, generated unroll equations, `ubfp$` constants,
iterator scope rows and display; `iter` unlocked (default
`[(NONE, [0,1,2,4,8,12,16,20,24,28])]`). Refusal narrowed further:
singleton non-wf lfp predicates now handled.

## Steps

1. Read PLAN_M4 §7.3, §7.5, minor decisions 18, 19, 23, 26;
   `research/m4-inductive.md` §3, §6.3, §7.6, §8 Q1;
   `.agent-files/source/nitpick_preproc.ML` 609–633 (skolemize
   branch) and `nitpick_hol.ML` (unrolled equation generation).
2. Iterator types are reserved type variables
   (`mk_vartype "'refute$lfpit$<pred>"`) with a pipeline-context
   side table `tyvar ↦ {pred, arg types, gfp}` (minor decision 18);
   `refute$iterzero$…`/`refute$itersuc$…` reserved variables
   recognized by the nut layer exactly where Isabelle checks
   built-in `0`/`Suc` at iterator types (→ `Cst (Num 0)` /
   `Cst Suc`; the tabulated `suc_rel` needs no change — minor
   decision 19). Add the families to the Names module; extend
   naming round-trip tests. `is_asymmetric_non_data_type` covers
   iterator tyvars.
3. Skolemization constant-replacement branch: for a non-wf lfp
   predicate, Pos ↦ `unroll$p iterzero`, Neg ↦ `ubfp$p`, Neut ↦
   conjunction. One generated equation per predicate via
   `add_simps` (`unroll$p i x̄ = casesRHS[p ↦ unroll$p (itersuc
   i)]`); no explicit base equation (partial built-in `Suc` bottoms
   out three-valued). `ubfp$` constants get the substituted
   fixpoint equation (`inductive_pred_axiom` path). The mutable
   `simp_table` + `add_simps` analog is the real unrolling state
   (minor decision 23); `unrolled_preds` stays dropped.
4. Scope: `iters_assigns` into `all_scopes`; fp-iterator block rows
   (card = iter + 1, riding the mono block — iterator types are
   fundamentally monotonic); `repair_iterator_assign` cap by the
   argument-tuple card. `iter` option keying per minor decision 24.
5. Display (minor decision 26): `unroll$p` prints as `λi. p` over a
   `num`-typed iterator display variable (iterator atoms decode as
   remaining unrollings `k − j − 1`); `ubfp` assignments print with
   `≤`; all under `show_consts`.
6. Config: `iter` guard deleted; default
   `[(NONE,[0])] → [(NONE,[0,1,2,4,8,12,16,20,24,28])]`;
   guard-list pin updated. The uncurry iterator-first-argument
   exception (TASK_07) goes live — verify with a test.
7. Tests (§13.1 + gated): unroll equation goldens; naming
   round-trips; iterator scope-row + repair tests; a gated
   end-to-end pin — a non-wf lfp predicate goal refutes at a
   pinned iter row; an `iter` user-row pin.

## Out of scope

Star trick (TASK_12), mutual groups (TASK_13), gfp duals (TASK_14),
`bisim_iterator` (TASK_15).

## Acceptance criteria

- Unroll equations generated per the goldens; iterator reserved
  families round-trip; scope rows + repair pinned.
- Non-wf singleton lfp goals refute end-to-end (gated); display
  forms pinned under `show_consts`.
- `iter` unlocked with tests; `Holmake` green; full selftest green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §7.3, §7.5, minor decisions 18, 19,
  23, 24, 26.
- `.agent-files/source/nitpick_preproc.ML` 609–633,
  `nitpick_hol.ML` (unrolling), `nitpick_scope.ML`
  (iters_assigns/repair_iterator_assign).
- `.agent-files/research/m4-inductive.md` §3, §6.3, §7.6, §8.
- `src/HolRefute/Refute_ModelFinder_Preproc.sml` (skolemize),
  `Refute_ModelFinder_Names.sml`, `Refute_ModelFinder_Scope.sml`,
  `Refute_ModelFinder_Nut.sml`, `Refute_ModelFinder_Model.sml`.
