# TASK_15 — Refute_ModelFinder_Kodkod part 1: bounds, axioms, symmetry breaking

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. M3 exit
criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo corpus
(certified Genuine where executable); JVM-free suites green without
Kodkodi; QC behavior byte-identical to M2 when Kodkodi is absent;
zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_14 (Nut) and TASK_07 (complete Kodkod bridge).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Kodkod.sml` part 1: relation bounds,
SUA axioms, acyclicity NFA/SCC, datatype symmetry breaking, and the
nat/int tabulated bounds (PLAN_M3 §9, minor decisions 29, 31), with
unit tests on the generated FORL.

## Steps

1. Read the bounds/axioms/sym-break regions of
   `.agent-files/source/nitpick_kodkod.ML`;
   `.agent-files/research/m3-kodkod-translation.md` Q1–Q4, Q7, Q10;
   PLAN_M3 §9, decisions 29, 31.
2. Bounds: `bound_for_plain_rel`, `bound_for_sel_rel` with
   cycle-breaking bounds for singly-recursive types; `need` hooks
   ported with `need_us = []` hard-wired (decision 31); the
   `check_arity`-failure retry with an empty offset table; the
   `nat_j0 = int_j0 = main_j0` shared trailing-block invariant
   (offset table with the distinguished-default key).
3. SUA axioms (selector/uniqueness/acyclicity), the acyclicity
   NFA/SCC construction, and datatype symmetry breaking with
   `should_tabulate_suc_for_type = K true` — a cited
   **[deviation]** (decision 29); keep `max_squeeze_card = 49`.
   Constants `datatype_sym_break = 5`, `kodkod_sym_break = 15`,
   `sharing = 3`, `flatten = false`, `delay` carried unchanged.
4. Nat/int tabulated bounds (`Suc`/`+`/`*`/`<`/… relations).
5. Omit dead upstream code (`to_set_bool_op`/`kk_vect_set_bool_op`)
   with a comment (decision 31).
6. Unit tests (JVM-free): bounds for representative
   scopes/datatypes pinned as FORL values (list, tree, record,
   nat table at small cards); sym-break axiom shape pinned on a
   fixed datatype scope.

## Out of scope

`kodkod_formula_from_nut` (to_f/to_r) and end-to-end runs
(TASK_16).

## Acceptance criteria

- Bounds/axiom unit tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_kodkod.ML` (bounds/axioms half).
- `.agent-files/research/m3-kodkod-translation.md` (cited Qs).
- `.agent-files/PLAN_M3.md` §9, decisions 29, 31.
- Exports of `Refute_ModelFinder_Nut`, `Refute_ModelFinder_Rep`, `Refute_Forl`.
