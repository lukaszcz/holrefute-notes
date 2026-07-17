# TASK_11 — Refute_ModelFinder_Preproc (nitpick_preproc.ML port)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick under the
supported configuration `specialize=false, box=false,
binary_ints=false`. M3 exit criteria (PLAN_M3 §16): MF refutes the
classic Nitpick demo corpus (certified Genuine where executable);
JVM-free suites green without Kodkodi; QC behavior byte-identical to
M2 when Kodkodi is absent; zero runtime theory mutation; full build
green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_10 (Refute_ModelFinder_HOL complete — preproc consumes its tables).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Preproc.sml`: the M3 pass list
(PLAN_M3 §3 decision 18, §8 last paragraph), with golden-form tests.

## Steps

1. Read PLAN_M3 minor decision 18, §8 (Preproc paragraph), §13.1;
   `.agent-files/research/m3-preproc.md` in full;
   `.agent-files/source/nitpick_preproc.ML` (M3-relevant passes).
2. Port the pass list exactly: `unfold_defs_in_term` → `close_form`
   → `skolemize_term_and_more` (depth 3; inductive-pred branch dead
   by decision 7) → `axioms_for_term` (class/sort, quotient, bisim
   branches deleted) → `do_middle` = identity → `do_tail` =
   destroy_set_Collect → pull-out constrs →
   destroy_pulled_out_constrs → curry_assms →
   destroy_universal_equalities → destroy_existential_equalities →
   simplify_constrs_and_sels → distribute_quantifiers →
   push_quantifiers_inward → close_form. Omit frac/FunBox/PairBox
   sub-cases. Axiom-side skolemize depth `~1` replicated with the
   source FIXME preserved as a comment. `destroy_constrs` stays a
   user option with the `strong=false` internal path.
3. Return `(nondef_ts, def_ts, got_all_mono_user_axioms,
   no_poly_user_axioms)` — binarize dropped from the tuple.
4. Keep the skolem-ref protocol (name scheme via `Refute_ModelFinder_Names` +
   enclosing-universal list) so model display and the non-opt skolem
   rep rule work later (report §6).
5. Golden-form tests (§13.1): pin unfold/skolemize/destroy output as
   terms on a small corpus (list/tree goals, a quantified goal
   exercising skolemization depth, a case-expression goal, a
   set-comprehension goal).

## Out of scope

Nut conversion (TASK_14); driver wiring (TASK_18).

## Acceptance criteria

- Golden-form tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` decision 18, §8.
- `.agent-files/research/m3-preproc.md` (full).
- `.agent-files/source/nitpick_preproc.ML` (skip frac/box regions).
- `src/HolRefute/Refute_ModelFinder_HOL.sml` exports (tables, Names).
