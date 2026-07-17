# TASK_09 — Refute_ModelFinder_HOL part 1: recognizers + tables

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

TASK_08 (Refute_ModelFinder_HOL exists with Names; refuteScript part 3).

## Objective

Extend `Refute_ModelFinder_HOL.sml` with the `mf_context` record, type/const
recognizers, constructor enumeration over TypeBase, and the
definitional/simp/psimp/choice-spec/nondef tables (PLAN_M3 §8,
minor decisions 19–23), with the table-construction unit tests.

## Steps

1. Read PLAN_M3 §8, minor decisions 19–23, §13.1 (table zoo);
   `.agent-files/research/m3-nitpick-hol.md` §§1–2, 5, Q2–Q5, Q9,
   Q11–Q15; the corresponding regions of
   `.agent-files/source/nitpick_hol.ML`.
2. `mf_context` record: Isabelle's `hol_context` minus
   `thy`/`ctxt`/`unrolled_preds` (report §1).
3. Recognizers and constructor enumeration over TypeBase; the empty
   M4-ready registries (codatatype/quotient/frac/ersatz session-level
   refs, decision 23); const-table keying via `KNametab` on
   `{Thy,Name}`; `wf_cache`-style pairs keyed on the constant
   instance term; `simp_table` stays a ref.
4. Definitional tables (decision 19): DefnBase userdefs (STDEQNS)
   first, raw `DB.definitions` only for constants without userdefs,
   `refute_unfold` overrides both, "last wins". Simp/psimp tables
   from `refute_simp`/`refute_psimp` ThmSetData sets + userdefs
   through `equationalize_term`. Nondefs = `DB.axioms` of non-core
   ancestors; poly test = residual type variables; oracle tags
   ignored; `temp` axioms are axioms.
5. Choice specs (decision 20): theorems raising
   `DefnBase.constants_of_defn`'s `nonstdform` classify into the
   choice-spec table (covers `pred_set$CHOICE`).
6. Descriptions (decision 21): `is_descr = {min$@, refute$safe_The}`;
   `?!` unfolds via `EXISTS_UNIQUE_DEF`.
7. `equational_fun_axioms` per decision 19. Dropped items per
   decision 22 (`ground_thm_table`, `merge_type_vars`, modes, spy,
   `pseudo_frees`, `unrolled_preds`, `min$ind`, raw typedefs,
   WFREC ersatz) — omit with citation comments only where a reader
   comparing to upstream would stumble.
8. Table zoo unit tests (§13.1): def/simp/psimp/choice-spec
   classification over representative constants — a TotalDefn
   function, primitive recursion, a `new_specification` constant,
   case constants, records, mutual recursion.

## Out of scope

Sel/discr synthesis, case/record optimized defs, numerals, built-in
and ersatz constant tables, cardinality arithmetic (TASK_10).

## Acceptance criteria

- Table zoo tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §8, minor decisions 19–23, §13.1.
- `.agent-files/research/m3-nitpick-hol.md` (cited sections).
- `.agent-files/source/nitpick_hol.ML` (context/table regions; skim
  the rest — TASK_10 covers it).
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (current state).
