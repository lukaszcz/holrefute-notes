# TASK_10 — Refute_ModelFinder_HOL part 2: synthesis + built-ins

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

TASK_09 (mf_context, recognizers, tables in place).

## Objective

Complete `Refute_ModelFinder_HOL.sml`: selector/discriminator synthesis,
case-constant and record handling, sets, numerals, built-in and
ersatz constant tables, and cardinality arithmetic (PLAN_M3 §8,
minor decisions 24–26), with unit tests.

## Steps

1. Read PLAN_M3 §8, minor decisions 24–26;
   `.agent-files/research/m3-nitpick-hol.md` §§3–4, 7–8, Q6–Q8;
   the corresponding `nitpick_hol.ML` regions.
2. Sel/discr synthesis via `Refute_ModelFinder_Names` fabricated variables:
   `discriminate_value`, `select_nth_constr_arg`, `construct_value`,
   `constr_expand`, `optimized_case_def`,
   `optimized_record_get/update` over `TypeBase.fields_of` (flat, no
   "more"-chain recursion).
3. Case constants (decision 25): `case_names` from `TypeBase.elts` +
   `case_const_of`; unfold site accounts for HOL4's scrutinee-first
   argument order — add the dedicated conformance test (nested and
   partially-applied cases).
4. Sets (decision 26): `bool$IN` built-in; `'a set` = `'a -> bool`
   collapses Isabelle's set rerouting; `GSPEC` unfolds via
   `GSPECIFICATION` where applicable (else the goal will be
   MF-`Unknown` — the driver consumes this later, but classify
   here); `relation$Id/inv/TC/O` are ordinary constants in M3.
5. Numerals (decision 24, a cited **[deviation]**): direct syntax
   recognition (`numSyntax.dest_numeral`/`intSyntax.int_of_term`
   will feed `Cst (Num j)` at the nut layer); `NUMERAL/BIT1/BIT2/
   ZERO` join the built-in list so they are never unfolded;
   `literal_case` β-reduces like `Let`.
6. Built-in and ersatz tables with the verified HOL4 constant
   mapping including the full nat/int table (report §3, §7, §8).
7. Cardinality arithmetic including exact `:'a word`/finite-type
   cards via `fcpLib`/`wordsSyntax`.
8. Unit tests: sel/discr round-trips on representative datatypes
   (lists, trees, records, mutual recursion), case-unfold
   conformance, record get/update, cardinality on fixed types
   (`bool`, `word8`, small datatypes, function types).

## Out of scope

Preprocessing passes (TASK_11); nut construction (TASK_14).

## Acceptance criteria

- New unit tests pass JVM-free; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §8, minor decisions 24–26.
- `.agent-files/research/m3-nitpick-hol.md` (cited sections).
- `.agent-files/source/nitpick_hol.ML` (synthesis/built-in/card
  regions).
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (current state).
