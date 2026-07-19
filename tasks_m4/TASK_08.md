# TASK_08 — Binarize pass (preproc side) + bit types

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

TASK_07.

## Objective

The preprocessing half of binary integers (PLAN_M4 §6 third bullet,
§14 step 6 first half): the `bitword` theory types, Suc-free
restatements (M4-D5), the trigger/blocker predicates, the binarize
term pass with reserved-variable constant replacement (M4-D4), and
the `binarize` flag threading. `binary_ints`/`bits` stay guarded
until TASK_09 completes the backend half.

## Steps

1. Read PLAN_M4 §6 (binarize bullet), §9, §2 (M4-D4/D5), minor
   decisions 10, 14, 16; `research/m4-preproc.md` §§4–5, §7.4, §8
   Q1/Q2; `.agent-files/source/nitpick_preproc.ML` (binarize
   region) and `nitpick.ML` 387–394 (warning), `Nitpick.thy` 97–115
   (restatement device).
2. refuteScript part-4 slice: `new_type` 0-ary `unsigned_bit`,
   `signed_bit`; `Datatype` `bitword = Bitword (α -> bool)` (name
   per minor decision 10 — `refute$word` would parse-clash with
   `words$word`; constructor argument is the bit set as a HOL4
   function-set). Suc-free restatements (M4-D5) into
   `refute_simp`/`refute_unfold`: the `num`-case unfold (exists),
   `list_size_simp` audit, plus initial Suc-free forms for common
   arithmetic/list equations; each addition extends the pinned
   theorem-set lists in the selftest. (The Integer corpus task may
   extend this set empirically later.)
3. Trigger (minor decision 14): `should_use_binary_ints` scans for
   numeral literals via `numSyntax`/`intSyntax` (`|j| > 3`,
   threshold 3); blockers (`SUC` on def-LHS, gcd/lcm/frac
   constants) port verbatim; the "binary_ints will be ignored"
   warning ports (no re-run mechanism).
4. The binarize term pass: pure type map `num ↦ unsigned_bit
   bitword`, `int ↦ signed_bit bitword`, realized as
   instantiation-where-legal + M3-D5 reserved-variable replacement
   for constants whose new type is outside their HOL4 type scheme
   (`SUC : word → word` etc.), carrying the original name. All
   recognition downstream goes through `original_name`.
5. Threading: the preproc return tuple regains `need_ts` and
   `binarize` (6-tuple, minor decision 16 — `need_ts` may be a
   stub `[]` until TASK_18) and the one caller changes; `binarize`
   threads to `formulas_monotonic`, `ground_types_in_terms`,
   datatype axioms, the TOO_LARGE retry record, `all_scopes`, and
   the `binarized_and_boxed_*` sel/constr wrappers (restore the
   dropped threading in M3 signatures).
6. Tests (§13.1): trigger/blocker golden cases incl. Suc-free
   restatement coverage; type-map/reserved-var output goldens;
   pinned theorem-set lists; guard-list pin still includes
   `binary_ints`/`bits`.

## Out of scope

Scope rows, nut/kodkod word cases, `check_bits`, model decoding,
serializer goldens, unlocks (all TASK_09); `need_ts` real content
(TASK_18).

## Acceptance criteria

- refuteTheory builds with the bit types + restatements; theory
  pins updated; no new ancestors.
- Preproc goldens (trigger, blockers, type map, reserved vars)
  pass; `binarize` flag threads compile-clean through all listed
  consumers with behavior unchanged when false.
- `binary_ints`/`bits` still guarded. `Holmake` green; full
  selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §6 (binarize), §9, M4-D4/D5, minor
  decisions 10, 14, 16.
- `.agent-files/source/nitpick_preproc.ML` (binarize region),
  `nitpick.ML` 387–394, `Nitpick.thy` 97–115.
- `.agent-files/research/m4-preproc.md` §§4–5, §7.4, §8.
- `src/HolRefute/refuteScript.sml`,
  `Refute_ModelFinder_Preproc.sml`, `Refute_ModelFinder_Names.sml`.
