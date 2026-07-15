# TASK_05 — Refute_Gen part 1: genspec derivation from TypeBase

## Context

This task is one step of milestone M1 of the **Refute** project: a HOL4
library `Refute` providing counterexample generation with feature parity
to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 delivers the QC backend (random + exhaustive strategies
with smart-quantifier premise pruning) on the computeLib/EVAL substrate,
plus framework, generator derivation, public API, support theory, build
wiring, and selftest. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M1.md` (M1 — **read it before starting**).

All work must be a step toward these goals, but the ultimate plan goals
are NOT acceptance criteria for this task — only the criteria below are.

## Dependencies

- TASK_02 (skeleton), TASK_03 (rf types for tests).

## Objective

In `src/HolRefute/Refute_Gen.sml`: the `genspec` datatype and its
derivation from TypeBase (`spec_of`), including recursion analysis,
min-size floors, rejection rules, and the theory-hook cache. The
`enumerate`/`cardinality` services and user registries are TASK_06.

## Specification

Implement PLAN_M1.md §6.4:
- The `genspec` datatype exactly as written (`GenDatatype`, `GenEnum`,
  `GenNum` of `numkind`, `GenFun`, `GenCustom`). `custom_gen` can be a
  placeholder type for now if needed (TASK_06 finalizes it), but the
  constructor must exist.
- `spec_of : hol_type -> genspec` derivation steps 2–7 (step 1, user
  registry lookup, is a stub hook TASK_06 fills):
  - TypeBase datatypes via `constructors_of`; mutual-recursion family
    = type operators in constructor arguments whose tyinfos share the
    same induction theorem (`TypeBasePure.induction_of0` `ORIG`/`COPY`
    sharing marks the SCC); `recursive` = arg type mentions a family
    member; `min_size` by fixpoint iteration (§6.4 step 2 — the
    `Old_Datatype_Aux.find_shortest_path` analog: recursive arg costs
    its type's current value + 1, non-recursive args cost their own
    genspec floor, base 0).
  - All-nullary constructors → `GenEnum` (records are ordinary
    single-constructor datatypes; `TypeBase.fields_of` NOT consulted).
  - `num`/`int`/`char`/`:'a word` with concrete `dimindex` → `GenNum`
    (int via `intSyntax`, width via `fcpLib.index_to_num`).
  - Function types → `GenFun (dom, rng)`.
  - No tyinfo (e.g. `real`) → raise `NoGenerator (ty, reason)`;
    quotient types (detect via
    `ThmSetData.current_data {settype = "quotient"}`, the
    `|- QUOTIENT R abs rep` theorems) get the refined message
    `"quotient type; register a generator"`.
  - **Rejection** (Isabelle parity): recursive occurrence under a
    function arrow in a constructor argument ⇒ `NoGenerator` with the
    Isabelle message text (see
    `.agent-files/source/exhaustive_generators.ML:190-192`).
- **Cache** (§3.11): memoize `spec_of` keyed by type; invalidate via
  `Theory.register_hook` on theory-delta events (new types /
  definitions), keyed by `(thy, name)` of the type operator.

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section — the §11 "zoo": correct genspec (constructors,
  `recursive`, `min_size`, `family`) for `num` (GenNum), `'a list`
  (min_size: NIL 0, CONS arg floors), `'a option`, a rose tree
  (define one in the selftest), a mutually recursive pair, a record
  type, an enum (→ GenEnum), `rf3` (→ GenEnum); rejection fires on a
  datatype with recursion under an arrow (define one); `real` and a
  quotient-free stand-in raise `NoGenerator` with useful messages.

## Acceptance criteria

- Derivation matches the spec on the zoo; cache present with hook
  invalidation; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_05 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
