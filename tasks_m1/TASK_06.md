# TASK_06 — Refute_Gen part 2: enumeration, cardinality, registries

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

- TASK_05 (genspec datatype + `spec_of` derivation).

## Objective

Complete `src/HolRefute/Refute_Gen.sml`: the enumeration/cardinality
services and the user + abstract generator registries (PLAN_M1.md §6.4
"Services" block; minor decisions §3.6, §3.7).

## Specification

- `enum_cap = 256` — a single constant, not user-visible (§3.7). A
  type is "finitely enumerable" iff its computed cardinality ≤
  `enum_cap` (products multiply; `a → b` is `|b|^|a|`; bound checked
  on the total).
- `cardinality : hol_type -> int option` — recursion over genspecs;
  `NONE` = infinite/unknown/over-cap. `char` has cardinality 256
  (§3.6); words with concrete `dimindex n` have 2^n.
- `enumerate : hol_type -> term list option` — complete value list
  when cardinality ≤ `enum_cap`: enum constants; nullary+finite-arg
  datatype products recursively; word/char/num ranges; function
  graphs `dom → rng` as `UPDATE` chains over a constant base
  `⌜(λx. d) (a =+ b) …⌝` via `combinSyntax.mk_update`, |rng|^|dom|
  graphs total — the `check_all`/`enum_term_of` analog
  (`.agent-files/source/Quickcheck_Exhaustive.thy:299-376`).
- **User registry** (consulted first by `spec_of` — wire the TASK_05
  stub): `register_generator : hol_type -> custom_gen -> unit` where
  `custom_gen = {enumerate : (int -> term list) option,  (* size-indexed *)
  random : (int -> rng -> term) option}` (both `NONE` illegal — raise);
  interpretation happens in the strategies (TASK_09/10), here only
  storage + lookup. `rng` = `Random.generator` from portableML
  `Random`.
- `abstract_generator :
  {ty : hol_type, constructors : term list, pred : term option} -> unit`
  — the `quickcheck_generator` analog
  (`.agent-files/source/abstract_generators.ML:29-58`): fabricate a
  `GenDatatype` over the pseudo-constructors; check each result type
  is `ty` with `TFree`-style arguments; self-recursion supported,
  mutual not (parity). Store `pred` so the plan compiler (TASK_08) can
  prepend `Guard ⌜P x⌝` after each `Gen x` at that type — expose a
  lookup `predicate_of : hol_type -> term option`.

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section: cardinalities (`bool` 2, `rf3` 3, `word8` 256,
  `rf2 # bool` 4, `bool → bool` 4, `word8 → bool` NONE (over cap),
  `num` NONE); `enumerate` on `bool`, `rf3`, `rf2 # bool` (4 terms),
  `bool → rf2` (4 UPDATE-chain graphs — check they EVAL correctly on
  both inputs); `register_generator` with both-NONE raises; an
  `abstract_generator` call fabricates a GenDatatype and
  `predicate_of` returns the pred.

## Acceptance criteria

- Services + registries behave per spec on the selftest cases; green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_06 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
