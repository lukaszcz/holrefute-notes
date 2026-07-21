# TASK_08 — SmartGen 1: Horn recognizer + intro conversion

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick/Quickcheck-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends, M3 the Kodkod model-finder (MF) core, M4 full Nitpick
depth. M5 — specified in `.agent-files/PLAN_M5.md` — completes
parity: (1) native narrowing engines (plain + PNF) with
certification of hits; (2) smart generators — mode inference over
`Hol_reln`/Horn premises compiled to `Enum` plan nodes on all three
substrates; (3) bounded-num quantifier rewrites + the λ-gate
relaxation; (4) deferred MF parity (lbtree/path codatatypes, lazy DB
harvest, merge_type_vars, Frac/rat, inv/O coverage); (5) front-end
polish (`find_unused_assms`, `try_refute`, `certify`/`quiet`);
(6) documentation. Hard invariant (PLAN.md §0.1): Refute defines
nothing at runtime. M5 exit criteria are PLAN_M5 §13.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_07 (seam step done; smart-gen track opens — PLAN_M5 §12
step 4).

## Objective

Create `src/HolRefute/Refute_SmartGen.sml` with its first layer:
the Horn-shaped-equation recognizer and the syntactic conversion to
intro-rule triples (M5-D7 and its §3 detail). No consumer yet —
`compile_plan` is untouched.

## Steps

1. Read PLAN_M5 M5-D7, §3 (Horn recognizer detail), §5.2, §11.2;
   `research/m5-smart-generators.md` (recognizer sections).
2. Recognizer: an equation set qualifies iff every equation has the
   shape `p pat₁ … patₙ = rhs` with `rhs` a conjunction of atoms
   (relation/predicate applications, equalities, `T`/`F`), patterns
   constructor-built, and the equation set exhaustive per the
   stored case theorem. No definitions are ever created (PLAN §0.1
   invariant). Full function flattening is explicitly out of scope
   (only the Horn slice — M5-D7).
3. Conversion to intro triples is purely syntactic, producing the
   same triple shape the existing `Hol_reln` intro table uses
   (Refute_ModelFinder_HOL.sml:1160-1224), and is cached alongside
   that table (session-level ML state).
4. New `.uo` stanza in the Holmakefile; module header comment
   stating scope (Horn slice only).
5. Unit tests (§11.2): `ALL_DISTINCT`/`SORTED`-class equation sets
   accepted with correct triples; non-Horn equation sets rejected
   (recognizer returns NONE — the eventual consumer falls back to
   guards).

## Out of scope

Mode inference (TASK_09); `Enum`, plan compilation, any trigger
integration (TASK_10).

## Acceptance criteria

- Recognizer + conversion + cache in `Refute_SmartGen.sml`,
  compiled into the build; zero behavior change elsewhere.
- Acceptance and rejection unit tests green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D7, §3 (Horn recognizer), §5, §11.2.
- `.agent-files/research/m5-smart-generators.md` (recognizer +
  trigger sections).
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (:1160-1224 intro
  table — triple shape and cache conventions).
