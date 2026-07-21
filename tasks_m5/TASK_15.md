# TASK_15 — Narrowing 3: core types, refinement algebra, shapes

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

TASK_14 (lazy mode exists; sequencing within the track).

## Objective

Create `src/HolRefute/Refute_Narrow.sml` with the engine-neutral
core (PLAN_M5 §4.2 items 1 + parts of 4): shape/term types, the
refinement algebra, shape derivation from generator specs, and the
`total` grounding primitive.

## Steps

1. Read PLAN_M5 §3 (Numeric/base types D10, Recursion under
   function types D9, Engine placement), §4.2;
   `research/m5-narrowing.md` §3, §5.5;
   `.agent-files/source/Narrowing_Engine.hs` (:14-29).
2. Core types (strict transliterations): `narrowing_type`
   (sum-of-products to depth d, computed from
   `Refute_Gen.spec_of`'s constructor lists — no logical class
   instances, generation is meta-level), `narrowing_term` with
   positions, `refine`/`refineList`/`new` (Engine 14-23), `total`
   minimal completion (Engine 27-29 — dead upstream, live here for
   TASK_20's grounding).
3. Shape derivation: `num`/`int`/`char`/small words via
   `Refute_Gen.spec_of`'s `GenNum`/`GenEnum`, encoded as flat
   whole-value suspensions (`around_zero` semantics,
   Quickcheck_Narrowing.thy:263-301). Recursion under function
   types ⇒ `Inapplicable` naming the offending type (parity,
   narrowing_generators.ML:173-189). Add any needed helpers to
   `Refute_Gen.sml`.
4. Restructure the `treeOf`-style `f undefined` spine walks to
   thread a dummy `Narrowing_variable` (m5-narrowing §3.6) — Poly/ML
   is strict, the Haskell trick does not port directly.
5. Holmakefile stanza for the new module.
6. Unit tests (§11.1, JVM-free, always run): refinement/position
   algebra, `total` grounding, shape derivation for a datatype /
   `num` / an enum type; the function-type `Inapplicable` message.

## Out of scope

Both engine drivers (TASK_16/17), prenexing, backend registration.

## Acceptance criteria

- Core types + refinement algebra + shape derivation + `total` in
  `Refute_Narrow.sml`, unit-tested without any backend wiring.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (narrowing minor decisions), §4.2.
- `.agent-files/research/m5-narrowing.md` §3, §5.5.
- `.agent-files/source/Narrowing_Engine.hs`,
  `Quickcheck_Narrowing.thy` (:263-301),
  `narrowing_generators.ML` (:173-189).
- `src/HolRefute/Refute_Gen.sml` (spec_of, GenNum/GenEnum).
