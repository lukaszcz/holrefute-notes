# TASK_10 — SmartGen 3: `Enum` node, enumerator compilation, native substrate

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

TASK_09 (mode inference).

## Objective

Make smart generators fire end-to-end on the native substrate
(M5-D6 pipeline steps 2–4 native half): the `Enum` plan node,
enumerator compilation to the internal CPS form, the `compile_plan`
trigger, and the NativeSML `Enum` case. Compute/cv answer
`Inapplicable` on Enum-bearing plans **temporarily** (TASK_11
replaces this).

## Steps

1. Read PLAN_M5 M5-D6/D7, §3 (fuel knob, payloads, failure
   reporting), §5.1–5.2, §9;
   `research/m5-smart-generators.md` (compilation sections);
   `.agent-files/source/Quickcheck_Exhaustive.thy` (:674-690
   `pos_bound_cps`).
2. `Refute_Eval`: add `Enum of {rel : term, mode : mode, ins : term
   list, outs : term list, cont : plan}` to the plan datatype.
3. Enumerator compilation in `Refute_SmartGen`: per needed
   (relation, mode), a depth-fueled enumerator program in an
   internal CPS form mirroring `pos_bound_cps` (clause =
   `single inp >>= case-match >>= premise-chain`, unioned —
   predicate_compile core:707-784, 959-1021 shape, via the research
   doc). Solution order fixed at plan time (clause order + chosen
   premise order) — the three-substrate lockstep-determinism law
   must hold by construction. Per-(relation, mode) session cache.
4. Trigger in `compile_plan`'s assumption loop
   (Refute_QC.sml:74-131): a premise triggers when its head is
   fixpoint-registered (`fixpoint_group_of_const`) or
   Horn-recognized. `Enum` replaces the `default ()` Gen+Guard
   fallback (:80-81) for affected premises; all-input modes stay
   plain `Guard`s; non-triggering premises unchanged;
   `optimise_equality`'s `Bind` (:83-98) and `Split` (:100-117) are
   subsumed for the affected prefix.
5. Flags/knobs (§9): `smart_generators : bool` (default true) —
   on mode-analysis failure fall back silently to the current
   Gen+Guard plan, reason recorded at verbosity ≥ 2, never an
   error; the reserved qc `depth` field (default 10) becomes the
   Enum fuel — a per-plan constant, no extra outer loop, the
   existing `(card, size)` schedule unchanged. `Enum` outputs bind
   plan variables exactly like `Gen`/`Bind` (no `(bool × term
   list)` protocol).
6. NativeSML: emit the recursive CPS enumerator directly.
   Compute/cv: `Enum`-bearing plans → `Inapplicable` (temporary,
   marked with a comment referencing TASK_11).
7. Tests: native end-to-end on a `Hol_reln`-premise goal (Genuine +
   cert via the unchanged `record_candidate` path); silent fallback
   when mode analysis fails; `smart_generators := false` restores
   the old plans; fuel knob respected.

## Out of scope

Compute/cv Enum compilation, conformance, hygiene (TASK_11);
payoff pins and reach probe (TASK_12).

## Acceptance criteria

- `Enum` fires on native for a relation-premise goal; candidates
  flow through `record_candidate` → certification unchanged.
- Fallback, flag-off, and fuel tests green; compute/cv cleanly
  `Inapplicable` on Enum plans (pinned as temporary).
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D6/D7, §3 (Smart generators), §5, §9.
- `.agent-files/research/m5-smart-generators.md`.
- `.agent-files/source/Quickcheck_Exhaustive.thy` (:674-690).
- `src/HolRefute/Refute_QC.sml` (:74-131 compile_plan),
  `Refute_Eval.sig` (plan datatype), `Refute_EvalSML.sml`
  (plan compilation).
