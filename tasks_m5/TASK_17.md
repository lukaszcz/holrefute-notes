# TASK_17 — Narrowing 5: PNF engine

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

TASK_16 (plain engine + prenexing in place).

## Objective

The PNF (prenex-normal-form) narrowing engine — the harder of the
two (PLAN_M5 §4.2 item 3, §14 first risk): three-valued refinement
trees with the potential flag threaded through.

## Steps

1. Read PLAN_M5 §3 ("Genuine/potential on the PNF path" D8), §4.2
   item 3, §14 (risk + fallback);
   `research/m5-narrowing.md` §3 (PNF sections);
   `.agent-files/source/PNF_Narrowing_Engine.hs` (:44-112 driver,
   :211-264 extraction) — the Haskell is the executable spec;
   transliterate strictly.
2. Port `Tree`/`find`/`update`/`refine_tree`/`refute` (PNF 44-112)
   over the three-valued truth type, and the extraction functions
   `termlist_of`/`alltermlist_of`/`exampleOf` (PNF 211-264).
3. Deviation (decided, D8): Isabelle's collapse of
   potential→genuine (narrowing_generators.ML:472, 479) is **not**
   reproduced — carry a potential flag through the tree in
   `Truth`'s `Eval` payload. The deviation is downgrade-only
   relative to Isabelle.
4. Depth: shape construction uses the loop depth uniformly
   (TASK_16's semantics) — no hard-wired 100.
5. Unit tests (§11.1): the three-valued connective tables with the
   `U∧X=X` / `U∨X=U` asymmetry pinned; tree update/refine goldens;
   `refute` on hand-built existential/universal prefixes (hit with
   witness terms, exhaustion, potential-flag propagation — a
   stuck-eval inside an existential yields a potential-flagged
   result, never a clean genuine).

## Out of scope

Backend wiring, HOL-term reconstruction of hits, certification
(TASK_18/20/21).

## Acceptance criteria

- PNF engine + extraction unit-tested standalone; truth tables and
  tree goldens pinned; potential flag demonstrably propagates.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3, §4.2, §14.
- `.agent-files/research/m5-narrowing.md` §3.
- `.agent-files/source/PNF_Narrowing_Engine.hs`,
  `narrowing_generators.ML` (:472, :479 — the collapse NOT ported).
- `src/HolRefute/Refute_Narrow.sml` (as left by TASK_16).
