# TASK_12 — SmartGen 5: smart-payoff pins + corpus reach probe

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

TASK_11 (all three substrates live).

## Objective

Close out the smart-generator track: the end-to-end smart-payoff
pin (§11.2) and the corpus reach probe (§3, m5-smart-gen OPEN 3 —
a task, not a decision).

## Steps

1. Read PLAN_M5 §3 (corpus reach probe), §11.2, §13.2.
2. Smart-payoff pins: goals with relation premises where
   generate-then-test at the same size budget finds nothing but
   `Enum` finds the counterexample. At least one `Hol_reln` case
   and one Horn-function case; pinned at the appropriate selftest
   level.
3. Corpus reach probe: grep the selftest + distribution corpora
   (the ported corpus suites in `src/HolRefute/tests`/selftest and
   the wider examples the earlier milestones drew from) for goals
   with `Hol_reln`/Horn premises reachable by `REFUTE_TAC`. Record
   the findings as a short note —
   `.agent-files/tasks_m5/NOTES_smartgen_reach.md` — listing
   candidate doc examples and any goals worth adding to the
   selftest needle set; add the worthwhile ones.
4. Verify the M5 §13.2 exit bullets for this track are all now
   satisfiable: conformance (TASK_11), hygiene (TASK_11), payoff
   pin (here), reach probe recorded (here — the docs task consumes
   it).

## Out of scope

Docs prose (TASK_32/33 consume the reach note).

## Acceptance criteria

- Smart-payoff pins green (Enum finds, generate-then-test at equal
  budget does not).
- Reach-probe note written with concrete goal citations; any
  adopted needle goals green in the selftest.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (reach probe), §11.2, §13.
- `.agent-files/research/m5-smart-generators.md` (OPEN 3).
- `src/HolRefute/selftest.sml` (corpus suite layout),
  `src/HolRefute/tests/`.
