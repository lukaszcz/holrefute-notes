# TASK_06 — `Refute_Unused` (find_unused_assms analog)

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

TASK_05 (`quiet` in place; sequencing for selftest edits).

## Objective

New module `src/HolRefute/Refute_Unused.sml` (PLAN_M5 §3 items
1.a–1.e, §8): the `find_unused_assms` analog, re-exported through
`Refute`.

## Steps

1. Read PLAN_M5 §3 (find_unused_assms 1.a-1.e + Algorithm), §11.5;
   `research/m5-frontend-polish.md` §1;
   `.agent-files/source/find_unused_assms.ML` (:48-65 is the
   algorithm core).
2. Exact algorithm port: droppable singles first, then the
   level-wise monotone closure grown only from droppable singles,
   reported as the maximal antichain.
3. Recorded deviations (implement as decided, do not re-litigate):
   `Unknown` and timeout probes count as **not droppable** and are
   reported in a skipped count; probe set is QC-only by default
   (the `Refute.quickcheck` backend selection — exhaustive+random),
   full registry opt-in via the passed config; probes run with
   `abort_potential` + quiet; sequential (cv-bracket safety); HOL4
   implications indexed as written (no ∧-splitting).
4. Interface: three functions — over `DB.thms`, a theory segment,
   and a single theorem. Thin facade re-export through
   `Refute.sig`/`.sml`. New `.uo` stanza in the Holmakefile.
5. Tests (§11.5): a fixture theory with known-droppable and
   known-needed assumptions; the antichain result pinned; the
   skipped-count reporting pinned.

## Out of scope

Parallel probing (recorded as sequential in M5); docs entries
(TASK_33).

## Acceptance criteria

- `Refute_Unused` with the three-function interface, exact
  algorithm, and all recorded deviations; re-exported.
- Fixture tests green (droppable/needed/skipped-count).
- `Holmake` (new stanza included) + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (find_unused_assms), §8, §11.5.
- `.agent-files/research/m5-frontend-polish.md` §1.
- `.agent-files/source/find_unused_assms.ML`.
- `src/HolRefute/Refute.sml` (quickcheck backend selection,
  facade conventions), `Holmakefile`.
