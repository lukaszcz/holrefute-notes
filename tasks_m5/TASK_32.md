# TASK_32 — Docs 1: `Manual/Description/Refute.smd` chapter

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

TASK_31 (all M5 features landed — the chapter documents final
behavior).

## Objective

The Description-manual chapter (PLAN_M5 §3 Documentation, §1
item 6): `Manual/Description/Refute.smd`, nested under
`libraries`.

## Steps

1. Read PLAN_M5 §3 (Documentation bullets), §9 (config surface —
   the chapter documents it, including the reserved
   `use_subtype`/`allow_function_inversion` annotations and the
   now-live `depth`);
   `research/m5-frontend-polish.md` §3;
   `.agent-files/tasks_m5/NOTES_smartgen_reach.md` (TASK_12's
   examples feed the chapter).
2. Chapter content: overview, the entry points (`refute`,
   `refute_goal`, `REFUTE_TAC`, `quickcheck`, `nitpick`,
   `try_refute`, `find_unused_assms`), backends and racing
   (weights 20/30/40/50), certification story (incl. the `certify`
   opt-out and MF-vs-QC labeling), config surface, registration
   API, limitations/deferrals. Static transcripts, HolSmt-style —
   **no executed `repl` blocks** (the polyscripter heap story for
   the Refute heap is unverified; recorded decision).
3. Wiring: one indented line in `Manual/Description/chapters.txt`
   (nested under libraries) + one `\input{Refute}` block in
   `libraries.smd` (:2773-2781 precedent); wildcard pickup is
   automatic (Manual/Description/Holmakefile:48).
4. Build the manual (or at minimum the smdpp/check gates available
   without a full LaTeX run) and fix fallout.

## Out of scope

Help Docfiles (TASK_33); README refresh (TASK_34).

## Acceptance criteria

- Chapter present, wired, and accurate against the landed
  behavior; static transcripts verified by hand against a live
  session; manual build (or its smd gates) green.
- h4pedant clean on touched files.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Documentation), §9.
- `.agent-files/research/m5-frontend-polish.md` §3.
- `Manual/Description/chapters.txt`, `libraries.smd` (:2773-2781),
  an existing HolSmt-style chapter as the template.
