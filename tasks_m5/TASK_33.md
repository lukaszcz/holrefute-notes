# TASK_33 — Docs 2: help Docfiles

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

TASK_32 (chapter exists; docs stay consistent).

## Objective

The help entries (PLAN_M5 §3 Documentation 3.b):
`help/Docfiles/Refute.<entry>.smd` for the public surface.

## Steps

1. Read PLAN_M5 §3 (Documentation), the landed `Refute.sig` (the
   authoritative public surface), and a couple of existing
   structure-qualified Docfiles as templates (e.g. HolSmt's or
   bossLib's).
2. Write: an umbrella `Refute.config` entry (the whole config
   surface, cross-referencing §9's fields including
   `certify`/`quiet`/`smart_generators`/`reorder_premises`/
   `allow_existentials`/`finite_functions`/`merge_type_vars`/
   `depth` and the reserved pair); individual entries for `refute`,
   `refute_goal`, `REFUTE_TAC`, `quickcheck`, `nitpick`,
   `try_refute`, `find_unused_assms`; and the `register_*` family
   (as grouped entries where natural).
3. Cross-link entries (SEEALSO) and the manual chapter.
4. Gates: polyscripter parse, AliasGen, smdpp check-html/refs —
   run whatever of the help-build pipeline is available locally
   and fix fallout.

## Out of scope

README/PLAN refresh and the final sweep (TASK_34).

## Acceptance criteria

- All listed entries present, accurate against `Refute.sig`, and
  passing the help-build gates (polyscripter parse, AliasGen,
  smdpp).
- h4pedant clean on touched files.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` §3 (Documentation), §9.
- `src/HolRefute/Refute.sig` (as landed).
- `help/Docfiles/` (existing `.smd` templates + build entry
  points).
