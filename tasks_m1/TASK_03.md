# TASK_03 — Support theory `refuteScript.sml`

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

- TASK_02 (directory skeleton + Holmakefile exist).

## Objective

Write `src/HolRefute/refuteScript.sml` — theory `refute` — per
PLAN_M1.md §5 (support theory part 1).

## Specification

1. **Finite enum types** `rf1 … rf6`, cardinalities 1–6, defined with
   `EnumType.define_enum_type` (see `src/datatype/EnumType.sig:6-20`);
   constructor names `rf<N>_<i>` (e.g. `rf3_1, rf3_2, rf3_3`).
   Export TypeBase entries via `enum_type_to_tyinfo` (gives nchotomy,
   case, distinctness; ≤ 6 constructors ⇒ plain `distinct` theorems).
2. **Theorem-set registries** via `ThmSetData.export_list`
   (`ThmSetData.sig:68-75`; follow the pattern at
   `src/quotient/src/quotient.sml:3543-3580` — check the actual path
   with grep): settypes `"refute_simp"`, `"refute_psimp"`,
   `"refute_unfold"`, initial `[]`. These have no M1 consumers (MF
   backend, M3) — that is expected.
3. Nothing else — no Nitpick.thy-style scaffolding (boxes, bisim,
   ersatz); that is M3/M4 content.

Update the Holmakefile if the script needs anything beyond the
existing setup. The theory's parents must stay within standard
`bossLib` ancestry so plain `Holmake` builds it in this band (§5 build
note).

## Verification

- `bin/Holmake` in `src/HolRefute/` builds `refuteTheory` and the rest
  of the directory; `./selftest.exe` still exits 0.
- Add a short selftest section: `TypeBase.fetch` succeeds for
  `rf1 … rf6`; constructor counts are 1..6;
  `ThmSetData.current_data {settype="refute_simp"}` (and the other
  two) exists and is empty. Keep it in the incremental-section style
  established by TASK_02.

## Acceptance criteria

- Theory builds by plain `Holmake`; TypeBase entries present for all
  six types; the three settypes registered; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_03 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
