# TASK_08 — refuteScript part 3 + Refute_ModelFinder_Names (M3-D5)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. A hard
invariant: the MF backend performs **no runtime theory mutation** —
all theory content is static build-time ancestry, and all
pipeline-fabricated term elements are reserved free variables.
M3 exit criteria (PLAN_M3 §16) include certified-Genuine demos,
JVM-free suites green, QC byte-identical without Kodkodi, zero
theory footprint, full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_04 (Refute_ModelFinder_Util). Independent of the Kodkod bridge.

## Objective

Land the static theory additions (PLAN_M3 §12) and start
`src/HolRefute/Refute_ModelFinder_HOL.sml` with the `Refute_ModelFinder_Names`
fabricated-element module (M3-D5), plus naming-invariant unit tests.

## Steps

1. Read PLAN_M3 §2 row M3-D5, §8 (Names paragraph), §12, §13.1
   (naming invariants), minor decisions 20–21;
   `.agent-files/research/m3-nitpick-hol.md` §3.3, Q10, Q13.
2. `refuteScript.sml` part 3 (static, build-time only):
   `new_constant`s `unknown : 'a`, `is_unknown : 'a -> bool`,
   `safe_The : ('a -> bool) -> 'a`; `card'` ersatz definition;
   `Eps_psimp` analog (from `SELECT_AX`) into `refute_psimp`;
   case-unfold lemmas (`num`, `one`) and `list_size` simp into
   `refute_unfold`/`refute_simp`. Decide the
   `is_unknown unknown = T` characteristic theorem at implementation
   against nut's `IsUnknown` semantics (note the decision in a
   comment). Keep the `refute` theory ancestry cv-free and parents
   unchanged; extend the pinned-ancestry selftest only if a new
   ancestor proves necessary (none expected).
3. `Refute_ModelFinder_Names` (inside the new
   `Refute_ModelFinder_HOL.sml`): port
   Nitpick's prefix/`name_sep = "$"` discipline verbatim so
   `is_sel`/`is_skolem_name`/`sel_no_from_name`/`original_name`
   port 1:1. Reserved free-variable families: synthesized
   selectors/discriminators `refute$sel<n>$C`/`refute$is$C`, skolems
   `refute$sk<k>@<j>$x`, internal numerals; display markers `?`,
   `…`, `_`, fake atoms `a1,a2,…`. Smart constructors only — no
   theory footprint.
4. Variant-renaming pass renaming colliding goal variables first,
   and an invariant check that no reserved-prefix variable escapes
   into user-visible theorems; assert the reserved prefix absent
   from user goals at entry (PLAN_M3 §17 mitigation).
5. Unit tests (§13.1): prefix round-trips, variant renaming,
   no-escape check.

## Out of scope

Recognizers, tables, sel/discr synthesis (TASK_09/10). Any use of
the new constants by translation code.

## Acceptance criteria

- `refuteTheory` rebuilds; no new parents; existing theory tests
  green.
- Naming unit tests pass; full selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §2 (M3-D5), §8, §12.
- `.agent-files/research/m3-nitpick-hol.md` §3.3, Q10, Q13.
- `.agent-files/source/nitpick_hol.ML` (naming/prefix region only).
- `src/HolRefute/refuteScript.sml`, `Refute_Cert.sml` (marker
  precedent at line 39).
