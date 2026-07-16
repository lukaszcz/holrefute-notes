# TASK_03 — Refute_Extract: type and constant extraction

## Context

This task is one step of milestone M2 of the **Refute** project: a
HOL4 library `Refute` providing counterexample generation with feature
parity to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 (complete) delivered the QC backend on the
computeLib/EVAL substrate. M2 delivers the fast substrates: the
substrate seam redesigned so substrate (compute/cv/native) is
orthogonal to strategy (exhaustive/random); one unified PRNG so the
same seed yields bitwise-identical candidate streams on every
substrate; `Refute_Extract` (HOL→SML) plus the native in-process
substrate (target ≥10⁵ tests/sec); the cv substrate on the kernel's
`Thm.compute` with a full snapshot/revert protocol; `Auto` substrate
selection; and a substrate conformance suite. **Hard invariant
(owner):** no Refute-originated definition may ever remain in a user's
theory, on any path — revert fully or report `Inapplicable`, never
leak. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M2.md` (M2 — **read it before starting**); primary
evidence in `.agent-files/research/m2-*.md` (extraction assets:
`m2-hol4-extraction-assets.md`).

All work must be a step toward these goals, but the ultimate plan
goals are NOT acceptance criteria for this task — only the criteria
below are.

## Dependencies

- TASK_01 (seam types exist; extraction consumes `Refute_Eval.plan`).

## Objective

First half of PLAN_M2.md §13 step 3: `Refute_Extract.sml` — the HOL→SML
extractor's type and constant layers (§7.1-§7.3). Generators and plan
compilation are TASK_04. EmitML is the *reference* for dispatch and
printing decisions, not a dependency; nothing file-based is reused.

## Specification

1. **Module + interface** (§7.1): `Refute_Extract.sml` with
   `exception NotExtractable of string list` and the `extraction`
   record type; `extract_tests` may be a stub raising
   `NotExtractable` until TASK_04 completes it. Expose the type/
   constant layers so unit tests can drive them directly.
2. **Minimal `Refute_EvalSML.sml`**: for now only
   `exception Stuck of string` (generated code references
   `Refute_EvalSML.Stuck`; the full harness is TASK_05).
3. **Type compilation** (§7.2, minor decisions 3 and 13): per-goal-set
   environment `hol_type -> ml_ty`; num/int → `IntInf.int`, char →
   `Char.char`, string → `String.string`, bool, `one` → `unit`, pairs
   → tuples, `option`/`list` native, function types → arrows;
   `:'a word` with concrete `dimindex` (via `fcpLib.index_to_num`) →
   `IntInf.int` + width constant, every operation reduced mod 2ⁿ;
   TypeBase datatypes (incl. records and the `rf` enums) → generated
   `datatype` declarations, mutual-recursion SCCs emitted as
   `datatype … and …` in dependency order; per-type structural
   `eq_ty : ty -> ty -> bool` generated alongside (no SML polymorphic
   equality); HOL `=` at a function type only with enumerable domain
   (pointwise), else `NotExtractable`; anything else (`real`,
   quotients, abstract/custom-generated types) ⇒ `NotExtractable`.
4. **Constant compilation** (§7.3), in dispatch order: (a) primitive
   table — num/int arithmetic and orders on `IntInf` (num `-`
   truncated; `int_div`/`int_mod` floor = `IntInf.div/mod`, NOT
   `quot/rem`), word ops mod-2ⁿ (signed via msb split), char/string
   ops, bool connectives, `COND`, `LET`; ConstMapML's mining list
   (m2-hol4-extraction-assets §1.3) is the checklist for what must be
   primitive; HOL-unspecified points (`DIV`/`MOD` by zero etc.) raise
   `Stuck`; (b) `DefnBase.lookup_userdef` STDEQNS equations,
   `lookup_indn` kname list for mutual groups (`fun … and …`), clause
   order preserved, missing cases = absent clauses (SML `Match`),
   non-constructor patterns ⇒ `NotExtractable`; (c) TypeBase for case
   constants, constructors (uncurried), record accessors/updates;
   (d) compset fallback: `RRules` in equational constructor-pattern
   form only; `Conversion` entries not in the table ⇒
   `NotExtractable`; never use lazyfied rules or `set_skip` entries.
5. **Term forms in RHSs** (§7.3): `if`/`let` (incl. paired), TypeBase
   `case`, λ (incl. paired), literals, full higher-order application.
   Reserved-word escaping per EmitML's `fix_reserved`. Generated
   source strings mind the 80-column rule via concatenation.

## Verification

Extraction golden checks in selftest (§11.3, driven directly): a
selftest-local `PolyML.compiler` helper (quiet compile of a generated
structure + result via a hook ref — may be promoted into
`Refute_EvalSML` by TASK_05) runs extracted versions of small
hand-picked functions — list append/rev/map, a recursive datatype
function, num/int arithmetic incl. subtraction/div/mod edge points, a
word op, a record accessor/update, a paired-let/case function — and
compares against EVAL on a grid of inputs; `DIV 0` raises `Stuck`; an
inexhaustive match raises `Match`; a non-extractable constant reports
`NotExtractable` with a useful reason.

## Acceptance criteria

- Type + constant layers implemented per spec; golden checks green in
  selftest; `Holmake` + `./selftest.exe` green at
  `HOLSELFTESTLEVEL=2`.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m2/PROGRESS.md`: mark TASK_03 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
