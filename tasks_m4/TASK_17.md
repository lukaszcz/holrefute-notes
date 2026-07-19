# TASK_17 — Quotients + typedefs + theory-hygiene pair (M4-D9)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends; M3 the model-finder (MF) Kodkod core. M4 — specified in
`.agent-files/PLAN_M4.md` — delivers full Nitpick depth: the
monotonicity calculus with datatype finitization, native type
variables in the MF backend, the specialize/box/binarize
preprocessing passes, (co)inductive predicates (wf check, unrolling,
star trick, mutual groups), codatatypes with bisimulation, quotients
and typedefs, `need`/`whack`, incremental multi-model, `format`, and
the ported `Nitpick_Examples` acceptance corpus. Hard invariant
(PLAN §0.1): Refute defines nothing at runtime — fabricated
constants/types use the reserved-name discipline, registrations are
session-level ML state, theory content is static in `refuteTheory`
only. M4 exit criteria are PLAN_M4 §15.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_16.

## Objective

Quotient and typedef support (PLAN_M4 §8 last two bullets, §14
step 9): `register_quotient`/`register_typedef` APIs, the
`Quot`/`quot_normal` encoding, the unregistered-typedef detection
guard (refuse-rather-than-lie), displays, and the §13.4
theory-hygiene test pair.

## Steps

1. Read PLAN_M4 §2 (M4-D9), §8 (quotient/typedef bullets), §13.4,
   minor decisions 30, 32, 33;
   `research/m4-codata-quot-typedef.md` §2, §3, §7 Q4/Q5/Q6(ii);
   `.agent-files/source/nitpick_hol.ML` (quot/typedef axiom
   regions).
2. Quotients (minor decision 32): `register_quotient` over the
   existing record shape; totality from the `equiv_thm` shape —
   total `∀x y. R x y = (R x = R y)` ⇒ `partial = false`, bare
   `⊢ QUOTIENT R abs rep` ⇒ default `partial = true` (deviation
   comment: sound, extra axiom merely redundant). `rat` NOT
   registered by default. `is_quot_type` via the registry; `Quot`
   as the nonfree constructor; unfold rewrites (abs fun ↦
   `λr. Quot (qn r)`, rep fun ↦ `sel0$Quot`, typedef-Abs/Rep into
   quot types per the report's table);
   `optimized_quot_type_axioms` (4 axioms, `is_unknown`-guarded,
   partial ⇒ + `R sel_a sel_a`). `quot_normal` functions are
   reserved variables, one per abs type — `refute$qn$<ty>` (minor
   decision 30); guillemet-style display of abs values (ASCII
   fallback), `refute$qn` display name.
3. Typedefs (minor decision 33): `register_typedef {ty, abs, rep,
   absrep_thm}`; Abs as the nonfree single constructor,
   `Rep t ↦ sel0$Abs t` destruction; membership axiom
   `∀a. P (REP a)` (derivable from the bijections theorem) + the
   two inverse axioms as def axioms; univ typedefs (P = K T)
   recognized from the registered `absrep_thm`'s predicate — skip
   the membership axiom. Detection guard: Rep/Abs constants of
   *unregistered* typedefs (via the `<tyop>_TY_DEF` convention +
   signature shape) ⇒ `Unknown ["unregistered typedef <ty>:
   register with Refute.register_typedef"]`.
4. Facade: `register_quotient`/`register_typedef` join
   `register_codatatype`/`register_ersatz` in `Refute.sig`.
5. Theory hygiene (§13.4): a `theory_tests` pair running
   `register_codatatype` + `register_typedef` + a full MF
   invocation (wf check included) asserting a zero-delta export;
   a case pinning that Refute itself still writes nothing.
6. Tests (§13.1 + gated): registration validation;
   quotient/typedef axiom goldens; the guard test (unregistered
   typedef goal → Unknown with the exact message); a gated
   end-to-end quotient refutation and a registered-typedef
   refutation.

## Out of scope

DB-pattern typedef harvest and frac/ersatz-for-`rat` (M5
follow-ups); the Typedef_Nits corpus group (TASK_22).

## Acceptance criteria

- Both APIs registered and enforced; the unregistered-typedef
  guard returns the exact Unknown message; no spurious Genuine on
  unregistered-typedef goals.
- Axiom goldens + displays pass; hygiene pair asserts zero-delta.
- `Holmake` green; full selftest + theory_tests green;
  h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D9, §8, §13.4, minor decisions 30,
  32, 33.
- `.agent-files/source/nitpick_hol.ML` (quot/typedef regions).
- `.agent-files/research/m4-codata-quot-typedef.md` §2, §3, §7.
- `src/HolRefute/Refute_ModelFinder_HOL.sml`, `Refute.sig`,
  `Refute_ModelFinder_Model.sml` (display),
  `src/HolRefute/theory_tests/` (existing hygiene harness).
