# TASK_25 — README, PLAN bookkeeping, full build, acceptance sweep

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
task-specific acceptance criteria below gate completion. (This
final task is the one place where the §15 exit list IS the
checklist — via step 4 below.)

## Depends on

TASK_24.

## Objective

Close out M4 (PLAN_M4 §14 step 12): documentation, PLAN
bookkeeping, the full-tree build (which also back-fills CoIndDefLib
registrations across the tree), pedant, and a systematic sweep of
the §15 acceptance criteria.

## Steps

1. README (`src/HolRefute/README.md` or the existing doc file):
   document the M4 surface — the new options and their defaults
   (§11 table), the registration APIs (`register_codatatype`,
   `register_quotient`, `register_typedef`), the Kodkodi setup
   references, known limitations (hand-rolled gfp, unregistered
   typedefs → Unknown, `rat` unregistered, M5 deferrals per §1).
   No references to `.agent-files/` in committed docs.
2. PLAN bookkeeping: mark M4 progress in `.agent-files/PLAN.md`
   §4; apply the recorded PLAN §3.5 amendment (`stream` dropped
   from the codata registration list, M4-D8); record the M5
   follow-ups named by the plan (narrowing, smart generators,
   `find_unused_assms`, `lbtree`/`path`, harvesting,
   `merge_type_vars`, frac/`rat`, `inv`/`O` mono follow-up).
3. Full build: `bin/build -t --seq=tools/sequences/upto-parallel`
   green (this rebuild also gives every `Hol_coreln` in the tree
   its registry entry); confirm non-Poly builds unaffected (no
   new compile-time surface outside guarded dirs).
4. Acceptance sweep against PLAN_M4 §15, item by item: corpus
   green at level 2 with re-baselined verdicts + cert coverage;
   Mono_Nits JVM-free; block fusion + smart finitization pins;
   wf/unroll/star/mutual/coinductive demos; the codata and
   binary-int and multi-model exit lines; all-M3-preserved checks
   (full selftest, QC byte-identical, JVM-free suites without
   Kodkodi, `theory_tests` zero-delta, no oracle tags). Record
   the sweep result per item in the commit message or a short
   `.agent-files` note.
5. `tools/h4pedant` clean over the touched tree.

## Out of scope

Any new feature work. If the sweep finds a §15 gap, file it back
into PROGRESS.md as a reopened task rather than fixing it silently
here (unless the fix is trivial and local).

## Acceptance criteria

- README + PLAN bookkeeping committed (no `.agent-files`
  references in committed docs).
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  h4pedant clean; unconfigured (no-Kodkodi) selftest sweep green.
- The §15 item-by-item sweep documented, with every item either
  green or reopened as a tracked task.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §1, §11, §15.
- `.agent-files/PLAN.md` §3.5, §4.
- `src/HolRefute/README.md` (existing doc), the M3 close-out
  commit for format precedent (`git log` around PLAN_M3 §16).
