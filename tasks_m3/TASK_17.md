# TASK_17 — Refute_ModelFinder_Model: reconstruction + certification protocol

## Context

HolRefute (`src/HolRefute/`) brings Isabelle-style counterexample
search to HOL4. M1/M2 delivered the Quickcheck (QC) backends. M3 —
specified in `.agent-files/PLAN_M3.md` — adds the model-finder (MF)
backend core: the complete HOL → nut → FORL → Kodkodi → model →
counterexample pipeline ported from Isabelle's Nitpick. M3 exit
criteria (PLAN_M3 §16): MF refutes the classic Nitpick demo corpus
(certified Genuine where executable); JVM-free suites green without
Kodkodi; QC behavior byte-identical to M2 when Kodkodi is absent;
zero runtime theory mutation; full build green.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_16 (end-to-end translation producing parsed instances).

## Objective

Create `src/HolRefute/Refute_ModelFinder_Model.sml` (nitpick_model.ML port):
structured model reconstruction, markers, atom naming, evals — and
the §3.8 certification protocol as reusable functions — per
PLAN_M3 §10, minor decisions 8, 32–34, M3-D5.

## Steps

1. Read `.agent-files/source/nitpick_model.ML` in full;
   `.agent-files/research/m3-model.md` in full; PLAN_M3 §10,
   decisions 8, 32–34.
2. `term_for_rep` over all five reps; datatype reconstruction from
   discr/sel tuples; `UPDATE`-chain functions
   (`combinSyntax.mk_update`); insert-chain sets; unary nat/int atom
   decoding.
3. Markers per M3-D5/decision 33 (via `Refute_ModelFinder_Names`): `?` for
   unknown *and* `undefined` (rep `Any`); keep the `?` vs `_`
   distinction visible; no `make_map`/option-range polishing; check
   printer behavior for a variable literally named `"_"` and use the
   `…` → `"..."` ASCII fallback as needed; atom numbering
   per-reconstruction; `atoms` config override honored.
4. `reconstruct` returns
   `{bindings, evals, skolems, consts, types, codatatypes_ok}`
   (`codatatypes_ok = true` in M3). Skolem values display-only,
   never in `bindings` (decision 32).
5. evals per decision 34: `refute$eval<j>` reserved variables;
   EVAL-recomputed value replaces the model-decoded one on
   successful certification, falling back to model decode.
6. Certification protocol (§3 decision 8) as functions the driver
   will call: certifiability test (executable + closed marker-free
   bindings; `_`-marker function bases replaced by `ARB` on the
   certification copy only), `Refute_Cert.certify` invocation, the
   Certified/Discarded/sound/unsound verdict mapping including
   `genuine_means_genuine`'s M3 collapse and the QuasiGenuine
   "Try again with …" reason hints.
7. Formatter extensions in `Refute_Core` (§10, decision 32): MF
   header with `substrate = "kodkod"`, scope line, markers, optional
   "Types:"/"Skolem constants:"/"Constants:" blocks gated by
   `show_types`/`show_skolems`/`show_consts`; generalize the
   no-counterexample wording per decision 6.
8. Unit tests: term_for_rep goldens on fixed rep/tuple inputs
   (datatype, function via UPDATE chain, set, nat/int atoms,
   markers); certifiability-rule cases; formatter snapshots.

## Out of scope

The scope/batch driver loop and verdict-to-outcome mapping in the
race (TASK_18).

## Acceptance criteria

- Model/formatter/certification unit tests pass JVM-free; full
  selftest green.
- `Holmake` succeeds; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/nitpick_model.ML` (full).
- `.agent-files/research/m3-model.md` (full).
- `.agent-files/PLAN_M3.md` §10, decisions 6, 8, 32–34.
- `src/HolRefute/Refute_Cert.sml`; formatter region of
  `Refute_Core.sml`.
