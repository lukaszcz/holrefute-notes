# TASK_09 — Binary ints end-to-end + `binary_ints`/`bits` unlock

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

TASK_08.

## Objective

The backend half of binary integers (PLAN_M4 §6 third bullet, §14
step 6 second half): scope rows, the nut/kodkod word translation
cases, `check_bits`, model decoding, serializer goldens; unlock
`binary_ints` (smart `NONE`) and `bits` (`[1..10]`, `max_bits` 31).

## Steps

1. Read PLAN_M4 §6 (binarize bullet, backend half), §11;
   `research/m4-preproc.md` §4 (backend regions);
   `.agent-files/source/nitpick_kodkod.ML` (word to_r cases),
   upstream `kodkod.ML` 83–95 (`check_bits`), `nitpick_model.ML`
   (`value_of_bits`), `nitpick_scope.ML` (bit rows).
2. Scope: bit-type cards = `min(max_bits = 31, bits)`, signed +1;
   word types ride the nat/int card rows; `bits` recovered per
   scope; bit types asymmetric non-data.
3. Nut layer: the M4 word cases un-stubbed — recognition of the
   TASK_08 reserved-variable constants (via `original_name`)
   producing the word nut ops.
4. Kodkod: the `m4_translation` to_r sites for word
   Num/Suc/Add/Subtract/Multiply/Divide/NatToInt/IntToNat/Less over
   the already-ported FORL int machinery
   (`pow_of_two_int_bounds`, `SetSum`, `Bits`, `IntReg`,
   `FormulaLet`); overflow = guarded undefinedness (empty
   comprehension under `Opt` reps), never wraparound; `check_bits`
   ported (missing in M3); `bit_width = bits + 1`.
5. Model: `value_of_bits` decoding (the `bitword` name never
   surfaces — decoding erases it).
6. Config: `binary_ints` `SOME false → NONE` (smart), `bits`
   `[0] → [1..10]`; guards deleted; guard-list pin updated.
7. Tests (§13.1): serializer goldens extend to binary-int problems
   (`int_bounds`, `IntReg`/`Bits`); end-to-end Kodkodi-gated pins —
   a unary/binary agreeing pair (Integer_Nits style) and a
   `bits = 9` overflow pin (also listed as a §13.2 supplement —
   land it here with the feature); smart-trigger firing on a
   restatement-covered goal.

## Out of scope

The full Integer_Nits corpus group (TASK_22); `need` pinning
machinery (TASK_18).

## Acceptance criteria

- Word translation cases live; `check_bits` enforced; overflow
  semantics pinned (guarded undefinedness).
- Serializer goldens byte-exact JVM-free; gated end-to-end pins
  green on the prepared host.
- Unlocks paired with tests; M3 corpus verdicts unchanged.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` §6 (binarize backend half), §11.
- `.agent-files/source/nitpick_kodkod.ML` (word cases),
  `kodkod.ML` 83–95, `nitpick_model.ML` (value_of_bits),
  `nitpick_scope.ML` (bit rows).
- `.agent-files/research/m4-preproc.md` §4.
- `src/HolRefute/Refute_ModelFinder_Scope.sml`,
  `Refute_ModelFinder_Nut.sml`, `Refute_ModelFinder_Kodkod.sml`,
  `Refute_ModelFinder_Model.sml`.
