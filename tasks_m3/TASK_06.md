# TASK_06 — Refute_Forl part 2: Kodkodi output parser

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

TASK_05 (Refute_Forl AST/serializer in place).

## Objective

Add the Kodkodi output parser to `Refute_Forl.sml` plus JVM-free
transcript tests (PLAN_M3 §7, §13.1, minor decision 17).

## Steps

1. Read the output-parsing portion of
   `.agent-files/source/kodkod.ML` and
   `.agent-files/research/m3-forl-kodkod.md` §§4–5, §7.3.
2. Port the parser: markers, the instance grammar, `strip_blanks`,
   UNSAT-before-SAT ordering. Hand-rolled ~40-line recursive
   descent over `char list` (no Scan library in HOL4 — verified in
   the report). Wrap `Lib.index`'s raising behavior where Isabelle
   expects `~1`.
3. Port the stderr `first_error` line filter verbatim (minor
   decision 11) as a pure function (the launcher wires it later).
4. Capture-or-hand-craft Kodkodi output transcripts into
   `src/HolRefute/tests/` covering: SAT with instance, UNSAT,
   timeout, error, and a batch with mixed outcomes (PLAN_M3 §13.1).
   If the prepared host's Kodkodi is available (see PLAN_M3 §0 —
   `kodkodi` on PATH; no network, install nothing), you may generate
   real transcripts with the standalone launcher and check them in;
   otherwise transcribe from the report's documented grammar.
5. Selftest section: parse each transcript, assert the structured
   outcomes (tuples, solution counts, error text through
   `first_error`).

## Out of scope

Launcher/subprocess lifecycle, batching, cache, `is_configured`,
`Refute_ForlSat` (TASK_07).

## Acceptance criteria

- Parser transcript tests pass without a JVM ("parser tests run
  without a JVM" — PLAN §5 requirement quoted in PLAN_M3 §13.1).
- `Holmake` succeeds; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/source/kodkod.ML` (parser region).
- `.agent-files/research/m3-forl-kodkod.md` §§4–5, 7.3.
- `.agent-files/PLAN_M3.md` §7, §13.1, minor decisions 11, 17;
  §0 if generating live transcripts.
- `src/HolRefute/Refute_Forl.sml` (current state).
