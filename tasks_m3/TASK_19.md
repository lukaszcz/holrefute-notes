# TASK_19 — MF acceptance corpus (Kodkodi-gated)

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

TASK_18 (end-to-end MF pipeline registered and working).

## Environment

Prepared offline Kodkodi host per PLAN_M3 §0 — no network, install
nothing; run the §0 preflight first. `MiniSat_JNI` is available on
this host; `smart` remains SAT4J.

## Objective

Build the expect-driven, level-gated MF acceptance corpus
(PLAN_M3 §13.2) in `selftest.sml`, including the certification
pins and the JNI/SAT4J solver split.

## Steps

1. Read PLAN_M3 §13.2, §16; skim the QC corpus structure in
   `selftest.sml` as the template.
2. Corpus with `ExpectGenuine`: `hd`/`tl` non-theorems,
   `REVERSE xs = xs`-class list goals, tree properties, record
   goals, set/function goals, wf-recursive function goals
   (TotalDefn/DefnBase equations), unary nat/int arithmetic
   non-theorems.
3. `ExpectPotential` for essentially-existential goals over num
   (the M3 acceptance names this class); `ExpectNone` for true
   theorems within small scopes; `ExpectUnknown` for refused inputs
   (inductive predicates per decision 7, GSPEC fallback).
4. Certification pins (§13.2): every `ExpectGenuine` case on an
   executable goal must carry `cert = SOME _`; at least one
   non-executable `ExpectGenuine` case pins
   Genuine-with-`cert = NONE`.
5. Solver split: the full corpus runs with
   `sat_solver = "MiniSat_JNI"` on this host; a smaller smoke
   subset repeats with `SAT4J` (portable fallback contract).
6. Level-gate like the QC corpus (target: green under
   `HOLSELFTESTLEVEL = 2` with Kodkodi configured); everything
   skips cleanly when `is_configured` is false.
7. Where a corpus case exposes a pipeline bug, fix the pipeline
   (that is in scope — the corpus is the executable spec); keep
   fixes minimal and cite the relevant plan/report section.

## Out of scope

QC-vs-MF differential, soundness corpus, theory hygiene, interrupt
smoke (TASK_20); README/build (TASK_21).

## Acceptance criteria

- The corpus passes on the prepared host at
  `HOLSELFTESTLEVEL = 2` with `MiniSat_JNI`; SAT4J smoke subset
  passes; all cases skip cleanly without Kodkodi.
- Certification pins hold; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §0, §13.2, §16, decisions 7, 8.
- QC corpus + expect machinery in `selftest.sml`.
- `Refute.sig` (public MF surface), `Refute_ModelFinder.sml` exports.
