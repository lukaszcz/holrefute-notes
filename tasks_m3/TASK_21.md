# TASK_21 — README, full build, h4pedant, acceptance sweep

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

This is the closing task: it packages, documents, and verifies the
milestone. The §16 exit criteria ARE largely this task's checklist —
but only the concrete items below gate completion; anything failing
that traces to earlier tasks' code should be fixed minimally or
reported precisely.

## Depends on

TASK_20 (all test suites landed).

## Environment

Prepared offline Kodkodi host per PLAN_M3 §0 — no network, install
nothing; run the §0 preflight first.

## Steps

1. Read PLAN_M3 §14, §16.
2. README (§14): add the Kodkodi section — obtaining
   `kodkodi-1.5.7` (Isabelle components mirror),
   `HOL4_KODKODI`/`HOL4_JAVA_EXECUTABLE`/`HOL4_KODKODI_EXEC`
   contract (M3-D7), JVM requirement, Unix-only note, solver env
   vars; record §0's prepared local paths for this worktree
   (installation instructions are for other machines only).
   Do NOT reference `.agent-files/` anywhere in committed docs —
   fold any needed substance inline.
3. Packaging checks (§14): no new INCLUDES; `refuteheap` ancestry
   unchanged; `tests/` data files h4pedant-safe (verify coverage;
   rename to `.txt`/`.kki` outside its glob if needed); poly-gating
   unchanged (non-Poly builds see none of this — verify the
   Holmakefile/poly guards).
4. Run the acceptance sweep:
   - `src/HolRefute` selftest at `HOLSELFTESTLEVEL = 2` with
     Kodkodi configured (MiniSat_JNI on this host);
   - the same with `HOL4_KODKODI` unset in a child environment:
     JVM-free suites green, MF reports not-configured, QC behavior
     matches M2;
   - `bin/build -t --seq=tools/sequences/upto-parallel` from the
     repo root;
   - `tools/h4pedant` over the changed files.
5. Fix small residual issues (docs, whitespace, gating); for any
   substantive pipeline failure, prefer a minimal cited fix; if it
   is too large, document it precisely in PROGRESS.md and report.
6. Walk PLAN_M3 §16 line by line and record the result of each
   criterion in your final report.

## Acceptance criteria

- README section present, accurate, no `.agent-files` references.
- Both selftest configurations green;
  `bin/build -t --seq=tools/sequences/upto-parallel` green;
  h4pedant clean.
- §16 checklist walked with every line either confirmed or
  precisely reported as an exception.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §0, §14, §16.
- `src/HolRefute/README*` (if present) or the directory's doc
  conventions; `Holmakefile`.
