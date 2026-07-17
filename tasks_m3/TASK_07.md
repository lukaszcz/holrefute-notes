# TASK_07 — Refute_Forl part 3: launcher, batching, cache + Refute_ForlSat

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

TASK_06 (serializer + parser complete).

## Environment (PLAN_M3 §0 — read it in full)

The prepared offline host has Java 21 at `$HOME/.local/bin/java`
(`HOL4_JAVA_EXECUTABLE`), the Kodkodi 1.5.7 component at
`$HOL4_KODKODI`, an ARM64 MiniSat JNI library installed, and a
standalone `kodkodi` diagnostic launcher. **No network; install
nothing.** Preflight: `java -version`, `kodkodi -version`,
`printenv HOL4_JAVA_EXECUTABLE HOL4_KODKODI`, then
`$HOME/.local/src/kodkodi-minisat-jni-arm64/verify.sh`. Any failure
is a local regression, not permission to use the network.

## Objective

Complete the Kodkod bridge: the M3-D7 launcher, subprocess
lifecycle, batching, cache, `is_configured` in `Refute_Forl.sml`;
create `Refute_ForlSat.sml` (kodkod_sat.ML port); land the gated
bridge tests including the 22 nitpick_tests round-trips.

## Steps

1. Read PLAN_M3 §2 row M3-D7, §7, minor decisions 1(fudge only),
   3, 10–16; `.agent-files/research/m3-forl-kodkod.md` §§6–7 and the
   Q entries cited by those decisions;
   `.agent-files/source/kodkod_sat.ML` and
   `.agent-files/source/nitpick_tests.ML` in full.
2. Launcher per M3-D7: build JVM argv from `HOL4_KODKODI` (jars,
   `-Djava.library.path=$HOL4_KODKODI/jni/<platform>`,
   `isabelle.kodkodi.Kodkodi`), java resolved
   `HOL4_JAVA_EXECUTABLE` → `$JAVA_HOME/bin/java` → PATH;
   `HOL4_KODKODI_EXEC` escape hatch invoked verbatim; Unix-only via
   `Unix.execute`; Windows ⇒ not configured.
3. Lifecycle (minor decision 3): on Interrupt/timeout kill the child
   (SIGTERM, reap) in an uninterruptible cleanup; exit codes 0 ⇒
   Normal, 2 ⇒ TimedOut, 130 ⇒ re-raise Interrupt, else Error via
   `Posix.Process.fromStatus`. Temp files
   `kodkodi<pid>_<counter>.{kki,out,err}` in system temp; `overlord`
   keeps them in cwd with stable names and disables the cache;
   keep write-file-then-`< file` and the `cd <tempdir>` (decision
   10). stderr per decision 11. 250 ms JVM fudge on the time limit.
4. Batching with reindexing and trivially-true/false
   short-circuits; per-problem `delay`; `problems_equivalent` dedup;
   single-slot cache per decision 14.
5. `is_configured` per decision 12: lazy, memoized, env + component
   layout check (jars present, java resolvable), **no exec at load
   or Holmake time** (avoid the HolSmt `Z3version` anti-pattern).
6. `Refute_ForlSat.sml`: full `static_list` port; `smart` ⇒ SAT4J;
   Isabelle's external-solver env var names; JNI gating per exact
   shared-library file under `jni/<platform>` per M3-D7 (decision
   16). `max_threads = 0` omits `-max-threads` (decision 13).
7. Gated tests (HolSmt skip pattern, PLAN_M3 §13.2):
   - prepared-host preflight test: `configured_sat_solvers` includes
     `MiniSat_JNI`, excludes `Lingeling_JNI`/`CryptoMiniSat_JNI`;
     SAT + nontrivial UNSAT + three-solution incremental solve with
     `MiniSat_JNI`;
   - the 22 nitpick_tests rep-conversion round-trips
     (negate-and-expect-UNSAT batch protocol, `max_threads = 1`).
   Note: if the round-trips turn out to need translation-layer code
   that does not exist yet, port the tests at the Kodkod-problem
   level as in `nitpick_tests.ML` (they build FORL directly).

## Out of scope

Everything HOL-side (Refute_ModelFinder_HOL onwards). Backend
registration.

## Acceptance criteria

- With Kodkodi configured: gated preflight + round-trip tests pass.
- With `HOL4_KODKODI` unset in a child env: `is_configured` = false,
  gated tests skip cleanly, JVM-free suites unaffected.
- No JVM process survives an interrupted solve (manual or scripted
  check; a dedicated smoke test also lands in TASK_20).
- `Holmake` succeeds; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M3.md` §0, §2 (M3-D7), §7, minor decisions
  3, 10–17, §13.2.
- `.agent-files/research/m3-forl-kodkod.md` §§6–7 + cited Qs.
- `.agent-files/source/kodkod.ML` (launcher/exec region),
  `kodkod_sat.ML`, `nitpick_tests.ML`.
- `src/HolRefute/Refute_Forl.sml`; HolSmt's config-gating pattern
  (`src/HolSmt/` — skim only the gating idiom).
