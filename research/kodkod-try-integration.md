# Kodkod integration and try/auto-tools in Isabelle2025-2

*Provenance: source-investigation agent report, 2026-07-14, produced by
reading the Isabelle2025-2 distribution at
`/home/lukasz/.local/opt/Isabelle2025-2` (kodkod.ML, kodkod.scala,
kodkod_sat.ML, the kodkodi-1.5.7 contrib component, try.ML,
solve_direct.ML, options, NEWS).*

Distribution root: `/home/lukasz/.local/opt/Isabelle2025-2`

## 1. Kodkod integration

### Files
- ML interface: `src/HOL/Tools/Nitpick/kodkod.ML` (Blanchette, 2008-2014)
- Scala interface: `src/HOL/Tools/Nitpick/kodkod.scala` (Makarius) — package `isabelle.nitpick`, object `Kodkod`
- SAT-solver glue: `src/HOL/Tools/Nitpick/kodkod_sat.ML`
- Nitpick's Kodkod problem generator: `src/HOL/Tools/Nitpick/nitpick_kodkod.ML`
- Loaded in `src/HOL/Nitpick.thy` lines 204-214.

### Two execution paths — Kodkodi CLI is NOT replaced, both coexist
`kodkod.ML` `uncached_solve_any_problem` branches on `external_process = not kodkod_scala orelse overlord`:

1. External process (the default). Serializes the problem to a temp `.kki` file under `$ISABELLE_TMP` (or `$ISABELLE_HOME_USER` in overlord mode) and runs, via `Isabelle_System.bash` (kodkod.ML ~lines 1009-1027):
   ```
   "$KODKODI/bin/kodkodi" -max-msecs <timeout> [-solve-all] -max-solutions <n> [-max-threads <n>] < file.kki > file.out 2> file.err
   ```
   `$KODKODI/bin/kodkodi` (`contrib/kodkodi-1.5.7/bin/kodkodi`) is a bash wrapper that does `exec "$ISABELLE_TOOL" java $KODKODI_JAVA_OPT isabelle.kodkodi.Kodkodi "$@"`. So Kodkodi 1.5.7, the ANTLR/Java CLI wrapper, is still shipped and used.

2. In-process Isabelle/Scala (`isabelle.Kodkod` module in kodkod.scala). Registered as Scala function `kodkod` (`object Fun extends Scala.Fun_String("kodkod", ...)`, class `Scala_Functions`). The ML side invokes it via `\<^scala>\<open>kodkod\<close>` with a YXML-encoded tuple `(timeout, solve_all, max_solutions, max_threads, kki)`. The Scala side runs the Kodkodi lexer/parser directly (`isabelle.kodkodi.{KodkodiLexer, KodkodiParser}`, ANTLR) on a `ThreadPoolExecutor`, avoiding a fresh JVM. It also has a `warmup()` that solves `$KODKODI/examples/weber3.kki` with MiniSat, and a `Session.Protocol_Handler`.

### Input format — KKI (Kodkodi text syntax)
Both paths consume the same textual `.kki` format. `write_problem` in kodkod.ML emits it: a header comment, `key: value` settings lines (including `solver: "..."`), `univ: u<card>`, `bounds ...`, `int_bounds: ...`, register assignments, and a final `solve <formula>;`. The full relational algebra grammar is the `datatype formula/rel_expr/int_expr/decl` tree serialized by `out_f/out_r/out_i`. Solutions are parsed back from Kodkodi's stdout markers `*** PROBLEM `, `---OUTCOME---`, `---INSTANCE---` and `relations:{...}` (functions `read_next_problems`, `extract_instance`).

### How the SAT solver choice is passed
Chosen in `nitpick.ML` (`actual_sat_solver`, ~line 427): `"smart"` → `Kodkod_SAT.smart_sat_solver_name`; incremental solving forces `SAT4J` if the requested solver isn't incremental-capable. The chosen name is written into the KKI as a `solver: "<Name>"` setting. `kodkod_sat.ML` holds the `static_list` mapping Nitpick solver names to Kodkodi backends.

### System options (`src/HOL/Tools/etc/options` lines 44-48)
- `kodkod_scala : bool = false` — invoke via Isabelle/Scala instead of external process (default false, both PIDE and batch as of the recent change).
- `kodkod_max_threads : int = 0` — 0 means max of the platform. Read in kodkod.ML via `\<^system_option>\<open>kodkod_max_threads\<close>`; also `Config.T` `kodkod_scala` via `Attrib.setup_option_bool`.

### JVM invocation details
External path: `$ISABELLE_TOOL java $KODKODI_JAVA_OPT isabelle.kodkodi.Kodkodi`. Classpath set by `contrib/kodkodi-1.5.7/etc/settings`:
```
KODKODI_CLASSPATH = antlr-runtime-3.1.1.jar : kodkod-1.5.jar : kodkodi-1.5.7.jar : sat4j-2.3.jar
KODKODI_JAVA_LIBRARY_PATH = $KODKODI/jni/<platform>   (added to LD_LIBRARY_PATH on Linux)
```
There is a ~250 ms `fudge_ms` deducted from the timeout to account for JVM/bash startup on the external path.

### Kodkod jar & SAT solvers that ship
- Kodkod jar present: `contrib/kodkodi-1.5.7/jar/kodkod-1.5.jar` (plus `kodkodi-1.5.7.jar`, `antlr-3.1.1.jar`, `antlr-runtime-3.1.1.jar`, `sat4j-2.3.jar`).
- SAT4J ships as a pure-Java jar (`sat4j-2.3.jar`) → solvers `SAT4J`, `SAT4J_Light` (always available, incremental).
- Native JNI solvers bundled under `contrib/kodkodi-1.5.7/jni/{x86_64-linux,x86_64-darwin}`: `libminisat.so`, `libminisat1.14.so`, `libminisatprover.so`, `libcryptominisat.so`, `liblingeling.so`, `libzchaffmincost.so`, and `plingeling` — driving Nitpick solvers `MiniSat_JNI`, `CryptoMiniSat_JNI`, `Lingeling_JNI`. Note: only x86_64 Linux/macOS; no ARM/Windows JNI.
- A native external MiniSat also ships as a separate component `contrib/minisat-2.2.1-2` (Nitpick solver `MiniSat`, the ExternalV2 entry). Per NEWS this external MiniSat is the cross-platform option (Windows/ARM), whereas `MiniSat_JNI` is Intel Linux/macOS only.
- Default preference now favors non-JNI (SAT4J / external MiniSat) over JNI solvers — see NEWS below.

## 2. The 'try' / auto-tools framework

Manager: `src/Tools/try.ML` (`structure Try`). A `tool = {name, weight, auto_option, body}` where `body : bool -> Proof.state -> bool * (string * string list)` (the bool = "auto" mode).
- The `try` command (`try_tools`) runs all registered tools in parallel via `Par_List.get_some`, reporting the first success.
- `tool_setup` both registers the tool and installs an asynchronous `Command.print_function` named `auto_<name>`. This is how tools run in the background: it fires only on theory-goal commands when the tool's `auto_option` is set, after a delay of `auto_time_start` (default 1.0 s), with priority `-weight`, and applies the body under `Timeout.apply_physical (auto_time_limit)` (default 2.0 s). Results are emitted non-intrusively via `Output.information` (blue info messages in PIDE), never raising errors (`catch _ => ()`). The goal context is made invisible (`Context_Position.set_visible false`).

Registered tools and weights (lower weight = tried earlier):
- `solve_direct` — weight 10, `auto_solve_direct` (default true) — `src/Tools/solve_direct.ML:101`
- `quickcheck` — weight 20, `auto_quickcheck` (default true) — `src/Tools/quickcheck.ML:543`
- `try0` (standard proof methods) — weight 30, `auto_methods` (default false) — `src/HOL/HOL.thy:39`
- `nitpick` — weight 50, `auto_nitpick` (default false) — `src/HOL/Tools/Nitpick/nitpick_commands.ML:378`, body `pick_nits [] (if auto then Auto_Try else Try) 1 0`
- Sledgehammer — `auto_sledgehammer` (default false), registered in the Sledgehammer sources.

Options in `src/HOL/Tools/etc/options` (lines 1-23): `auto_time_start=1.0`, `auto_time_limit=2.0`, `auto_nitpick=false`, `auto_sledgehammer=false`, `auto_methods=false`, `auto_quickcheck=true`, `auto_solve_direct=true`.

So Nitpick and Quickcheck are disprovers plugged into the same `Try` manager; both run as background `auto_*` print-functions with the shared delay/timeout, presenting counterexamples as passive info messages. Nitpick auto is off by default; Quickcheck auto is on by default.

Mirabelle: `src/HOL/Tools/Mirabelle/` — now part of Main HOL, a batch benchmarking/testing harness (`isabelle mirabelle`) that runs actions (including nitpick/quickcheck/sledgehammer) over goals in existing theories. Options `mirabelle_dry_run`, `mirabelle_timeout` (30 s), `mirabelle_stride` in the same options file. Not part of the interactive auto-tools path.

## 3. Solve_direct and Sledgehammer vs. Nitpick

- `src/Tools/solve_direct.ML`: checks whether the current goal is already solved (directly/up to reordering) by an existing named theorem. Modes `Auto_Try | Try | Normal`. It is a prover-adjacent helper, not a disprover, and has no interaction with Nitpick counterexamples.
- Sledgehammer does NOT consume or run Nitpick counterexamples. The only cross-reference is in `src/HOL/Tools/Sledgehammer/sledgehammer_fact.ML:209`, where `"Nitpick"` (and `Quickcheck_*`, `Metis`, `SMT`, etc.) appears in `technical_prefixes` — a blacklist of constant/fact namespaces filtered OUT of Sledgehammer's relevance fact selection. There is no code path where Sledgehammer invokes Nitpick or treats its counterexamples; they are independent tools coordinated only loosely through the `Try` manager.

## 4. NEWS / changelog (recent Nitpick / Quickcheck / Kodkod entries)

From `/home/lukasz/.local/opt/Isabelle2025-2/NEWS` (newest entries are near the top; the following are the most recent relevant ones):

- (Isabelle2025-era, ~line 2108) "Nitpick: To avoid technical issues, prefer non-JNI solvers to JNI solvers by default. Minor INCOMPATIBILITY." — this is the change reflected in `kodkod_sat.ML`'s solver ordering / smart selection.
- (~line 2496) "Nitpick: External solver 'MiniSat' is available for all supported Isabelle platforms (including 64bit Windows and ARM); while 'MiniSat_JNI' only works for Intel Linux and macOS."
- (~line 2500) "Nitpick/Kodkod: default is back to external Java process (option `kodkod_scala = false`), both for PIDE and batch builds. This reduces confusion and increases robustness of timeouts, despite substantial overhead to run an external JVM." — with example `declare [[kodkod_scala = false]]`. This reverses the earlier default.
- (older, ~line 3036) "Nitpick/Kodkod may be invoked directly within the running Isabelle/Scala session ... guarded by system option `kodkod_scala` (default: true in PIDE interaction, false in batch builds)." — the original introduction of the Scala path (now superseded by the false-everywhere default above).
- Older Nitpick/Quickcheck entries exist (cache for repeated Kodkod invocations ~line 12230; timeout unit changes ~line 11264; genuine/spurious counterexample reporting and `genuine_only` for Quickcheck ~line 9591; exhaustive-by-default and `narrowing` tester for Quickcheck ~line 11229/10720) but these predate 2023.

Net: there are no functional Nitpick/Quickcheck feature additions dated specifically 2023-2025 beyond the Kodkod-execution-model tuning above (non-JNI preference, cross-platform external MiniSat, and reverting `kodkod_scala` to false by default). No separate ANNOUNCE-level Nitpick/Quickcheck feature was introduced in that window.
