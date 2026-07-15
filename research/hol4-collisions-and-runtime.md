# HOL4: name collisions, runtime compilation, timeouts, JVM, mosml status

*Provenance: codebase-survey agent report, 2026-07-14, produced by
reading this repository (worktree `nitpick`).*

## 1. Name collisions on "refute" / "Refute" / "refuteLib"

An existing library already occupies the `refuteLib` name (though not `Refute`/`refute` as a bare structure):

- `/home/lukasz/dev/HOL/worktrees/nitpick/src/refute/refuteLib.sig` and `.../refuteLib.sml` — declares `structure refuteLib :> refuteLib` (refuteLib.sml:1). This is J.R. Harrison's 1996 refutation-support library (AC reasoning, CNF/DNF canonical forms, `REFUTE`, `CNF_REFUTE` wrappers). See `/home/lukasz/dev/HOL/worktrees/nitpick/src/refute/README`. Sibling files: `AC.sig/sml`, `Canon.sig/sml`, `selftest.sml`.
- Installed copy: `/home/lukasz/dev/HOL/worktrees/nitpick/sigobj/refuteLib.sig` (+ `.ui/.uo`), i.e. it is a globally-visible built library. Also `Manual/book/htmlsigs/refuteLib.html`.
- No bare `structure`/`signature`/`functor` named `Refute`/`refute` exists anywhere (grep for `\b(structure|signature|functor)\s+refute\b` returned nothing).
- The word `refute` elsewhere is unrelated method naming, not a collision:
  - `src/metis/mlibSolver.sig:33` / `mlibSolver.sml:129` — `val refute : solver -> thm option` (a function inside `structure mlibSolver`), used at `src/metis/mlibMetis.sml:190`.
  - `src/refute/Canon.sml`, `src/real/RealArith.sml`, `src/num/reduce/src/Grobner.sml`, `examples/miller/ho_prover/ho_proverTools.sml` — local uses of the word.

Conclusion: `refuteLib` is taken (and lives in `sigobj`); `Refute` / `refute` as a structure name is free. A new Nitpick-style tool should avoid `refuteLib`.

## 2. Runtime compilation of generated SML under Poly/ML

Yes — HOL4 already compiles and runs SML strings/streams in-process via `PolyML.compiler`. The API is `PolyML.compiler : (unit -> char option) * compilerParameters list -> unit -> unit` (a reader function + params; the returned thunk executes the compiled code). Precedents:

- `/home/lukasz/dev/HOL/worktrees/nitpick/tools-poly/poly/quse.sml` — `structure QUse`, `use_reader` drives `PolyML.compiler (infn, [Compiler.CPFileName fname, Compiler.CPLineNo line]) ()` in a loop. This is HOL's `use`. Reader built from a stream (`HOLSource.streamToReader`) — so arbitrary in-memory text can be fed in.
- `/home/lukasz/dev/HOL/worktrees/nitpick/tools-poly/execompile.ML:29-38` — the clearest "compile a generated string and run/export it" precedent: builds a code string with `TextIO.openString ("val () = " ^ functionname ^ " ()")`, then `PolyML.compiler (fn () => TextIO.input1 codestream, [])`, then `PolyML.export`.
- `/home/lukasz/dev/HOL/worktrees/nitpick/tools-poly/holide.ML` (lines 9, 101, 735) and `tools-poly/holrepl.ML:66` (`val polyCompiler = PolyML.compiler`) — REPL/IDE both call `PolyML.compiler`.
- `/home/lukasz/dev/HOL/worktrees/nitpick/tools-poly/Holmake/CompilerSpecific.ML:18-20` — `PolyML.compiler (reader s, [CPOutStream (fn _ => ())]) ()`.

Note: there is no `PolyML.compileString` / `Portable.compileString` wrapper in this tree — the mechanism is `PolyML.compiler` with a char-reader (`fn () => TextIO.input1 stream` or a HOLSource reader). Regarding cv_compute: `src/num/theories/cv_compute/cv_computeLib.sml` and `tailrecLib.sml` do NOT eval SML; they use HOL's `compute`/`EVAL`-style term reduction, not `PolyML.compiler`. EmitML writes files only. So `execompile.ML` / `QUse` are the models for runtime SML eval.

## 3. Process launch, stdout capture, and timeout/interrupt facilities

External-solver invocation pattern (write-to-file / system-call / read-output-file), not piped stdout:

- `/home/lukasz/dev/HOL/worktrees/nitpick/src/HolSmt/SolverSpec.sml:17-34` — `make_solver`: writes input to `FileSys.tmpName ()`, builds `cmd = cmd_stem ^ infile ^ " > " ^ outfile`, runs `Systeml.system_ps cmd`, then parses `outfile`. This is the canonical HOL pattern for running an external solver and capturing its output.
- Per-solver readers: `src/HolSmt/Z3.sml:17,56,108`, `Yices.sml:767`, `CVC.sml:15,68` — all `TextIO.openIn` on the output file. Version probing: `Z3.sml:71` `OS.Process.system (p ^ " -version > " ^ outfile)`.
- `Systeml.system_ps`: defined at `/home/lukasz/dev/HOL/worktrees/nitpick/tools-poly/Holmake/unix-systeml.sml:57` as `val system_ps = Process.system` (Windows: `winNT-systeml.sml:34` wraps `"call " ^ s`). There is also `systeml_out {outfile}` (unix-systeml.sml:28) for capturing output. Note: `Systeml.system_ps` itself has NO built-in timeout — a timeout must be layered on top (e.g. wrapping the command with a `timeout(1)` shell prefix, or using the interrupt facilities below). HolSat uses the same: `src/HolSat/satTools.sml:53` `fun sat_sysl s = Systeml.system_ps s`, `minisatProve.sml:36`.

Portable interrupt/timeout facilities available:

- `/home/lukasz/dev/HOL/worktrees/nitpick/src/portableML/poly/concurrent/Timeout.sig` — `structure Timeout`: `exception TIMEOUT of Time.time` and `val apply : Time.time -> ('a -> 'b) -> 'a -> 'b`. Implementation in `.../concurrent/Timeout.sml`. This is the Isabelle-derived concurrent framework (also `Future.sig` `interruptible_task`, `Thread_Attributes.uninterruptible`, `Multithreading`, `Event_Timer`). Installed sig: `sigobj/Timeout.sig`.
- `/home/lukasz/dev/HOL/worktrees/nitpick/src/AI/sml_inspection/smlTimeout.sig` — `structure smlTimeout`: `exception FunctionTimeout`, `val timeout : real -> ('a -> 'b) -> 'a -> 'b`, `val interruptkill : Thread.thread -> unit`. Documented at `help/Docfiles/smlTimeout.timeout.smd`. This is the higher-level thread-based wall-clock timeout used in the AI/tactic-search code.

No `Portable.timeLimit` / `Lib.with_timeout` exists (grep found none); the two facilities above are the ones to use. `--time_limit` in `tools/build/buildcline.sml` is unrelated (build-sequence time budgeting).

## 4. Java / JVM dependencies

Nothing in `src/` depends on Java, and no build invokes a JVM. The only "java" hits are a code-generation *target* (HOL emits Java source text, it does not run Java):

- `/home/lukasz/dev/HOL/worktrees/nitpick/examples/formal-languages/regular/DFA_Codegen.sml:220,245` — `fun Java {...}` emits Java source for a DFA; `regexp2dfa.sml` drives it; `codegen/gen_java_files` is a shell script piping `regexp2dfa Java ... > TestN.java`. These produce `.java` files but never compile or execute them within HOL.
- Other hits are Lisp (`examples/acl2/**`, `examples/machine-code/acl2/*.lisp`), a `JavaScript`/counter comment in `src/portableML/poly/Counter.sml`, and `release-notes/athabasca/athabasca.release` prose.
- No `.jar`, no `kodkod`, no JVM invocation anywhere in the tree.

Implication: a Kodkod-based tool would introduce a brand-new JVM dependency; there is no existing infrastructure or precedent to build on.

## 5. Moscow ML vs Poly/ML support status

Moscow ML is still nominally supported, but Poly/ML is the primary/recommended backend, and Poly-specific APIs are already pervasive in the codebase.

- `/home/lukasz/dev/HOL/worktrees/nitpick/README.md` (Prerequisites): lists Poly/ML as "**(recommended) — The primary backend**", and Moscow ML "(version 2.10) — **An alternative backend, ensuring HOL sources remain portable across SML implementations.**" Build instructions give both `poly --script tools/smart-configure.sml` and "(or `mosml < ...` for Moscow ML)".
- The configure entry point supports both: `/home/lukasz/dev/HOL/worktrees/nitpick/tools/smart-configure.sml:2` falls back to `tools/configure-mosml.sml`. Mosml build glue persists in `developers/Holmakefile` (`MOSMLC`), `developers/mosmlsysinfo.sml`, `developers/prehol.sml`, and there's active mosml Holmake work (`developers/Holmake/2026-thycache-commits.txt:80`).
- However, the whole `src/portableML/poly/` tree and `tools-poly/` use Poly-only APIs (`PolyML.compiler`, `PolyML.Compiler.*`, `Thread`, the `concurrent/` framework). The `Timeout`/`Future`/`smlTimeout` facilities and the runtime-compile mechanism (Q2/Q3) are Poly-only and live under `poly/` subdirectories.

Implication: portability convention means a library placed in general `src/` should compile under both, but there is clear precedent for Poly-only components isolated under `.../poly/` subdirectories or `tools-poly/`. A tool relying on `PolyML.compiler` (runtime SML eval), the `Timeout` structure, and threads must be Poly-gated the same way — it cannot be a portable `src/` library without a mosml fallback.
