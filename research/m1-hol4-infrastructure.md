# M1 research: HOL4 infrastructure verification (for src/HolRefute)

Subagent research report, 2026-07-15, supporting `../PLAN_M1.md`.
All items verified against sources in this repository (worktree of
develop) unless marked unverified. Complements the earlier
`hol4-infrastructure.md` (2026-07-14 session) with the M1-specific
API-level checks. Saved verbatim from the research session.

---

## 1. Concurrency (src/portableML/poly/, src/portableML/poly/concurrent/)

**Timeout** — `src/portableML/poly/concurrent/Timeout.sig`:
```sml
signature Timeout = sig
  exception TIMEOUT of Time.time
  val apply: Time.time -> ('a -> 'b) -> 'a -> 'b
end
```
Implementation (`Timeout.sml:12-31`, Isabelle port): wall-clock ("physical") only — uses `Event_Timer.request (start + timeout)` firing `Standard_Thread.interrupt_unsynchronized self`; no virtual/CPU-time variant exists in this copy (Isabelle's `scale`/physical machinery is absent). Raises `TIMEOUT elapsed` on timeout, re-raises other exceptions.

**Thread infrastructure** (all in `src/portableML/poly/`): `Thread_Attributes.sml` (sig at top: `no_interrupts`, `public_interrupts`, `private_interrupts`, `sync_interrupts`, `with_attributes`, `uninterruptible`, `expose_interrupt`), `Standard_Thread.sml` (`fork : {name:string, stack_limit:int option, interrupts:bool} -> (unit->unit) -> Thread.thread`, `join` = poll `Thread.isActive` + sleep 0.1s, `interrupt_unsynchronized`), `Multithreading.sml` (`max_threads`, `max_threads_update`, `enabled`, `synchronized`). `Multithreading.max_threads` defaults to 1; it is set from Holmake's `--mt` via `src/portableML/poly/concurrent/poly_decide_threadcount.sml` (`buildheap_cline_mt`). Poly/ML's raw `Thread.Thread.fork`/`Mutex`/`ConditionVar` are used directly in `src/AI/sml_inspection/smlTimeout.sml` (opens `Thread`).

**smlTimeout idiom** — `src/AI/sml_inspection/smlTimeout.sml`: `interruptkill worker` (lines 21-33) = `Thread.interrupt worker handle Thread _ => ()`, busy-loop `Thread.isActive` up to 10^8 iterations, then `Thread.kill`. `timeLimit` (lines 55-80): fork worker with `[InterruptState InterruptAsynchOnce, EnableBroadcastInterrupt true]`, main thread `ConditionVar.waitUntil` with deadline, on timeout `interruptkill`; raises `exception FunctionTimeout`. `timeout : real -> ('a->'b) -> 'a -> 'b`.

**Racing N computations**: no first-past-the-post/race combinator exists anywhere (no Par_List port; searched portableML). Available: `Parmap.parmap : ('a->'b) -> 'a list -> 'b list` (`concurrent/Parmap.sml` = `joins (forks default_params ...)`, runs sequentially unless `Multithreading.max_threads > 1`); `Future.sig` has the primitives for racing: `forks`, `peek`, `is_finished`, `cancel : 'a future -> unit`, `cancel_group : group -> unit`, `new_group`, `join_results : 'a future list -> 'a Exn.result list`. Sanctioned patterns in-tree are (a) Future group + cancel_group, or (b) the smlTimeout raw-Thread + interruptkill idiom (also `smlParallel.parmap_queue` in `src/AI/sml_inspection/smlParallel.sml:143-205`). A dedicated "race" helper would have to be written.

## 2. Random — src/portableML/poly/Random.{sig,sml}

Paulson LCG (a=16807.0, m=2147483647.0, seeds are `real ref`):
```sml
type generator                       (* = {seedref : real ref} *)
val newgenseed : real -> generator   (* deterministic *)
val newgen     : unit -> generator   (* seed from Time.now() *)
val random     : generator -> real            (* [0,1) *)
val randomlist : int * generator -> real list
val range      : int * int -> generator -> int  (* [min,max); Fail if min>max *)
val rangelist  : int * int -> int * generator -> int list
```
Fully deterministic given `newgenseed`. (There is also a mosml twin under `src/portableML/mosml/`.)

## 3. computeLib — src/compute/src/computeLib.sig (69 lines)

- `new_compset : thm list -> compset` (L11); `add_thms : thm list -> compset -> compset` (L16); `add_conv : term * int * conv -> compset -> compset` (L17); `add_datatype_info : compset -> TypeBasePure.tyinfo -> compset` (L49); `CBV_CONV : compset -> conv` (L29); `set_skip : compset -> term -> int option -> compset` (L19); `RESTR_EVAL_CONV : term list -> conv` (L45, implemented in computeLib.sml:334-335 via `with_flag (stoppers, SOME ...) EVAL_CONV`); `the_compset : compset ref` (L33). `EVAL` is `bossLib.EVAL = computeLib.EVAL_CONV` (`src/boss/bossLib.sml:83`, `bossLib.sig:151`).
- Compsets are semi-imperative: `compset = Compset {sealed:bool, dict: (db * int option) ref SSPairTab.table}` (`clauses.sml:216-218`), keys are `(Name, Thy)` pairs; the per-constant refs are mutated in place, `add_*` returns the (possibly re-tabled) compset. `seal`/`copy` (clauses.sml:222-229) control extension of existing entries.
- `listItems : compset -> ((string*string) * transform list) list` = `clauses.deplist` (computeLib.sml:26; clauses.sml:512-528). Key is `(Name,Thy)`; `transform = Conversion of (term -> thm) | RRules of thm list` (clauses.sml:501-503). Important caveat: constants that merely appear on a RHS get *empty* entries (transform list `[]`), and never-mentioned constants have no entry at all.
- The direct tool for "does every constant in tm have equations": `unmapped : compset -> (string*string) list` = `clauses.no_transform` (clauses.sml:544-555) — returns keys with an entry but no transforms, *excluding TypeBase constructors*. Complete check for a term: collect its `dest_thy_const`s, and for each require membership (with nonempty transform list) in `listItems (!the_compset)` OR `TypeBase.is_constructor`; `unmapped` alone misses constants absent from the dict.
- Also: `compset_element = Convs | Defs | Extenders | Tys of hol_type list` and `extend_compset`/`compset_conv` (sig L61-68); `add_thmset : string -> compset -> compset` (L18) pulls a ThmSetData set by name.

## 4. testutils — src/parse/testutils.{sig,sml}

Full sig at `src/parse/testutils.sig` (52 lines). Key items: `tprint : string -> unit`, `OK : unit -> unit`, `die : string -> unit`, `convtest : string * (term -> thm) * term * term -> unit`, `require : ('b testresult -> bool) -> ('a -> 'b) -> 'a -> unit`, `require_msg`, `require_msgk`, `shouldfail : {testfn, printresult, printarg, checkexn} -> 'a -> unit`, `check_HOL_ERR`, `check_result`, `exncheck`, `timed`, `quietly`, `linewidth`, `exit_count0 : int ref -> unit`, `diemode : die_mode ref` with `datatype die_mode = ProcessExit | FailException | Remember of int ref` (default `ProcessExit`, testutils.sml:109). **There is no function named `test`** in testutils (unverified elsewhere; `convtest` is the closest).

Exit convention: `die` under `ProcessExit` calls `OS.Process.exit failure` (testutils.sml:115-118); alternatively `val erc = ref 0; diemode := Remember erc; ... exit_count0 erc` (pattern in `src/integer/testing/selftest.sml:4-5`; `exit_count0` at testutils.sml:121-126 exits success iff count = 0).

HOLSELFTESTLEVEL: Holmake is invoked by build with `HOLSELFTESTLEVEL=<n>` on the command line when selftest level > 0 (`tools/build/buildutils.sml:1397-1398`). Holmakefiles gate with `ifdef HOLSELFTESTLEVEL` (HolSmt Holmakefile:9); selftest executables themselves may read `OS.Process.getEnv "HOLSELFTESTLEVEL"` for finer gating (integer/testing/selftest.sml:27-32). Sequence-file `!`/`!!`/`!!!` prefixes encode the minimum level per directory (see item 10).

## 5. EnumType — src/datatype/EnumType.{sig,sml}

`define_enum_type : (string * string list * string * string) -> {TYPE, constrs, defs, ABSconst, REPconst, ABS_REP, REP_ABS, ABS_11, REP_11, ABS_ONTO, REP_ONTO}` (sig L6-18); args are `(tyname, constructor_names, abs_name, rep_name)` (sml:232). `enum_type_to_tyinfo : string * string list -> tyinfo` (sig L20; sml:352-412): representation is `{n | n < k}` over num; builds nchotomy, induction, size (constantly zero, `mk_size_definition` sml:134-139), case_def/case_cong/case_eq, initiality axiom; `one_one = NONE`; **`distinct = NONE` if > 15 constructors** (sml:367-368) — in that case equality is handled by a registered simpfrag conversion (`enum_eq_CONV`, tagged via `TypeBasePure.add_extra [List [Sym simpfrag_conv_tag, String "EnumType", Thm rep_thm]]`, sml:405-411). No other hard size limit found. `Datatype` routes to it when a single type has all-nullary constructors (`src/datatype/Datatype.sml:270-274`, `is_enum_type_spec`).

## 6. ThmSetData — src/1/ThmSetData.sig

- `datatype setdelta = ADD of thname * thm | REMOVE of string` (L8); `new_exporter : {settype:string, efns : exportfns} -> {export : string -> unit, delete : string -> unit}` (L15-17) where `exportfns = {add : {thy, named_thm} -> unit, remove : {thy, remove} -> unit}` (L9-11).
- Reading contents: `current_data {settype}` (merged view, L19), `theory_data {settype, thy}` (L20), `all_data {settype}` (L21), plus `added_thms : setdelta list -> thm list` (L12).
- Higher level (what IndDefLib uses, `src/IndDef/IndDefLib.sml:96`): `export_with_ancestry : {settype, delta_ops : 'value ops} -> (setdelta,'value) AncestryData.fullresult` (L31-33). Simplest for a plain theorem list: `export_list : {settype:string, initial: thm list} -> {merge, DB, export, temp_export, temp_exclude, getDB : unit -> thm list, temp_setDB}` (L68-75) — exactly what quotient uses (item 17).

## 7. Feedback traces — src/prekernel/Feedback.sig:67-91

`register_trace : (string * int ref * int) -> unit` (name, ref cell, max value); also `create_trace : {name,initial,max} -> {get,set}`, `register_btrace : string * bool ref -> unit`, `current_trace`, `set_trace`, `trace : string * int -> ('a->'b) -> 'a -> 'b` (scoped), `with_traces`. Convention: library declares `val x = ref 0; val _ = register_trace ("Refute.whatever", x, maxval)` at load time; users set via `set_trace`.

## 8. proofManagerLib / goal / failure convention

- `proofManagerLib.top_goal : unit -> goal` (`src/proofman/proofManagerLib.sig:59`); `top_goals : unit -> goal list` (L60); `type goal = term list * term`, `type tactic = goal -> goal list * validation` (`src/1/Abbrev.sig:8,10`).
- Failure: raise `Feedback.HOL_ERR`; standard constructor `mk_HOL_ERR : string -> string -> string -> exn` (structure, function, message) — `Feedback.sig:20-26`; per-module idiom `val ERR = mk_HOL_ERR "Refute"` (as smlTimeout.sml:13). A REFUTE_TAC that found a counterexample should `raise ERR "REFUTE_TAC" "counterexample found: ..."` (tactics fail by raising HOL_ERR; there is no other channel). `wrap_exn` (L26) for re-wrapping.

## 9. HolSmt precedent

- `src/HolSmt/Holmakefile` (42 lines): `INCLUDES` list; `all: $(DEFAULT_TARGETS) selftest.exe`; `selftest.exe: selftest.uo` linked with `$(HOLMOSMLC) -o $@ $<`; `ifdef HOLSELFTESTLEVEL` → target `holsmt-selftest.log: selftest.exe` run via `$(tee ./selftest.exe 2>&1,$@)`; `ifdef HOLBUILD` → `link-to-sigobj: $(DEFAULT_TARGETS)` + `$(HOL_LNSIGOBJ)`; `ifdef POLY` → builds a `HOLHEAP = smtheap` with `bin/hol buildheap`.
- Solver gating in `src/HolSmt/selftest.sml`: `mk_test_fun is_configured expect_fun name smt_tac` (L103-104) — if `is_configured` is false the test function is a no-op skip; configured-ness from `Z3.is_configured ()` etc. (checks env vars for solver executables); prints "(X not configured, some tests will be skipped.)" (L28-35).
- Build inclusion: HolSmt is **not** in any tools/sequences file; it is built via `src/parallel_builds/core/Holmakefile` `SRCRELNAMES` (line 10: `hol88 HolQbf HolSmt`). That Holmakefile: `SRCRELNAMES` → `INCLUDES = $(patsubst %,../../%,$(SRCRELNAMES))` (L24); Poly-only additions via `ifdef POLY / INCLUDES += ... / endif` (L26-28, L76-84, L112-118); kernel conditioning via `ifneq ($(KERNELID),otknl)` (L20-22); selftest tiers via `ifdef HOLSELFTESTLEVEL` (L30), `ifneq($(HOLSELFTESTLEVEL),1)` (L91), `ifeq($(HOLSELFTESTLEVEL),3)` (L124).

## 10. Poly/ML-only build gating

Sequence-file annotation grammar is documented in `tools/build/build-sequence` (the default sequence; `buildutils.sml:100` sets `dfltbuildseq = tools/build/build-sequence`, which `#include`s `sequences/kernel`, `core-theories`, `more-theories`, `large-theories`, `final-examples`):
- `[poly]dir` / `[mosml]dir` — ML-implementation gate (e.g. `[poly]src/portableML/poly/concurrent` in `tools/sequences/kernel`; `[poly]src/AI ...` block at end of `tools/sequences/core-theories`).
- `(stdknl)`/`(expk)`/`(trknl)`/`(otknl)` — kernel gate.
- `!dir`, `!!dir`, `!!!dir` — selftest level ≥ 1/2/3, objects not moved to sigobj.
- Combination order: `[system](kernel)!levels`, e.g. `[poly]!!src/meson/test` (core-theories).

`src/refute` (Harrison) sits in `tools/sequences/core-theories` between `src/lite` and `src/simp/src`. Two sanctioned ways to add a Poly-only src/HolRefute built after src/boss: (a) add `[poly]src/HolRefute` to `tools/sequences/more-theories` (which currently has `!src/boss/theory_tests`, `!src/tfl/src/test`, `src/parallel_builds/core`, emit lines) or after the `[poly]bin/hol` line in core-theories; or (b) HolSmt-style: add to `SRCRELNAMES` under `ifdef POLY` in `src/parallel_builds/core/Holmakefile` (note: currently the only `ifdef POLY` INCLUDES addition there is `../../floating-point/native`, L26-28). Holmakefile-level Poly-onliness uses `ifdef POLY` (the variable Holmake defines under Poly/ML; cf. HolSmt Holmakefile:26).

## 11. Name clash

No `refuteTheory`/`refuteScript`/`RefuteTheory`/`structure Refute` anywhere in src/ or examples/ (grepped; zero hits). `src/refute/` contains only SML modules, no theory: `AC.{sig,sml}`, `Canon.{sig,sml}`, `refuteLib.{sig,sml}` (refuteLib re-exports AC+Canon — CNF/NNF/skolemization conversions, `REFUTE`, `CNF_REFUTE`, etc.). Dependents: `src/simp/src/Unwind.sml:71` and `src/IndDef/InductiveDefinition.sml:10` open `refuteLib`. So SML structure name `Refute`/theory name `Refute` is free; directory name `src/Refute` would coexist with `src/refute` (beware case-insensitive filesystems — macOS checkout would collide; a different directory name is safer — **this became owner decision M1-D1: `src/HolRefute`**).

## 12. TypeBase API — src/1/TypeBase.sig, src/1/TypeBasePure.sig

TypeBase (hol_type-indexed, all can raise HOL_ERR): `fetch : hol_type -> tyinfo option` (L20), `constructors_of : hol_type -> term list` (L27), `case_const_of` (L30), `nchotomy_of` (L34), `distinct_of` (L35), `fields_of : hol_type -> (string * rcd_fieldinfo) list` (L36), `one_one_of` (L39), `size_of : hol_type -> term * thm` (L41), `induction_of` (L26), `is_constructor : term -> bool` (L49). **`is_record : term -> bool` exists (L59)** plus `is_record_type : hol_type -> bool` (L62), `dest_record_type` (L61). TypeBasePure per-tyinfo versions return options where TypeBase raises: `distinct_of/one_one_of : tyinfo -> thm option` (Pure L67-68), `size_of : tyinfo -> (term * thm) option` (L73). `rcd_fieldinfo = {ty: hol_type, accessor: term, fupd: term}` (Pure L10).

Non-datatypes: `mk_nondatatype_info : hol_type * {nchotomy: thm option, induction: thm option, size: (term*thm) option, encode: (term*thm) option} -> tyinfo` (Pure L44-49). Examples: `:'a word` registered this way in `src/n-bit/wordsScript.sml:941-946` (nchotomy = `ranged_word_nchotomy`, size = `w2n`, induction NONE); also bag, string(?), finite_map, integer, pred_set use it. **num is a full datatype entry**: `TypeBase.export $ TypeBasePure.gen_datatype_info {ax=num_Axiom, case_defs=[num_case_def], ind=INDUCTION}` (`src/num/theories/prim_recScript.sml:569-570`) — constructors 0/SUC. real: unverified (no mk_nondatatype_info hit under src/real; likely no TypeBase entry → `fetch` returns NONE).

Distinguishing datatype vs non-datatype tyinfo: no direct predicate in the sig; practical test is whether `constructors_of` is nonempty / `axiom_of` succeeds (non-datatype tyinfos have no constructors — TypeBasePure.sml stores them as a separate constructor of the internal tyinfo datatype; `constructors_of` on them returns [] or fails — exact behavior unverified). Enumerated types: recognizable as "every element of `constructors_of ty` has type `ty` itself" (all nullary); no dedicated flag (EnumType only leaves an `extra_of` marker in the >15-constructor case, item 5). Mutual/nested recursion: each member type gets its own `tyinfo` (one per type operator); shared theorems are `shared_thm = ORIG of thm | COPY of (string*string) * thm` (Pure L16-17) — `induction_of0/axiom_of0` expose sharing (TypeBase L44-47).

## 13. combin UPDATE

Constant `UPDATE`, `src/combin/combinScript.sml:32-33`: `UPDATE a b = \f c. if a = c then b else f c`; infix `=+` at fixity 320 (L36-37). Syntax support in `src/combin/combinSyntax.sig`: `update_tm` (L11), `mk_update : term * term -> term` (L21), `dest_update` (L31), `dest_update_comb` (L32), `strip_update : term -> (term * term) list * term` (L33), `is_update`/`is_update_comb` (L43-44). Key theorem `UPDATE_APPLY` (combinScript.sml:206-208).

## 14. cv_transLib

`src/num/theories/cv_compute/automation/cv_transLib.sig`: `val cv_trans : thm -> unit` (L5), `val cv_eval : term -> thm` (L21).

## 15. Refute.refute_goal needs

`proofManagerLib.top_goal : unit -> goal` (proofManagerLib.sig:59) suffices; goal = `term list * term` (Abbrev.sig:8). goalStack adds nothing needed (proofManagerLib wraps Manager/goalStack; `initial_goal`, `top_goals` also available, L57-60). A `refute_goal : goal -> result` + `refute : term -> result` + tactic wrapper needs no goalStack internals.

## 16. Documentation conventions

- Library chapters: `Manual/Description/<Lib>.smd` (e.g. `HolSmt.smd`), registered in `Manual/Description/chapters.txt` — libraries are *indented* sub-lines under the `libraries` stem (chapters.txt:57-64: simplifier, PatternMatchesLib, HolSat, HolQbf, HolSmt, QuantHeuristics, enumfset).
- Per-identifier reference docs: `help/Docfiles/<Structure>.<identifier>.smd` (1583 files, e.g. `bossLib.EVAL_TAC.smd` pattern).

## 17. Quotient detection

Quotient package registers persistent data via ThmSetData: settypes `"quotient"` (initial `[FUN_QUOTIENT]`), `"quotient_equiv"`, `"quotient_simp"`, `"quotient_prs"`, `"quotient_rsp"` — `src/quotient/src/quotient.sml:3543-3580` using `ThmSetData.export_list`. Detection for M1: `ThmSetData.current_data {settype="quotient"}` / the theorems are `|- QUOTIENT R abs rep`; extract the quotient type as the range of `abs`. Quotient types get no TypeBase entry (created by `new_type_definition` inside `define_quotient_types`; unverified that *no* entry is ever added, but no `TypeBase.write/export` appears in quotient.sml) — so `TypeBase.fetch = NONE` already routes them to Unknown; the "quotient" thm-set check refines the message.

## 18. Word types

- `:'a word` in TypeBase: nondatatype info, `wordsScript.sml:941-946` — `nchotomy = ranged_word_nchotomy` (`!w. ?n. n < dimword(:'a) /\ w = n2w n`, approx.), `size = \...(v3:'a word). w2n v3`, no induction. A second per-instance export helper exists at wordsScript.sml:6337-6346.
- Concrete dimindex: `fcpLib` (`src/n-bit/fcpLib.sig`): `index_to_num : hol_type -> Arbnum.num` (inverse `index_type : Arbnum.num -> hol_type`), plus `DIMINDEX : Arbnum.num -> thm`, `SIZE : Arbnum.num -> thm`. From a word term: `wordsSyntax.size_of : term -> Arbnum.num` and `dim_of : term -> hol_type`, `dest_word_type : hol_type -> hol_type`, `is_word_type`, `mk_int_word_type : int -> hol_type` (`src/n-bit/wordsSyntax.sig:5-13`). For simp-based evaluation `wordsLib.SIZES_ss` and `WORD_EVAL_CONV` (`wordsLib.sig:7,54`).

Additional flags for the plan: (a) `src/Refute` vs `src/refute` directory-name case collision on case-insensitive filesystems (resolved by M1-D1: `src/HolRefute`); (b) testutils has no `test` function — plans should use `require`/`convtest`; (c) `unmapped` alone is insufficient for the "all constants computable" check (item 3 caveat).
