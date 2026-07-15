# Refute Infrastructure Survey — HOL4

*Provenance: codebase-survey agent report, 2026-07-14, produced by
reading this repository (worktree `nitpick`). Paths are relative to the
repo root `/home/lukasz/dev/HOL/worktrees/nitpick`.*

A pre-existing `src/refute` is a refutation *prover* (name collision — see §4/§8), not a counterexample tool.

## 1. Evaluation / code execution of HOL terms

### computeLib / EVAL — `src/compute/src/`
- **Sig:** `src/compute/src/computeLib.sig`; impl `computeLib.sml`, with support modules `clauses.{sig,sml}`, `compute_rules.{sig,sml}`, `equations.sml`, `groundEval.sml`.
- **Capability:** Call-by-value rewriting engine over a `compset`. Key API: `new_compset : thm list -> compset`, `add_thms`, `add_conv : term*int*conv -> compset -> compset` (arity-tagged custom conversions), `CBV_CONV`, `WEAK_CBV_CONV`, `EVAL_CONV`/`EVAL_RULE`/`EVAL_TAC`, `RESTR_EVAL_CONV` (stops on given constants), `set_skip`. Global default compset via `the_compset : compset ref`, `add_funs`, `add_convs`.
- **Datatype registration:** `add_datatype_info : compset -> TypeBasePure.tyinfo -> compset` and `write_datatype_info : tyinfo -> unit` push case/constructor equations into the compset. `add_persistent_funs : string list -> unit` registers named theorems persistently; `auto_import_definitions : bool ref` auto-adds definitions.
- **Fragment:** any first-order equational rewriting; handles `let`, datatypes, arithmetic (with the num reduction convs). Not lazy by default (`lazyfy_thm`/`strictify_thm` toggle CASE laziness). `groundEval.sml` is an alternate ground-term evaluator (see header comment referencing Barras TPHOLs2001 and Norrish JAR2009) tracking weak-head-normal-form value trees.

### cv_compute — `src/num/theories/cv_compute/`
- **`cvSyntax.{sig,sml}`** — syntax for the `cv` type (compute values: pairs + numbers).
- **`cv_computeLib.{sig,sml}`** — `cv_compute : thm list -> term -> thm`. A fast evaluator over the `cv` datatype; `reveal_cv_names`.
- **Automation:** `src/num/theories/cv_compute/automation/cv_transLib.{sig,sml}` and `cv_trans_dtype.sml`. API: `cv_trans : thm -> unit` (translate a HOL definition to a `cv`-function), `cv_auto_trans`, `cv_trans_rec`/`..._pre_rec` (with termination tactic), `cv_trans_deep_embedding`, and crucially **`cv_eval : term -> thm`** (`cv_eval tm` at line 1069 = `cv_eval_pat (cvEval EVAL) tm`), `cv_eval_raw`, `cv_eval_pat`. `cv_termination_tac`, `measure_args`. This is HOL4's fastest verified evaluator (compiles to GMP-backed `cv` computation); requires closed input terms.
- **Soundness harness:** `src/num/theories/cv_compute/soundness_check/`.
- **Build:** `cv_compute` is in `tools/sequences/base-hol` (line 26); `automation` builds via `src/parallel_builds/core/Holmakefile` (skipped for `otknl` kernel).

### EmitML / emitLib — `src/emit/`
- **`src/emit/EmitML.{sig,sml}`**, `ConstMapML.{sig,sml}`. Extracts HOL datatypes/definitions to executable SML (and OCaml via `emitCAML`). API: `datatype elem = DEFN of thm | DEFN_NOSIG | DATATYPE | EQDATATYPE | ABSDATATYPE | OPEN | MLSIG | MLSTRUCT`; `emitML : string -> string*elem list -> unit`, `eSML`, `eCAML`. Hooks for int literals (`int_of_term_hook`) and pseudo-constructors (`new_pseudo_constr`).
- Pre-generated ML images under `src/emit/ML/` (e.g. `numML`, `listML`, `wordsML`, `intML`, `fcpML`, `setML`, `llistML`, `patriciaML`, `fmapML`, `stringML`, …) — these are the SML realizations of core theories, i.e. a ready-made executable model of much of the HOL library. Builds in `tools/sequences/more-theories` (`!!src/emit/ML`).

## 2. Datatype introspection

### TypeBase — `src/1/TypeBase.{sig,sml}` (public) over `src/1/TypeBasePure.{sig,sml}` (pure DB)
- **Per-type stored info (`tyinfo`, record in `TypeBasePure.sig` `mk_datatype_record`):** `ax`, `induction`, `case_def`, `case_cong`, `case_eq`, `case_elim`, `nchotomy`, `size` (term + defining thm), `encode`, `lift`, `one_one`, `distinct`, `fields` (record fields as `rcd_fieldinfo = {ty, accessor, fupd}`), `accessors`, `updates`, `destructors`, `recognizers`, plus `extra : ThyDataSexp.t list`.
- **Query API (`src/1/TypeBase.sig`):** `constructors_of`, `case_const_of`, `case_def_of`, `nchotomy_of`, `distinct_of`, `one_one_of`, `size_of`, `induction_of`, `fields_of`, `accessors_of`, `updates_of`, `recognizers_of`, `destructors_of`. Term helpers: `mk_case`/`dest_case`/`is_case`/`strip_case`, `mk_record`/`dest_record`/`is_record`, `is_record_type`, `dest_record_type`, `is_constructor`. Case-rewrite generators `CaseEq`/`AllCaseEqs`/`CasePred`. Whole-DB access: `theThyBase`/`theTypeBase`, `thy_typebase`, `elts : unit -> tyinfo list`, `fetch : hol_type -> tyinfo option`.
- **Records** appear via the `fields`/`accessors`/`updates` slots (built by `src/datatype/record/`). **Non-algebraic/quotient types** register through `TypeBasePure.mk_nondatatype_info` (only `nchotomy`/`induction`/`size`/`encode` optional). The quotient package is `src/quotient/src/` (`quotientLib.sml`, `quotient.{sig,sml}`).
- **Datatype entry points:** `src/datatype/Datatype.{sig,sml}` — `Datatype : hol_type quotation -> unit`, `Hol_datatype`, `primHol_datatype : typeBase -> AST list -> typeBase * tyinfo list`. Enumerated (finite) types: `src/datatype/EnumType.{sig,sml}` — `define_enum_type`, `enum_type_to_tyinfo`. Size machinery `DataSize.sml`; low-level construction `ind_types.{sig,sml}`. BNF datatypes `bnfLib.{sig,sml}`, `bnfDatatypes.sml`.

### Inductive relations — `src/IndDef/`
- **`IndDefLib.{sig,sml}`:** `Hol_reln : term quotation -> thm*thm*thm` (returns **rules, induction, cases**), `xHol_reln`, `Hol_mono_reln`. Also strong induction: `derive_strong_induction`. Saved theorems (`save_theorems`, IndDefLib.sml ~line 177): `NAME_rules`, `NAME_ind`, `NAME_strongind`, `NAME_cases`. Rule-induction registry exported per-theory via `ThmSetData` (`add_rule_induction`, `thy_rule_inductions`, `rule_induction_map`); monotonicity theorems via `add_mono_thm`/`export_mono`/`thy_monos`.
- **Coinductive:** `src/IndDef/CoIndDefLib.{sig,sml}` — `Hol_coreln`, `xHol_coreln`, `new_coinductive_definition` (returns rules/coind/cases). `IndDefRules.{sig,sml}` low-level.

## 3. SAT / SMT / external-solver integration

### HolSat — `src/HolSat/`
- **`HolSatLib.{sig}`** re-exports `minisatProve`. **`minisatProve.{sig,sml}`:** `SAT_PROVE`, `SAT_ORACLE`, `ZSAT_PROVE`/`ZSAT_ORACLE` (zChaff), `GEN_SAT : satConfig.sat_config -> thm`. **Counterexample path: `exception SAT_cex of Thm.thm`** — when the term is satisfiable, a countermodel comes back. In `minisatProve.sml`: `transform_model` (line 47) converts the solver assignment; either `satCheck model' ntm` (fully proved: `|- model ==> ~t`) or `mk_sat_oracle_thm([], mk_imp(list_mk_conj model', ntm))` (oracle-tagged); `SAT_cex` raised at lines 100/131. This is the closest existing thing to a returned counterexample.
- **CNF/DIMACS pipeline:** `def_cnf.{sig,sml}` (definitional CNF), `dimacsTools.sml` (`termToDimacs`, `literalToInt`, var maps `lookup_sat_var`/`lookup_sat_num`), `satTools.sml`, `minisatParse.sml` (parse solver output/model), `minisatResolve.sml` (proof reconstruction), `satCommonTools.sml`.
- **Config:** `satConfig.{sig,sml}` — `sat_config` with term/solver/infile/proof/`flag_is_cnf`/`flag_is_proved`; setters/getters. `SatSolvers.sml` defines `SatSolver` records with `executable`, `post_exe`, `notime_run`; solver binaries located under `Globals.HOLDIR^"/src/HolSat/sat_solvers/..."` with Windows `.exe` handling (e.g. zchaff/zc2hs at lines 52-65). Bundled solvers built first in `tools/sequences/base-hol` lines 2-3 (`sat_solvers/minisat`, `sat_solvers/zc2hs`). `system_ps`/`protect` from `Systeml`.
- **Oracle tag:** `mk_sat_oracle_thm = mk_oracle_thm "HolSatLib"` (minisatProve.sml:16).

### HolSmt — `src/HolSmt/`
- **`HolSmtLib.{sig,sml}`:** tactics/provers `Z3_TAC`/`Z3_ORACLE_TAC`, `CVC_TAC`/`CVC_ORACLE_TAC`, `YICES_TAC`, plus `z3_tac`/`cvc_tac`/… (metis-style `thm list ->tactic`) and `*_PROVE : term -> thm`. Generic driver `GENERIC_SMT_TAC : (goal -> SolverSpec.result) -> tactic`. Oracle theorems tagged via `Thm.mk_oracle_thm "HolSmtLib"` (HolSmtLib.sml:23).
- **Models / counterexamples — NOT parsed back.** `SolverSpec.sml` defines `datatype result = SAT of string option (* model, should perhaps be a thm *) | UNSAT of Thm.thm option | UNKNOWN of string option`. But every backend collapses SAT to `SAT NONE`: `Z3.sml:11` `SOME ["sat"] => SolverSpec.SAT NONE`; identically `CVC.sml:9`, `Yices.sml:772`. Only the **UNSAT/proof** direction is reconstructed (`Z3_Proof.sml`, `Z3_ProofParser.sml`, `Z3_ProofReplay.sml`, `Z3_ProformaThms.sml`; Alethe for cvc5: `Alethe_Proof*.sml`; `SmtLib*.sml`, `SmtLib_Theories.sml`, `SmtLib_Logics.sml` for encoding). **So there is no existing HOL-term counterexample extraction from SMT** — implementing `get-model` parsing is greenfield; the `SAT string option` slot and `SmtLib_Parser.sml` are the hooks.
- **Solver invocation:** `SolverSpec.make_solver pre cmd_stem post` writes SMT-LIB to `FileSys.tmpName()`, runs `Systeml.system_ps (cmd_stem^infile^" > "^outfile)`, parses `outfile`. `is_configured`/executables from env vars: `HOL4_Z3_EXECUTABLE` (`Z3.sml:24`), `HOL4_CVC_EXECUTABLE` (`CVC.sml:22`), `HOL4_YICES_EXECUTABLE` (`Yices.sml:780`). Trace levels via `Library.trace`.
- **Build:** `src/parallel_builds/core/Holmakefile` (`hol88 HolQbf HolSmt`). Builds an optional Poly heap `smtheap`.

### HolCheck (BDD model checker) — `examples/HolCheck/`
- `holCheckLib.{sig,sml}` (**note: under `examples/`, not `src/holcheck`**). Built only under MoscowML: `tools/sequences/large-theories:6 [mosml]!!examples/HolCheck`. Related BDD infra: `examples/HolBdd`, `examples/muddy` (MuDDy BDD binding, mosml-only). Additional model checking: `examples/logic/temporal_deep/src/model_check`.

### HolQbf — `src/HolQbf/`
- `HolQbfLib.{sig}`: `prove`, **`disprove`**, `decide_prenex`, `decide`, `set_sat_prove` (defaults to `HolSatLib.SAT_PROVE`). Support: `QDimacs.sml`, `QbfCertificate.sml` (certificate/witness reconstruction), `QbfConv.{sig,sml}`, `QbfLibrary.sml`, `QbfTrace.sml`. Note: `disprove`/`decide` are precedent for a prove-or-disprove entry point (§6).

## 4. Random generation & existing property-testing / counterexample tools

- **RNG:** `src/portableML/poly/Random.{sig,sml}` (`structure Random`). API: `type generator`, `newgen`/`newgenseed`, `random : generator -> real`, `range : int*int -> generator -> int`, `rangelist`, `randomlist`. Linear-congruential (Paulson). This is the only general-purpose RNG. (There is also a mosml variant path.)
- **No existing Quickcheck / Nitpick / Kodkod / property-tester** anywhere: grep for quickcheck/counterexample/nitpick/kodkod/model-finder over `.sml`/`.sig` returns nothing outside proof-replay text. This is greenfield.
- **Finite model finder that DOES exist:** `src/metis/mlibModel.{sig,sml}` (Joe Hurd). `type model` over elements `0..N-1`, `parameters = {size:int, fix:fix}`, `new`, `evaluate_term`, `evaluate_formula`, `check`/`checkn`/`count` (satisfying groundings of a formula), `perturb` (random perturbation toward satisfaction). Pre-built `fix` interpretations: `basic_fix`, `modulo_fix` (arithmetic), `heap_fix`, `set_fix` (empty/univ/union/inter/compl/card/in/subset). This is effectively a small bounded model finder already in-tree (used internally by metis for resolution guidance) — directly relevant as a Nitpick-lite prototype, though it is not re-exported through `metisLib`.
- **Name collision:** `src/refute/refuteLib.{sig,sml}` is a *refutation-based FOL prover* (`REFUTE`, `CNF_REFUTE`, `NNF_CONV`, `SKELIM`, AC canonicalization) used by `taut`/`meson`. There is **no** `mlibRefute` in `src/metis`. Choosing the library name "Refute" would clash with `refuteLib`/`src/refute` — worth namespacing.
- Reusable CNF/NNF machinery beyond HolSat: `src/metis/normalForms.{sig,sml}` — `PURE_NNF_CONV`, `CNF_CONV`, `DNF_CONV`, `DEF_CNF_CONV` (definitional), `SKOLEMIZE_CONV`, `PRENEX_CONV`, `ORACLE_DEF_CNF_CONV`.

## 5. New-library conventions (exemplar: `src/HolSmt/`)

- **`Holmakefile`:** sets `INCLUDES = ../hol88 ../integer ../n-bit ...`; `all: $(DEFAULT_TARGETS) selftest.exe`; builds `selftest.exe` from `selftest.uo` with `$(HOLMOSMLC)`; guards a selftest log behind `ifdef HOLSELFTESTLEVEL`; `link-to-sigobj` via `$(HOL_LNSIGOBJ)` under `ifdef HOLBUILD`; optional Poly heap under `ifdef POLY` (`buildheap -o smtheap -b ...realheap ...`).
- **`selftest.sml`:** `open HolKernel Parse boolLib bossLib`; prints banner; checks `X.is_configured()`; `mk_test_fun` gated on configuration; expectation-based test cases. Compare `src/HolSat/selftest.sml`, `src/HolQbf/selftest.sml`.
- **Layout:** one `Lib.sig`/`Lib.sml` public entry, internal modules split by concern (parser/theories/replay/spec), `COPYRIGHT`, `README`.
- **Build wiring:** the src dir is added to `SRCRELNAMES` in `src/parallel_builds/core/Holmakefile` (that's how HolSmt/HolQbf/emit enter the build). Ordered kernel-level libs instead go in `tools/sequences/base-hol` (e.g. `src/refute` line 11, `src/IndDef` line 17, `src/HolSat` line 4, `cv_compute` line 26). AI/tactictoe/holyhammer are in `tools/sequences/core-theories`.
- **Docs:** `Manual/Description/` mdbook. Exemplars: `Manual/Description/HolSmt.smd`, `HolSat.smd`, `HolQbf.smd`, `QuantHeuristics.smd`, `PatternMatchesLib.smd` (add a `*.smd` and list it in `chapters.txt`/`chapter-stems.mk`). Reference-entry docs live under `Manual/Reference/` (per-identifier). Additional manuals: `Manual/Tools/`, `Manual/Developers/`.

## 6. Tactic / goal integration; disprove precedent

- **proofManagerLib / goalStack — `src/proofman/`:** `proofManagerLib.{sig,sml}` (`g`, `set_goal`, `e`/`expand`, `top_thm`, `top_goal`, `p`, `b`, `restart`, `drop`), `goalStack.{sig,sml}`, `goalTree.sml`, `Manager.sml`, `History.sml`, `goalFrag.sml`.
- **Failing with a message:** tactics raise `HOL_ERR` (via `Feedback.mk_HOL_ERR`/`failwith`); diagnostics print via `Feedback.HOL_MESG`/`HOL_WARNING` (see `SolverSpec.sml` usage). A counterexample tool that only *reports* would return normally and print, rather than construct a theorem.
- **Disprove precedent:** `HolQbfLib.disprove`/`decide` (§3) return a theorem for the negation; `SAT_cex` (HolSat) returns the countermodel by exception; `mlibModel` finds falsifying groundings. There is **no** Isabelle-`try`-style umbrella tool. Oracle-tagging pattern for "trusted but unproven" verdicts: `Thm.mk_oracle_thm "TagName"` — see `minisatProve.sml:16` and `HolSmtLib.sml:23`; tags surface via `Globals.show_tags`.

## 7. Relevant type / logic infrastructure

- **Lazy / coinductive datatypes — `src/coalgebras/`:** `llistScript.sml` (lazy lists, `llistTheory`), plus `streamScript.sml`, `lbtreeScript.sml`, `ltreeScript.sml`, `pathScript.sml`, `itreeScript.sml`/`itreeTauScript.sml`, and the general coalgebra framework `coalgAxiomsScript.sml`, `companionScript.sml`. Coinductive relations via `CoIndDefLib` (§2). Executable ML image `src/emit/ML/llistML.sig`.
- **Type classes / overloading:** HOL4 has no type classes. Overloading is purely syntactic via the parser (`Parse.overload_on`, grammar in `src/parse/`); there is no dictionary/instance mechanism to hang generator derivation on — generators would be dispatched on `hol_type` structure via TypeBase, not via classes. The `src/transfer/` package (transfer/parametricity) and `src/quotient/` are the closest to principled type-directed lifting.
- **Finite types / FCP — `src/n-bit/fcpScript.sml` (`fcpTheory`):** finite Cartesian products indexed `0..dimindex(:'N)-1`; `dimindex`, `FINITE (UNIV:'a->bool)` reasoning, `card_dimindex`. Central to words (`wordsTheory`). Directly relevant for encoding finite/bounded domains. Enumerated finite types via `EnumType` (§2).
- **Set theory — `src/pred_set/src/` (`pred_setTheory`):** HOL sets as `'a -> bool`. `pred_setScript.sml`, plus `pred_setLib.{sig,sml}`, `pred_setSyntax.{sig,sml}` (term constructors for IN/UNION/INTER/SUBSET/CARD/…), `PGspec`/`PFset_conv`/`PSet_ind` (set-builder & finite-set convs). Extended: `set_relationScript.sml`, `cardinalScript.sml`, `wellorderScript.sml`, `iterateScript.sml`, `ordinalBasicScript.sml`. `mlibModel.set_fix` already interprets these set operators over a finite domain — a natural bridge to relational (Kodkod-style) logic.

## Summary of the most load-bearing building blocks for Refute

- **Backend 2 (executable tester):** `cv_transLib.cv_eval` (fastest) and `computeLib.EVAL_CONV` for evaluating instantiated properties; `Random` for input generation; TypeBase (`constructors_of`, `size_of`, `EnumType`) for type-directed generator derivation; `EmitML`/`src/emit/ML/*` if native-SML execution is wanted.
- **Backend 1 (bounded model finder):** `mlibModel` is a working in-tree finite model finder to study/reuse; `HolSat` (`SAT_cex`, `dimacsTools`, `SatSolvers`) and `metis/normalForms` provide CNF + solver plumbing; `HolSmt`'s `SolverSpec.make_solver` + `SmtLib*` show the external-solver file/exec/parse pattern (and the `SAT string option` slot is where a Kodkod/SMT model would be parsed back — currently unused). `pred_setTheory`/`fcpTheory` for the relational encoding.
- **Verdict trust:** follow `Thm.mk_oracle_thm "Refute"` for oracle-tagged results, mirroring HolSat/HolSmt. *(Superseded by owner decision D6: no oracles; EVAL certification instead.)*
