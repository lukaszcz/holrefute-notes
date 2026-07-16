# M2 research: HOL→SML extraction & in-process compilation assets

Subagent research report, 2026-07-16, supporting M2 (`Refute_Extract` +
native-SML substrate `Refute_EvalSML`). All paths relative to repo root
`/home/lukasz/dev/HOL/worktrees/nitpick`. Every claim verified by reading
the cited source. Complements `hol4-infrastructure.md` (2026-07-14) and
`m1-hol4-infrastructure.md` (2026-07-15); corrections to those reports are
flagged inline and collected in §7.

---

## 1. EmitML (src/emit/)

### 1.1 Architecture and entry points

`EmitML.sig` (39 lines) exports:

- `datatype elem = DEFN of thm | DEFN_NOSIG of thm | DATATYPE of hol_type
  quotation | EQDATATYPE of string list * hol_type quotation | ABSDATATYPE
  of string list * hol_type quotation | OPEN of string list | MLSIG of
  string | MLSTRUCT of string` (EmitML.sig:18-25).
- `emitML : string(*path*) -> string(*theory*) * elem list -> unit`,
  `eSML : string -> elem list -> unit` (sig:34,37). `eSML d l` = `emitML
  (!Globals.emitMLDir) (d,l)` (EmitML.sml:1535-1536); `emitMLDir` defaults
  to `HOLDIR/src/emit/ML/` (src/prekernel/Globals.sml:165).
- The pretty-printers are exported *separately* and are the genuinely
  reusable core: `pp_type_as_ML : hol_type PP.pprinter`,
  `pp_term_as_ML : string list -> side -> term PP.pprinter`,
  `pp_defn_as_ML : string list -> term PP.pprinter`,
  `pp_datatype_as_ML : (string list * ParseDatatype.AST list) PP.pprinter`
  (sig:13-16; the `string list` is the list of "opened" theories whose
  `<thy>ML.` structure prefix is suppressed, `datatype side = LEFT |
  RIGHT` distinguishes pattern position from expression position).
- Hooks: `reshape_thm_hook : (thm -> thm) ref` (pre-processing of every
  DEFN), `new_pseudo_constr : term * int -> unit`, `pseudo_constr_rws`,
  `is_int_literal_hook`/`int_of_term_hook` (sig:5-9; defaults are
  `intSyntax.is_int_literal`/`int_of_term` — EmitML.sml:56-57, hooks exist
  so `src/emit` need not depend on integers at compile time).

`emit_xML` is strictly file-based: it opens `<Thy>ML.sig` and
`<Thy>ML.sml` output streams, runs `install_consts` (which mutates the
persistent ConstMapML), pretty-prints signature and structure at width 75,
and deletes the files on error (EmitML.sml:1493-1523). There is **no
in-memory entry point** for a whole module; only the four `pp_*` printers
are stream-free.

### 1.2 The term→ML printer (`term_to_ML`, EmitML.sml:331-726)

Dispatch order (EmitML.sml:342-366), each case with its printer:

| HOL form | ML output | where |
|---|---|---|
| variable | name, `^`-prefix stripped (pseudo-constr vars), `_` kept | pp_var 647-658 |
| `if b then x else y` | `if/then/else`, prec 70 | pp_cond 367-386 |
| `ARB` | `raise Fail "ARB"` | pp_arb 585-592 |
| num literal | RIGHT side: `ZERO`/`ONE`/`TWO` or `(numML.fromString "n")`; LEFT (pattern) side: constructor form `ZERO`/`BIT1 …`/`BIT2 …` via pp_comb | pp_num_literal 403-415, pp_num_from_string 387-402 |
| int literal | `(intML.fromString "±ni")` | pp_int_literal 416-427 |
| string literal | native ML string via `mlquote (Literal.relaxed_dest_string_lit tm)` | pp_string 428 (recognizer 80) |
| `[a;b;c]` | `[a, b, c]` | pp_list 429-441 |
| `h::t` | `h::t` at prec 450 | pp_cons 457-468 |
| `MEM x l` | special-cased to `listML.MEM` (because `IN`/`MEM` share set rep) | pp_mem 469-476 |
| `/\ \/ =` applied | infix `andalso`/`orelse`/`=` with precs 400/300/100 | pp_binop 442-456, prec_of 219-223 |
| `(a,b)` | ML tuple (nested pairs flattened only syntactically) | pp_pair 477-489 |
| `let` (incl. paired, `strip_anylet`) | `let val/fun … in … end`; binding printed with `fun` iff lhs is a function application | pp_lets 490-539 |
| paired λ | `fn vstruct => body` | pp_abs 712-724 |
| `combin$FAIL f "msg" args` | `raise (Fail "f: msg")` | pp_fail 574-584 |
| `one` | `()` | pp_one 665 |
| record literal | constructor application via `TypeBase.dest_record` | pp_record 572-573 |
| PMATCH case | `case … of` with OCaml-only guards, gated by `patternMatchesLib.analyse_pmatch`/`is_sml_pmatch` | 309-323, pp_case_with_guard 543-560 |
| TypeBase case | `TypeBase.strip_case` → `case x of pat => rhs \| …` at prec 7 | pp_case 540-542 |
| `(:τ)` (itself) | value-level `(fcpML.ITSELF n)` with `SUMi/MULi/EXPi` for compound index types | pp_itself 593-645 |
| bare `/\`, `\/` | eta-expanded `fn a => fn b => a andalso b` | pp_const 659-664, terms 90-96 |
| constant | ConstMapML lookup → `thyML.name` or bare name | const_map 214, full_name 205-212 |
| constructor application | uncurried: `C(t1,…,tn)` — detection: `TypeBase.is_constructor f` **and** ConstMapML flags it a constructor, or record fake-constructor var | pp_open_comb 667-697 |
| over-applied function | splits at arity of the *generic* constant type | pp_comb 698-711 |

ML reserved words are escaped by suffixing `_` (fix_reserved,
EmitML.sml:143-152). Structure names are `capitalize thy ^ "ML"` — e.g.
`numML`, `wordsML` (ML fn, line 203).

**Definitions** (`pp_defn_as_ML`, 742-778): takes the (universally
quantified conjunction of) equations from the theorem's *conclusion*,
strips foralls/conj, partitions clauses by head constant (same_fn,
730-731), prints `fun f pat = rhs | f pat2 = rhs2 and g … = …`; a clause
whose lhs is not a function application becomes `val`. LEFT-side printing
makes numeric literals appear as `ZERO/BIT1/BIT2` constructor patterns.

**Pre-processing** (`reshape_thm_hook`, 276-280): every DEFN is first
passed through `WORDS_EMIT_RULE o PURE_REWRITE_RULE
[arithmeticTheory.NUMERAL_DEF] o reshape1`, where `reshape1` rewrites
with the registered pseudo-constructor equations + `GEN_BETA_RULE`
(274-275), and `WORDS_EMIT_RULE` (102-118) rewrites word operations into
their `*_itself` forms (defined in `pre_emitScript.sml`: `word_index`,
`w2w_itself`, `sw2sw_itself`, `word_eq`, `word_extract_itself`,
`word_concat_itself`, `fromNum` = `n2w_itself (n MOD dimword(:'a), (:'a))`
— pre_emitScript.sml:5-24).

**Pseudo-constructors** (`new_pseudo_constr`, 282-298): for abstract
datatypes (sets, bags, fmaps) whose "constructors" (INSERT, BAG_INSERT,
FUPDATE) are not TypeBase constructors, an **oracle theorem**
`mk_oracle_thm "EmitML" ([], |- C = \(x1,…,xn). ^C (x1,…,xn))` is
recorded in a persistent AncestryData set `"EmitML.pseudo_constructors"`
(267-273); rewriting with it makes the printer see a variable named
`^C`, printed as a constructor application. `ABSDATATYPE` elements
auto-register all their multi-argument constructors this way
(elemi, 1074-1089).

**Records**: access/update functions get *fake* defining equations built
with `mk_oracle_thm "EmitML fake thm"` over a "fake constructor" variable
`name^"--Record Constr Var"` (mk_record_vconstr 130-141; gen_updates
940-966; gen_accesses 968-986; injected by datatype_silent_defs
988-1009 — note datatype **size functions are disabled**, line 998).

**Datatype emission** (`pp_datatype_as_ML`, 1152-1216): from
`ParseDatatype` ASTs, with type-variable order recovered from the
TypeBase initiality axiom (repair_type_decls, 1127-1150). Records emit as
a single-constructor datatype of the field tuple (1197-1209).

**Eqtypes** (`munge_def_type`, 1419-1428): scans rhs constants whose
*generic* ConstMapML type has `''a` variables; type variables bound to
polymorphic types get promoted to `''`-variables so the printed signature
demands equality types (term_eqtyvars 1407-1412).

**Signature/structure assembly**: pp_sig 1242-1304 (constants of each
DEFN via `consts_of_def` 1223-1227 and `ConstMapML.apply`), pp_struct
1309-1359 (emits a `nonfix` declaration for all defined names + ML infix
list, 1306-1307/1346-1350; `OPEN` elements accumulate the
prefix-suppression list, 1326-1332).

**Constant installation** (`install_consts`, 1445-1482): as a module is
emitted, every newly defined constant/constructor is inserted into
ConstMapML (via `add`, 1436-1443, skipping constants that already have an
exact entry), so later emissions refer to `thyML.name`. `bool$IN` may
only be "defined" by the `set` module (1447-1453); selftest checks
`ConstMapML.apply ``bool$IN``` yields structure `"set"`
(src/emit/selftest.sml:4-7).

### 1.3 ConstMapML (src/emit/ConstMapML.{sig,sml})

- Range: `(bool * string * string * hol_type)` = (is_constructor,
  ML-structure name — HOL theory name, actually — ML value name, generic
  HOL type) (ConstMapML.sml:21-23,101; the printer turns structure `s1`
  into `s1ML.` unless opened — EmitML.sml:205-212).
- Keyed by kernel name with a `TypeNet` per name; `apply` returns the
  **most type-specific** match (smallest total instantiation size, ties
  broken by newest timestamp) (CMap.peek, ConstMapML.sml:54-85; doc
  comment sig:19-32); `exact_peek` for exact type match (88-95).
- Persistent across theories via AncestryData tag `"ConstMapML"` with
  term/type-encoded deltas (133-157) — i.e. insertions made in a
  theory script are replayed when the theory is loaded.
- API: `prim_insert : term * (bool*string*string*hol_type) -> unit`,
  `insert : term -> unit` (structure = its theory, name = its name),
  `insert_cons` (same, constructor flag) (169-185); names containing
  leading/trailing `*` get space-padded to avoid comment syntax
  (check_name 160-166).

**Initial map** (ConstMapML.sml:112-131): `min$=` → `=`, `bool$~` →
`not`, `bool$T` → `true`, `bool$F` → `false`, `bool$/\` → `andalso`,
`bool$\/` → `orelse` (all with empty structure ⇒ unqualified).

**Registrations by the stdlib emit scripts** (beyond the automatic
`install_consts` insertion of every emitted definition/constructor):

- `basis_emitScript.sml`: `pair$,` (line 27); `num$0` ↦ `num`-struct
  `ZERO` as a *constructor* (71-73, repeated at 355-357);
  `option$SOME/NONE` as constructors (503-504); `list$CONS/NIL` (617-618);
  `string$EXPLODE/IMPLODE/ORD/CHR` (721), `string$DEST_STRING`,
  `string$string_lt` (723-724); `STRCAT/STRLEN/STRING` unqualified via
  `prim_insert` (726-730); post-emission re-insert of
  `CHR/ORD/DEST_STRING/string_lt/IMPLODE/EXPLODE` (812-814);
  `words$n2w_itself` as constructor (1187).
- `extended_emitScript.sml`: `llcases/LLCONS/LCONS/LNIL/LUNFOLD`
  unqualified (299-306); `patricia_casts$SKIP1`, `string_to_num`
  (341-342 and 399-402).

**Emitted stdlib modules** (what exists as an executable model): from
`basis_emitScript.sml`: combin, pair, num, set, option, basicSize, list,
rich_list, string, fmap, sum, bit, fcp, words, int, sorting; from
`extended_emitScript.sml`: bag, gcd, llist, patricia, patricia_casts,
state_transformer; `emitOrdinalScript.sml` adds ordinals. The generated
`*ML.sig/sml` files land in `src/emit/ML/` **at build time** — they are
not checked in (`src/emit/ML/README`; `EXTRA_CLEANS = $(wildcard *ML.sig)
$(wildcard *ML.sml)` in src/emit/ML/Holmakefile:2-3). Build hook:
`!!src/emit/ML` in tools/sequences/more-theories:4. (Corrects the
2026-07-14 report's "pre-generated ML images".)

### 1.4 Key representation choices (and why they matter for M2)

- **num** is emitted as `datatype num = ZERO | BIT1 num | BIT2 num`
  (basis_emitScript.sml:86-91) with arithmetic generated from the
  `numeral*` theorems (75-84). It is **not** Arbnum/IntInf; an Arbnum
  bridge exists only as a commented-out stub inside the generated
  structure (268-284). All downstream types inherit this (CHR/ORD go
  through decimal strings! basis:769-771).
- **string/char** map to native `String.string`/`Char.char` with
  handwritten `MLSTRUCT` glue for `EXPLODE/IMPLODE/ORD/CHR/DEST_STRING`
  (basis:755-779).
- **word**: `datatype 'a word = n2w_itself of num * 'a itself`
  (basis:1312-1321); the index type is reified as a value
  `ITSELF : num -> 'a itself` with `SUMi/MULi/EXPi` combinators that are
  introduced by **new_axiom** in the fcp emit theory (basis:1151-1161);
  `fromNum` reduces mod `dimword` (pre_emitScript.sml:22-24); per-size
  helpers `toWordN/fromStringN` are generated for the fixed list
  `[1,2,…,256]` (basis:1189, 1259-1288).
- **int**: `datatype int = int_of_num num | neg_int_of_num num`
  (basis:1445-1447) with equations massaged from `INT_*_REDUCE/CALCULATE`
  theorems (1336-1440).
- **set/fmap/bag** are ABSDATATYPEs (`EMPTY | INSERT 'a set`, linear-time
  ops; the header comment concedes "The implementation is not efficient"
  — basis:362-373, 434-435, 879-880).
- Partiality is handled by *manually* conjoining `FAIL`-theorems
  (`combinTheory.FAIL_THM`) to definitions — e.g. `DIV_FAIL/MOD_FAIL`
  (basis:53-63), `HD_NIL/TL_NIL` (533-543), `THE_NONE` (497-501) — which
  the printer turns into `raise Fail`.

### 1.5 Why "aging", and what is reusable

Evidence of aging: last substantive maintenance is build-system/API-chase
commits (latest touch 2025-03-31, `git log -- src/emit/EmitML.sml`:
"Get src/emit to build without adjoin_to_theory", "Fix src/emit
(phew!)"); the manual still refers to a nonexistent `EmitML.exportML`
(Manual/Description/libraries.smd:1876); num-as-datatype arithmetic;
value-level `new_axiom`s for index arithmetic; OCaml back-end
(`emitCAML`) doubles the code; MoscowML-era supplements (`Meta.installPP`
comments, basis:286).

Reusable for a fresh in-memory extractor:

1. **The dispatch + case/let/literal printing logic** of `term_to_ML` —
   as a *design*, and the four exported `pp_*` printers work in-memory
   today (they return `PP.pprinter`s; `PP.pp_to_string` gives strings).
   But they consult the global ConstMapML and TypeBase, and the
   LEFT/RIGHT numeral asymmetry is tied to the num-datatype choice, so
   for Refute they are a reference implementation, not a library.
2. **ConstMapML as a database design** (kernelname → TypeNet →
   most-specific match, persistent deltas) and its initial bool/min
   mappings; but its stdlib *content* presumes the `<thy>ML` modules
   (numML etc.), which Refute_Extract will not target. Mining value:
   the *list of which constants need primitive treatment* (§1.3), not the
   mapped names.
3. `fix_reserved` (EmitML.sml:143-152), the eqtype computation
   (1374-1428), the same_fn clause partitioning (730-740), the
   FAIL-convention for partiality, and the pseudo-constructor idea
   (rewrite non-free constructors to tupled form before printing).
4. File-based cruft to drop: emit_xML/pp_sig/pp_struct/MLSIG/MLSTRUCT
   plumbing, OCaml path, the `itself`/ITSELF machinery (Refute
   monomorphizes, so index types are concrete), the num datatype
   (map num → IntInf), per-size word helpers.

## 2. The PolyML.compiler idiom

### 2.1 Exact API as used in-tree

`PolyML.compiler : (unit -> char option) * PolyML.Compiler.compilerParameters
list -> unit -> 'a` — takes a character reader and parameters, compiles
**one top-level declaration/expression** per call, and returns a thunk;
*executing the thunk runs the code* (and, by default, enters its bindings
into `PolyML.globalNameSpace` and prints results). Loop until the reader
is exhausted:

- `tools-poly/poly/quse.sml:7-18` (`QUse.use_reader`): `while not (eof())
  do compiler (infn, [Compiler.CPFileName fname, Compiler.CPLineNo line])
  ()` — compile-and-run each declaration of a file, with source-position
  parameters for error messages.
- `src/AI/sml_inspection/smlExecute.sml:30-42` (`quse_string`): same loop
  over `TextIO.openString s` with **no parameters**: `while not
  (TextIO.endOfStream stream) do PolyML.compiler (infn, []) ()`; returns
  `false` on any exception except Interrupt (which is re-raised). This is
  the minimal proven in-tree "execute an SML string" function.
- `tools-poly/Holmake/CompilerSpecific.ML:17-21` (`quietbind`): string
  reader + `[CPOutStream (fn _ => ())]` to suppress compiler chatter.
- `tools-poly/holrepl.ML:66-111`: the HOL REPL separates the two phases —
  `polyCompiler (readin, [CPOutStream TextIO.print])` (compile; a syntax
  error raises `Fail s`, handled at 94-98) then `(code(); NONE) handle
  exn => SOME exn` (run; runtime exceptions reported with
  `PolyML.Exception.exceptionLocation` context, 44-64).
- `tools-poly/holide.ML:722-730`: the full parameter vocabulary —
  `CPOutStream` (compiler output), `CPPrintStream` (top-level value
  printing), `CPErrorMessageProc` (structured error callback),
  `CPCompilerResultFun (parsetree option * code option -> unit -> unit)`
  (intercept result; holide manually enters bindings via
  `#enterVal/enterType/… PolyML.globalNameSpace`, 707-712),
  `CPLineNo`/`CPLineOffset`, `CPBindingSeq`, plus `CPNoCompile true`
  (parse/typecheck only, holide.ML:2-9).
- `src/AI/sml_inspection/smlParser.sml:85-105`: parse *without executing*
  by supplying `CPCompilerResultFun` that stores the parse tree and
  returns a failing thunk, plus `CPNameSpace PolyML.globalNameSpace` —
  the only in-tree `CPNameSpace` use; a **custom namespace record here is
  the sanctioned way to sandbox** generated code away from the global
  namespace if desired.
- `tools-poly/execompile.ML` (structure `BuildHeap_EXE_Compile`): exists
  as PLAN.md §2.4 claims, **but** it is not a run-in-memory helper: it
  compiles `"val () = <fnname> ()"` with `PolyML.compiler (…, [])` to get
  a code object, then `PolyML.shareCommonData`; `PolyML.export
  (objfilename, function)`; `cc -o exe obj $(POLY_LDFLAGS)` and finally
  `OS.Process.exit` (execompile.ML:27-51). It is buildheap's
  make-an-executable path. **Discrepancy flag**: PLAN.md:233-235 cites it
  (together with quse.sml) as "the PolyML.compiler … in-process
  compilation idiom" — the compile step matches, but the
  execute-and-return-results idiom for M2 is `smlExecute.quse_string` /
  `CompilerSpecific.quietbind`, not execompile.

### 2.2 Getting values in and out

In-tree pattern (smlExecute.sml:19-24, 106-146): declare typed global
refs in a *compiled, named* structure — `sml_bool_glob : bool ref`,
`sml_tactic_glob`, `sml_string_glob`, `sml_goal_glob`, `sml_thm_glob`,
`sml_thml_glob` — and compile strings of the form
`"smlExecute.sml_thm_glob := <expr>"` (thm_of_sml, 106-111). Because the
compiled declaration is `val _ = …`, nothing new enters the global
namespace. Type checking doubles as a dynamic type test: `is_thm s =
quse_string ("val _ : Thm.thm = (" ^ s ^ ")")` (79-83). Timeouts are
compiled *into* the string: `tactic_of_sml` wraps the assignment in
`smlTimeout.timeout t f ()` inside the generated program (123-132).
Success/failure is the `bool` from `quse_string`; there is no structured
error recovery (holide's `CPErrorMessageProc` is the richer option).

For M2 this means: `Refute_EvalSML` can declare
`val result_glob : … ref` in its own structure, generate
`structure <Fresh> = struct … end; val _ = Refute_EvalSML.result_glob :=
<Fresh>.run seed` and compile via a `quse_string`-clone. A gensym'd
structure name per compilation avoids rebinding collisions (Poly allows
re-binding the same structure name repeatedly; old bindings are simply
shadowed, which leaks memory across many compilations — the only in-tree
mitigation is process-level isolation, §6).

### 2.3 Error handling and thread safety

- Compile errors: default — error messages go to `CPOutStream`
  (default stdout) and the compiler call raises `Fail` (holrepl.ML:94);
  silence with `CPOutStream (fn _ => ())`, capture structured messages
  with `CPErrorMessageProc` (holide.ML:725).
- Runtime errors: raised by the thunk; capture with `handle` around the
  `()` application (holrepl.ML:105; smlExecute collapses both phases and
  maps any exception to `false`, 40-41).
- Thread safety: nothing in-tree wraps `PolyML.compiler` in a mutex;
  tacticToe executes compiled tactics under `smlTimeout` worker threads.
  The *global-ref result channel* is the unsafe part — concurrent
  compilations would race on `sml_*_glob`; in-tree, parallel execution
  always goes to separate processes (smlParallel.parmap_queue_extern,
  §6). For M2: one compile at a time per process (Refute's backend loop
  is already sequential per problem), or per-thread result refs.

## 3. Definition introspection for extraction

### 3.1 DefnBase — the user-level equation store

Split into `src/1/DefnBaseCore.sig` (registered data) and
`src/coretypes/DefnBase.sig` (adds the `defn` datatype used during
definition-making):

- `datatype defn_thm = STDEQNS of thm | OTHER of thm`;
  `type defn_presentation = {const : term, thmname : kname, thm :
  defn_thm}` (DefnBaseCore.sig:17-18).
- `lookup_userdef : term -> defn_presentation option` — from a constant,
  get its user-facing defining theorem (keyed `("user", {Name,Thy})`,
  DefnBaseCore.sml:134-144); `current_userdefs()`, `thy_userdefs`
  (146-160). `register_defn {tag, thmname}` accepts only tag `"user"`
  usefully (warns otherwise, DefnBaseCore.sml:118-128); storage is
  ThmSetData settype `"userdef"` (106-112), so it is theory-persistent.
- `constants_of_defn : thm -> kname list` and `defn_eqns : thm -> (kname
  * thm) list` (per-constant sub-conjunctions), both raising `nonstdform`
  on non-equational input (DefnBaseCore.sig:19-21).
- Induction: `register_indn : thm * kname list -> unit`, `lookup_indn :
  term -> (thm * kname list) option` (sig:27-28) — the kname list is all
  constants sharing the induction theorem (mutual recursion).

Wiring from `Define`/`tDefine` (src/num/termination/TotalDefn.sml,
`located_qDefine` 859-910): unless attribute `notuserdef` is given, the
attribute `userdef` is attached (line 895) — which stores into the
"userdef" set — and the induction theorem is registered via
`DefnBase.register_indn` (901-908; auto-generated by
`Prim_rec.gen_indthm` for primitive recursions, 896-898). Attribute
`nocompute` suppresses compset import via `trace
"computeLib.auto_import_definitions" 0` (863, 873-875). Tail-recursive
definitions (`tailrecursive` attribute) go through
`tailrecLib.gen_tailrec_define` and are added to EVAL via
`Defn.add_defs_to_EVAL` (847-854).

So the **practical recipe** for `Refute_Extract` given constant `c`:

1. `DefnBase.lookup_userdef c` → `STDEQNS eqns` is the pattern-matching
   presentation the user wrote (post-elaboration); `OTHER` means
   non-standard (e.g. non-equational characterization) — treat as
   non-executable.
2. `DefnBase.lookup_indn c` → termination witness exists (Define only
   succeeds total), and gives the mutual-recursion group via the kname
   list — needed to extract whole SCCs together.
3. Fall back to the global compset entry (§3.2) — this catches constants
   whose equations were added by `computeLib.add_persistent_funs` or
   `Defn.add_defs_to_EVAL` without a userdef registration, and the
   case/constructor equations from TypeBase.
4. `TypeBase.case_def_of ty` / `constructors_of` for case constants and
   constructors (never in DefnBase).

### 3.2 computeLib compset contents — what is actually stored

- `listItems : compset -> ((string*string) * transform list) list` where
  `transform = Conversion of (term -> thm) | RRules of thm list`
  (computeLib.sml:26 = clauses.deplist; clauses.sml:501-503,512-528).
  Key is `(Name,Thy)`.
- **Pitfall 1 — conversions**: entries like the numeral arithmetic
  primitives, `REDUCE_CONV` pieces, `wordsLib` word ops are `Conversion`,
  not theorems; an extractor can not read equations off them. It must
  recognize those constants as *primitives* to be mapped natively
  (num/int/word/string ops — exactly the ConstMapML mining list, §1.3).
- **Pitfall 2 — transformed theorems**: `RRules` theorems are not the
  raw definitions: `bool_compset` strictifies `LET`/`literal_case` and
  *lazyfies* everything else (computeLib.sml:301-310), and
  `add_datatype_info` lazyfies case theorems (line 376) — a lazyfied case
  rewrite has the shape `f x = COND …` restructured for call-by-value; the
  user-shape equations live in DefnBase, so prefer DefnBase and use the
  compset only as an executability oracle.
- **Pitfall 3 — skips**: `set_skip cs c (SOME n)` (computeLib.sml:289-293
  → clauses.sml:279-283) marks constants whose arguments beyond `n` are
  not evaluated (`is_skip`/`partition_skip`, clauses.sml:174-183);
  registered for `COND` (computeLib.sml:310), `combin$K` (SOME 1,
  src/combin/combinLib.sml:10), and users may add e.g. `option_CASE`
  (comment src/coalgebras/llistScript.sml:372-373). Skip entries carry no
  equations; they are persistent deltas (`CLD_set_skip`,
  computeLib.sml:405-431).
- **Pitfall 4 — empty entries**: constants appearing only on rhs's get
  entries with empty transform lists; `unmapped` (= clauses.no_transform,
  computeLib.sml:27) lists those but excludes TypeBase constructors — see
  m1-report item 3 for the correct "everything executable" check.
- `auto_import_definitions : bool ref` (computeLib.sml:15-17) is why the
  global compset usually contains every `Define`d function already;
  `add_persistent_funs` (line 398) is the named-theorem export.

## 4. The executable fragment — type mappings for Refute_Extract

- **num**: map to `Arbnum.num` = `IntInf.int` on Poly/ML
  (src/portableML/poly/Arbnumcore.sml:8-13 — `open IntInf; type num =
  int`); Poly/ML's IntInf is GMP-backed. Truncated subtraction is already
  Arbnum's semantics (`fun (x - y) = if x < y then 0 else IntInf.-(x,y)`,
  Arbnumcore.sml:79) — so HOL `-` on num maps directly to `Arbnum.-`.
  Literals via `Arbnum.fromString`/`fromInt`; recognize with
  `Literal.relaxed_dest_numeral` (src/parse/Literal.sig; EmitML uses it
  at EmitML.sml:64,407). DIV/MOD by zero are unspecified in HOL
  (`FAIL`-massaged in EmitML, basis:53-69) — generated code should raise
  (and the harness treat it as a discarded test) rather than follow cv's
  0-convention, unless mirroring cv semantics is wanted for
  cross-checking.
- **int**: `Arbint.int` = `IntInf.int` (src/portableML/poly/
  Arbintcore.sml:3-12). Recognize literals via `intSyntax.is_int_literal`
  (the EmitML hook default, EmitML.sml:56-57). HOL `int_div/int_mod`
  are floor-division (EmitML derives code from `int_div`/`int_mod`
  theorems with FAIL on 0 — basis:1406-1440); IntInf `div/mod` are also
  floor — but `quot/rem` differ; map `integer$/`→`IntInf.div` etc.
  carefully per operator.
- **char/string**: HOL `string` = `char list` abbreviation with native
  string literals; EmitML's precedent maps both to native
  `Char.char`/`String.string` plus `EXPLODE/IMPLODE/ORD/CHR/DEST_STRING`
  glue (basis:755-779). For Refute, native `string` with
  `String.explode` at the boundary reuses that design without numML
  detours (`ORD c = Arbnum.fromInt (Char.ord c)`).
- **'a word**: TypeBase entry is nondatatype (nchotomy
  `ranged_word_nchotomy`, size `w2n` — src/n-bit/wordsScript.sml:941-946;
  see m1 item 18). Since Refute monomorphizes, each occurring width is
  concrete: get it as `Arbnum` via `fcpLib.index_to_num` /
  `wordsSyntax.size_of` (src/n-bit/fcpLib.sig, wordsSyntax.sig:5-13).
  Extraction: represent `word<n>` as `IntInf` (or fixed `Word64` for
  n≤64) with every operation reduced mod `2^n`; `n2w` ↦ `fn m => m mod
  dimword`, `w2n` ↦ identity — exactly EmitML's `fromNum` semantics
  (pre_emitScript.sml:22-24) minus the ITSELF machinery. Signed ops
  (`word_asr`, `w2i`, `word_lt`) need the msb split as in the
  `word_*_n2w` theorems EmitML compiles from (basis:1218-1248).
- **rat/real**: no TypeBase registration found (grep for
  `mk_nondatatype_info|TypeBase.export` under src/real, src/rat: no
  hits) and no constructor set — **outside the executable fragment**;
  EVAL-level rational arithmetic exists only as compset conversions
  (e.g. RealField.sml:472 real_rat_compset). Refute policy (per PLAN):
  unsupported.
- **pairs/options/lists/sum/unit**: native `*`, `option`, `list`,
  a two-constructor datatype, `unit` — as EmitML does
  (pairs EmitML.sml:477-489; option basis:510-511 maps onto
  `Option.option`; lists native; sum emitted as `datatype sum = INL 'a |
  INR 'b`, basis:926-931; `one` ↦ `()` EmitML.sml:665).

### cv_compute has a native SML evaluator — in the kernel

`cv_computeLib.cv_compute` is a thin wrapper over the **kernel primitive**
`Thm.compute` (cv_computeLib.sml:131-138), implemented in
src/thm/Compute.sml: cv code equations are compiled to a first-order AST
`cexp` (`Const/Var/Monop/Binop/App/If/Let`, Compute.sml:85-91) over
values `datatype cval = Num of Arbnum.num | Pair of cval * cval` (82-83),
then run by a direct SML interpreter `exec` (110-126) with Arbnum
arithmetic; totality conventions: `fst/snd` of a Num is 0, div/0 = 0,
mod x 0 = x, `If` tests Num≠0 (134-147). So HOL4 already ships a
trusted-path native evaluator whose speed comes from IntInf — the M2
native substrate's win over cv is therefore *not* arithmetic, it is
(a) native datatypes instead of cv encodings, (b) no theorem/term
traffic per test case, (c) in-loop generation (seeds → values without
building HOL terms), and (d) `cv_eval` requires closed terms and EVAL
post-processing (`cv_eval = cv_eval_pat (cvEval EVAL)`,
automation/cv_transLib.sml:1069; closedness check 973-975).

## 5. Random and timing primitives for generated code

- **Random** (src/portableML/poly/Random.sig, impl Random.sml): Paulson
  LCG; `newgenseed : real -> generator` (deterministic), `newgen : unit
  -> generator`, `random : generator -> real` in [0,1), `randomlist`,
  `range : int*int -> generator -> int` in [min,max) (Fail if min>max),
  `rangelist`. Generated native code can `open Random` directly — it is
  in the core heap. Note ints only up to `int` range; for big random
  nums compose digits.
- **Timeout.apply** (src/portableML/poly/concurrent/Timeout.sml:12-31):
  wall-clock; registers an `Event_Timer` request that interrupts the
  *current* thread, runs `f x` under the original interrupt attributes,
  raises `TIMEOUT elapsed`. Works without forking — appropriate for
  wrapping a whole substrate run.
- **smlTimeout.timeout** (src/AI/sml_inspection/smlTimeout.sml:55-82):
  forks a worker with `[InterruptState InterruptAsynchOnce,
  EnableBroadcastInterrupt true]` (49-50), waits on a condition variable
  with deadline, then `interruptkill`: `Thread.interrupt`, busy-poll
  `Thread.isActive` up to 10^8 iterations, and **`Thread.kill` as last
  resort** with a "thread killed" warning (21-33). `ParList.interruptkill`
  similarly polls 1000×1ms then kills (src/portableML/poly/concurrent/
  ParList.sml:15-26).
- **Interrupts vs tight loops**: no in-tree document states Poly/ML's
  delivery points, but the code's defensive design is explicit evidence
  of what it assumes: async interrupts are only *observed* at safe points
  (allocation/function-call/test points), so both kill-fallbacks exist
  precisely because an interrupted computation may not die. Isabelle's
  `Timeout.apply` (same-thread interrupt) has no kill fallback — it
  assumes ordinary allocating ML code. **Design consequence for
  generated QC loops**: value generation allocates constantly, so
  interrupts will normally be honored; but a generated property over
  e.g. machine-word arithmetic could loop allocation-free. Emit the test
  loop with an explicit iteration budget and a periodic
  deadline/counter check (e.g. every 2^k iterations) instead of relying
  on `Thread.interrupt`; keep `Thread.kill` out of the design (it can
  corrupt shared state; in-tree it is a warned last resort).
- **Correction to m1 report §1**: a first-past-the-post race combinator
  now exists: `ParList.get_some : ('a -> 'b option) -> 'a list -> 'b
  option` forks a `Standard_Thread` per element, publishes under a mutex,
  waits on a condition variable, and interrupt-kills losers
  (src/portableML/poly/concurrent/ParList.sml:28-88; added in commit
  1f7ea3c20 "Add ParList racing combinator").

## 6. Precedents for in-memory compile-and-run of generated code

- **TacticToe** is the only in-tree consumer of runtime SML compilation:
  `src/tactictoe/src/tacticToe.sml`, `tttToken.sml`, `tttEval.sml` call
  `smlExecute.quse_string`/`tactic_of_sml` to turn generated tactic
  strings into values (§2.2 pattern: typed global refs + `val _ =`
  assignments, timeout compiled into the string, `Tactical.VALID`
  wrapping — smlExecute.sml:121-132). HolyHammer does **not** compile SML
  at runtime (no `quse_string`/`PolyML.compiler` hits under
  src/holyhammer; it exports files to external provers and reconstructs
  with metis).
- **Namespace hygiene**: nothing in-tree uses a private namespace for
  executed code (smlParser passes `CPNameSpace PolyML.globalNameSpace`
  for *parsing* only, smlParser.sml:101). Pollution is avoided by
  convention: compile only `val _ = <qualified ref> := <expr>`
  declarations. If Refute wants true isolation, `CPNameSpace` with a
  fresh mutable namespace record (falling back to the global one for
  lookups) is available but unproven in-tree; a simpler proven scheme is
  gensym'd structure names.
- **Output control**: `smlRedirect` (src/AI/sml_inspection/
  smlRedirect.sml) stacks POSIX-level stdout redirections — used to keep
  compiled code from spamming the session; `CPOutStream (fn _ => ())`
  silences the compiler itself (CompilerSpecific.ML:20).
- **Process-level isolation** (when in-process is too risky/parallel):
  `smlParallel.parmap_queue_extern` spawns `buildheap` worker processes
  that communicate through generated script files (smlParallel.sml:
  worker_start 370-399); `smlExecScripts.exec_script` runs one script in
  a fresh process, picking the right heap via `hol heapname`
  (smlExecScripts.sml:29-40, sig). This is the fallback pattern if a
  generated test must survive segfault-class failures; note HolRefute
  already builds its own `refuteheap` (src/HolRefute/, gitignored per
  commit 0da50d197).
- **In-process shared-memory parallel map**: `smlParallel.parmap_exact/
  parmap_batch/parmap_queue` fork raw threads with `InterruptState
  InterruptAsynch` and busy-wait joins (smlParallel.sml:39-76,143-205) —
  workable for running many *already-compiled* test thunks, with the
  same interruptibility caveats as §5.

## 7. Summary of discrepancies / corrections to earlier documents

1. **PLAN.md:233-235** ("`tools-poly/execompile.ML`, `tools-poly/poly/
   quse.sml` — the `PolyML.compiler` (reader + params → thunk) in-process
   compilation idiom"): path and API shape confirmed, but execompile.ML
   is a compile-to-executable-and-exit helper (PolyML.export + cc link +
   `OS.Process.exit`, execompile.ML:27-51). The in-process
   compile-*and-run* precedent to follow is `smlExecute.quse_string`
   (+ global-ref result channel) and `CompilerSpecific.quietbind`.
2. **m1 report §1** "no first-past-the-post/race combinator exists":
   outdated — `ParList.get_some` (src/portableML/poly/concurrent/
   ParList.sml) was added since (commit 1f7ea3c20).
3. **2026-07-14 report §1** "Pre-generated ML images under src/emit/ML":
   the `*ML.sig/sml` files are build products regenerated from
   `basis_emitScript.sml`/`extended_emitScript.sml` and cleaned by
   `EXTRA_CLEANS` (src/emit/ML/README, src/emit/ML/Holmakefile:2-3).
4. **EmitML num ≠ Arbnum**: the module-header comparison table
   ("numTheory — Arbnum", EmitML.sml:9) is aspirational; the emitted num
   is the ZERO/BIT1/BIT2 datatype (basis_emitScript.sml:86-91) and the
   Arbnum bridge is commented out (basis:268-284). PLAN's "mine
   ConstMapML, write a fresh extractor" is the right call; mapping num
   to IntInf is the single biggest speed/simplicity divergence from
   EmitML.
5. Minor: `DefnBase` lives in src/coretypes/DefnBase.sig over
   src/1/DefnBaseCore.sig (not "src/1/DefnBase").
