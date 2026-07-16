# M2 research: cv_compute / cv_transLib as a property-testing substrate

Scope: everything a "cv substrate" for HolRefute (PLAN.md §3.3, option 2:
whole-test-loop-as-HOL-function) needs to know about the cv ecosystem.
All claims cite `file:line` in this checkout
(`/home/lukasz/dev/HOL/worktrees/nitpick`).

Bottom line up front: **cv_eval itself is side-effect-free, but every
`cv_trans` (and any from/to derivation for a new datatype, which can be
triggered even by a plain `cv_eval`) makes *persistent* definitions and
theorem saves in the user's current theory segment.** There is no temp/local
mode in cv_transLib. Fresh-function-per-refute-call is therefore only viable
with an explicit cleanup protocol (delete_const/delete_binding + scrub, which
the kernel's own `try_theory_extension` pattern validates and whose staleness
propagates into the persistent theorem-set deltas), or by restricting the
substrate to a once-translated deep-embedded interpreter. Details in §3.

---

## 1. cv_transLib API surface

Signature: `src/num/theories/cv_compute/automation/cv_transLib.sig:1-29`.

```
val cv_trans          : thm -> unit
val cv_trans_pre      : string -> thm -> thm          (* pre name *)
val cv_trans_pre_rec  : string -> thm -> tactic -> thm
val cv_trans_rec      : thm -> tactic -> unit
val cv_auto_trans / _pre / _pre_rec / _rec            (* same shapes *)
val cv_trans_deep_embedding : conv -> thm -> unit
val cv_eqs_for  : term -> thm list
val cv_eval     : term -> thm
val cv_eval_raw : term -> thm
val cv_eval_pat : pat -> term -> thm
val cv_termination_tac : tactic
val measure_args : int list -> thm -> thm
```

The Manual documents the eight translation entrypoints
(`Manual/Description/libraries.smd:2326-2338`): `cv_trans*` fail on a
constant with no known translation; `cv_auto_trans*` recurse into unknown
constants (worklist loop `cv_transLib.sml:823-844`). `_pre` variants let a
precondition survive and return its definition; the non-`_pre` variants fail
if a nontrivial precondition arises (`cv_transLib.sml:661-672`:
"Precondition generated! Use `cv_trans_pre`..."). `_rec` variants take a
tactic for the cv-side termination goal (`cv_transLib.sml:674-678`).

Input: a theorem of defining equations for an existing HOL constant (the lhs
head must be a `dest_thy_const`-able constant — `cv_transLib.sml:186-188`).
Output theorem of a `_pre` variant: the precondition's defining equations
(from `Hol_reln`, see §2.4); the main result is *stored*, not returned.

### What one successful `cv_trans f_def` stores (all persistent)

For a function `f`:

1. **A new constant `cv_f`** (name `"cv_" ^ name`, primed if taken —
   `cv_transLib.sml:190`), defined by one of
   (`define_cv_function`, `cv_transLib.sml:102-127`):
   - `new_definition (name ^ "_def", ...)` if non-recursive (line 112-113);
   - `tailrecLib.tailrec_define (name ^ "_def")` if tail-recursive
     (line 114-115) — this itself proves existence via `WhileTheory.TAILREC`
     and calls `new_specification` (`tailrecLib.sml:206-215`), so no
     termination proof, but a persistent constant + spec binding;
   - `tDefine name [ANTIQUOTE cv_def_tm] tac` otherwise (line 116-123), with
     an auto-generated `cv_size`-sum measure and `cv_termination_tac`
     (`cv_transLib.sml:23-28,35-73`); a `tDefine` additionally stores the
     usual `_ind` theorem. On failure: `failwith "You need to prove a
     termination goal"` (line 124-127).
   All of these go through `boolSyntax`-level definition functions, which
   **auto-register the definition in DefnBase's persistent "userdef"
   ThmSetData set** (`src/1/boolSyntax.sml:326-348`, esp. 338-342 — the
   `userdef` attribute is added unless the name `Theory.is_temp_binding`).
2. **A saved theorem `cv_f_thm[cv_rep]`**:
   `save_thm(thm_name ^ "[cv_rep]", result)` (`cv_transLib.sml:478-485`).
   The `[cv_rep]` attribute records a persistent delta in the `cv_rep`
   ThmSetData set (`cv_memLib.sml:60-73,121-122`, built on
   `ThmSetData.export_with_ancestry`), which is exported with the theory and
   replayed in descendants.
3. **If a precondition arises**: a new constant `f_pre` defined via
   `Hol_reln` (`cv_transLib.sml:298-310`) — i.e. an inductive definition
   with its rules/ind/cases theorems stored — and the combined cv_rep
   theorem saved as in (2). The library prints a proof skeleton for
   `Theorem f_pre[cv_pre]: !x. f_pre x` (`cv_transLib.sml:487-518`). If no
   `_pre` variant was requested, simple preconditions are auto-proved by an
   internal tactic (`cv_transLib.sml:311-337`), else translation stops.
4. **For every datatype whose from/to encoders don't exist yet** (also
   triggered by plain `cv_eval` on a term of a new type, see §2.2):
   `cv_typeLib.define_from_to` makes
   - `from_<thy>_<ty>` constants via `zDefine` (`cv_typeLib.sml:514-515`),
   - `to_<ty>` constants via `new_definition` or `Defn.tprove∘Hol_defn`
     (`cv_typeLib.sml:629-641`),
   - saved theorems `from_..._def[compute]`, `to_..._def[compute]`,
     `from_..._thm[cv_from_to]` (`cv_typeLib.sml:761-772`),
   - `cv_rep_<ty>_datatype[cv_rep]` (`cv_typeLib.sml:361-368`).
   (`zDefine` avoids computeLib registration but is still a persistent
   definition.)
5. **cv_auto_trans only**: for each higher-order argument instantiation, an
   abbreviation constant via `new_definition` (`cv_transLib.sml:770`) plus a
   saved `<name>_ho[cv_rep]` theorem (`cv_transLib.sml:825-832`); and — the
   one place the library itself does cleanup — a *throwaway* `Define` used
   solely to harvest an induction theorem, followed by
   `Theory.delete_binding` + `Theory.delete_const` (`cv_transLib.sml:773-786`)
   with the induction theorem re-registered via `DefnBase.register_indn`.
6. `cv_trans_deep_embedding` (for `|- c = <big literal>`): defines
   `<c>_cv` via `new_definition`, saves `<c>_cv_eq` (registered with
   `DefnBase.register_defn`) and `<c>_cv_thm[cv_rep]`
   (`cv_transLib.sml:880-899`).
7. Module load time: `computeLib.add_funs [cv_fst_def,cv_snd_def]`
   (`cv_transLib.sml:968`) — one-time, global.

**Everything above persists on `export_theory`** — they are ordinary
definitions/`save_thm`s; nothing uses `Theory.temp_binding`. Re-running a
`cv_trans` in a non-interactive script hits the usual rebinding rules
(`Theory.sml:328-345`: rebinding allowed only when `Globals.interactive` or
the `Theory.allow_rebinds` trace is set — cv_typeLib sets that trace around
its own from/to definitions, `cv_typeLib.sml:514,641,761`, but cv_transLib
does not for the `cv_f` definitions).

### cv_eval / cv_eval_raw / cv_eval_pat

`cv_eval_pat` (`cv_transLib.sml:973-1065`):
- requires a **closed** term (`cv_transLib.sml:974-975`,
  `Manual/Description/libraries.smd:2311-2313`);
- derives a `cv_rep` theorem for the input term (`cv_rep_for [] tm`),
  fetches `from_to_thm_for (type_of tm)` (may **define new from/to
  functions** — persistent, §2.2), collects code equations with
  `cv_eqs_for` (§4), runs `cv_computeLib.cv_compute`;
- `cv_eval_raw = cv_eval_pat cvRaw` (line 1067) returns
  `|- (pre ==>)? tm = to_<ty> <cv literal>` — the rhs is the *decoder
  applied to the raw cv value*, not the HOL value. Shape comes from
  `cv_rep_eval`: `cv_rep p y f x ==> from_to f t ==> p ==> x = t y`
  (`cv_repScript.sml:31-37`) with the `y` inside evaluated
  (`cv_transLib.sml:986-993`).
- `cv_eval = cv_eval_pat (cvEval EVAL)` (line 1069) additionally runs EVAL
  on the rhs to produce the ordinary HOL value ("Using EVAL to convert from
  cv to original types", line 998-1001) — for large results this EVAL is
  the slow part, which is exactly why `cv_eval_raw` exists.
- `cv_eval_pat` with `cvName "x"` patterns **defines new constants**
  (`new_definition`, `cv_transLib.sml:1011-1027`) to abbreviate large
  results — avoid in a testing library.
- Any unproved precondition surfaces as an implication in the result
  (discharged by rewriting with the `[cv_pre]` set during translation —
  `cv_repLib.sml:215-223`).

For M2: `cv_eval_raw` on a loop returning `:('a # ...) option` gives
`|- loop ... = to_option ... (Num 0 | Pair ...)`; the `cv` literal is tiny
(counterexample bindings), so decoding it with EVAL or SML-side destructors
is cheap. This matches the PLAN's "one cv_eval_raw call per chunk".

---

## 2. The translatable fragment

### 2.1 The cv type

`:cv` = binary tree of naturals: `Num num | Pair cv cv`
(`src/num/theories/cvScript.sml`; interpreter datatype
`src/thm/Compute.sml:82-83`).

### 2.2 Types

Built-in from/to encodings (`cv_typeLib.sml:131-160`): `unit`, `bool`,
`num`, `char` (`cv_typeScript.sml:54-65`), `int` (`:70-85`), `rat`
(`:90-104`), `'a word` for any index type (`from_word (w) = Num (w2n w)`,
`cv_typeScript.sml:110-121`), and compositionally `pair`, `sum`, `option`,
`list` (hence `string = char list`; string-specific machinery incl.
string-keyed finite maps in `cv_string_fmapScript.sml:1-25`).

Arbitrary user datatypes: `cv_typeLib.define_from_to` /
`rec_define_from_to` auto-derives encoders from `TypeBase` (induction,
constructors, case_def — `cv_typeLib.sml:385-780`), including mutual
recursion, nested recursion through list/option/sum/pair, polymorphic
parameters, and datatypes containing words (selftest exercises all of these:
`automation/selftest.sml:11-49`). **Records work** — translated via
`remove_fupd_conv` preprocessing (`cv_repLib.sml:205`) and tested at
`automation/selftest.sml:111-131`. `sptree` is pre-done
(`cv_stdScript.sml:366-408`). Derivation is *demand-driven*: `cv_rep_for`
calls `rec_define_from_to` the moment it meets a constructor or case of an
unregistered type (`cv_repLib.sml:110-118`), so even a bare `cv_eval` can
create from/to definitions.

**Not supported:**
- **Function types anywhere in a data position.** `from_to_for` fails with
  "cv translator does not support function types"
  (`cv_typeLib.sml:186-192`); constructors with function-typed arguments are
  rejected ("Higher-order constructor", `cv_typeLib.sml:458-479`); function-
  typed *arguments* of a translated function are rejected in preprocessing
  ("Definition of X is higher-order due to the following arguments" /
  "Argument contains function type", `cv_transLib.sml:434-455`).
  Selftest confirms: a rosetree with a `num -> num` field and an
  `apply_list (f::fs)` function both fail (`automation/selftest.sml:253-271`).
  Workaround pattern for function-valued *state*: encode as sptree/alist —
  `examples/cv_compute/finite_fun_exampleScript.sml:12-30`.
- **`real`** — no from_to (only `int` and `rat` among the ordered fields).
- `itself`, abstract types without TypeBase info, etc. — anything
  `TypeBase.induction_of` can't serve.

### 2.3 Term forms

Handled by `cv_rep_for` (`cv_repLib.sml:133-261`) and its preprocessing:
- if-then-else, `let` (compute primitive supports LET —
  `Compute.sml:224-232`), datatype `case` (converted to LET-of-case and
  matched against generated per-datatype cv_rep case theorems,
  `cv_repLib.sml:135-148`, `cv_typeLib.sml:213-359`), `num` case
  (`cv_primScript.sml:146-154`), paired lambdas/tupled arguments (rewritten
  to `pair_case`, `cv_repLib.sml:159-202`).
- **Higher-order calls** (`MAP f`, `GENLIST`, `FOLDR (λ(x,y)...)`) only via
  `cv_auto_trans`, which *specializes*: it instantiates the HO callee's
  definition with the concrete functional argument and defines a fresh
  first-order constant per instantiation (`inst_ho_args`,
  `cv_transLib.sml:735-788`); `[cv_inline]` theorems provide alternative
  first-order presentations (e.g. `GENLIST = genlist 0`,
  `automation/selftest.sml:91-109`). Consequence: lambdas invented at
  *evaluation* time under an HO combinator are not covered by any stored
  cv_rep pattern and fail.
- **Partial application / missing arguments**: eta-expanded in
  preprocessing (`adjust_def`, `AP_THM`, `cv_transLib.sml:421-432`;
  `missing_arg = K` works, `automation/selftest.sml:259-264`).
- Mutual recursion: yes (`xx_yy_depth`, `automation/selftest.sml:72-83`;
  `even/odd`, `:229-245`).

### 2.4 Failure mode and preconditions

On an untranslatable subterm, `cv_repLib` raises
`NeedsTranslation (stack, tm)` (`cv_repLib.sig:7`, `cv_repLib.sml:119`).
Plain `cv_trans` converts this into a printed stack trace ("Translation
failed at: ... Translation of X needs Y : ty. Stopping.") and a `HOL_ERR`
(`cv_transLib.sml:638-659`). `cv_auto_trans` instead pushes the needed
constant's definition (found via `DefnBase.lookup_userdef`,
`cv_transLib.sml:339-342`) onto its worklist, with a loop detector
(`cv_transLib.sml:790-811`).

Preconditions arise when a cv_rep used in the derivation has a nontrivial
guard — partial functions (`HD`, `EL`, `OUTL`: `cv_stdScript.sml:63,108`),
`ARB` branches, or under-specified constants (`automation/selftest.sml:
141-166`). Burden: the pre is a new inductively-defined predicate; to get
unconditional cv theorems the user proves `!x. f_pre x` and tags it
`[cv_pre]` (skeleton printed at `cv_transLib.sml:506-515`; discharge happens
by rewriting with `cv_pre_thms()` at `cv_repLib.sml:215-223`). Undischarged
preconditions "bubble up through further translations, and must be
discharged for any term used with cv_eval"
(`Manual/Description/libraries.smd:2344-2346`).

For M2 this argues for generating *total* test-loop functions by
construction (complete pattern matches, no `HD`/`EL`), so plain `cv_trans`
suffices and no pre obligations appear.

---

## 3. Termination and runtime definitions — the feasibility question

### 3.1 Termination

- The **input** must already be a defined HOL constant with equations
  (i.e. Define/tDefine/... has already happened; termination of the HOL
  function is already settled). `_pre`-less translation of recursive
  functions additionally needs an induction theorem registered in DefnBase
  (`lookup_indn`, `cv_transLib.sml:284-294` — error says "failed to find a
  suitable induction theorem in DefnBase ... Use cv_trans_pre instead").
- The **cv version** gets a fresh termination obligation only when it is
  genuinely recursive and not tail-recursive: tail-recursive cv defs use
  `tailrecLib` (no proof; `cv_transLib.sml:114-115`), otherwise `tDefine`
  with auto-generated `cv_size` measures tried in combination
  (`cv_transLib.sml:35-73,116-123`), user hints via `measure_args`
  (`cv_transLib.sml:373-390`) or a `_rec` variant's tactic
  (`cv_termination_tac` exported for reuse, `cv_transLib.sml:23-28`).
  A fuel-indexed test loop (`loop 0 s = NONE ∧ loop (SUC n) s = ...`) is
  primitive-recursive in the fuel and will go through either the
  tail-recursion path or the automatic measure without user interaction.

Caveat: `tailrecLib`-defined cv functions are logically total but their
*interpreter execution* diverges wherever the recursion doesn't bottom out —
`Thm.compute` has no step limit (interpreter `Compute.sml:110-126`). A
substrate must be fuel-bounded by construction (M2's size loop already is).

### 3.2 Runtime definitions: what a fresh function per refute call costs

To translate a per-goal test loop you must first *define* it
(`Define`/`tDefine`/`new_definition`), because cv_trans's input is equations
for a constant (§1). At runtime, in the user's current theory segment, one
refute call would create at minimum:

- constant `loop` + binding `loop_def` (+ `loop_ind` if tDefine) + a
  persistent "userdef" ThmSetData delta (`boolSyntax.sml:338-342`);
- constant `cv_loop` + `cv_loop_def` (+ possibly `cv_loop_ind`) + userdef
  delta;
- theorem `cv_loop_thm` + `cv_rep` set delta;
- possibly from/to constants and their four saved theorems per new datatype
  in the goal (usually a one-time cost per type, cached across calls — the
  lookup goes through the persistent `cv_from_to` set,
  `cv_typeLib.sml:160-193`);
- possibly HO-specialization constants from `cv_auto_trans`.

All of it is exported by `export_theory` if left in place. **cv_transLib
has no temp/local mode**: names are hardcoded, no `Theory.temp_binding`, no
`[local]` attributes.

### 3.3 Cleanup mechanisms the sources actually support

- `Theory.delete_const : string -> unit` and
  `Theory.delete_binding : string -> unit` (`Theory.sig:32-33`,
  `Theory.sml:428-435`) remove a constant from the signature / a fact from
  the segment. `Theory.scrub()` (`Theory.sig:129`, `Theory.sml:543-558`)
  then removes all facts that became out-of-date. `export_theory` itself
  scrubs (`Theory.sml:985`), so stale facts never hit disk.
  **The kernel itself uses exactly this combination to revert theory
  extensions**: `try_theory_extension` diffs `constants"-"`/`types"-"`
  before/after, then `map delete_const new_cnames; scrub()`
  (`Theory.sml:1183-1207`). This is the strongest precedent for a
  "snapshot, run, revert" wrapper around `Define + cv_trans`.
- **ThmSetData deltas self-heal**: for `export_with_ancestry` sets
  (`cv_rep`, `cv_pre`, `cv_from_to`, `userdef`), a stored delta is
  up-to-date only if `can DB.fetch_knm` on the theorem name
  (`ThmSetData.sml:245-246,264`); the segment-data scan triggered by theory
  events (incl. `DelBinding`, `DelConstant`) partitions deltas and rewrites
  the stored list without the stale ones
  (`AncestryData.sml:195-226`, P = uptodate_delta at `:262`; analogous
  `revise_data` machinery with a warning for `new_exporter` sets,
  `ThmSetData.sml:142-184`). So `delete_binding`/`delete_const` do propagate
  to what gets exported.
  Residual wart: the *in-memory global values* (the `cv_rep_thms()` pattern
  list, the userdef DStab) keep the already-applied entries for the session
  (`cv_memLib.sml:60-73` — `apply_to_global` has no remove path for ADDs;
  DefnBase remove only via explicit REMOVE delta, `DefnBaseCore.sml:100-108`).
  Stale cv_rep patterns mention now-deleted constants so they can never match
  a future term, but they linger and marginally slow `match_memory`
  (`cv_repLib.sml:18-33` scans the whole list).
- `Theory.temp_binding` (`Theory.sig:17-19`): bindings under a temp name are
  dropped at export (`Theory.sml:986-987,1047-1048`) and skip userdef
  auto-registration (`boolSyntax.sml:338-339`) — but it only helps for
  *bindings*; **constants always persist unless delete_const'd**, and
  cv_transLib doesn't let you choose the binding names anyway.
- ThmSetData's attribute machinery does have a session-local mode
  (`local_attrfun`, applied for `Theorem foo[local,cv_rep]`, records no
  persistent delta — `ThmSetData.sml:278-285`; used in the wild at
  `automation/selftest.sml:238-242`), but cv_transLib's internal
  `save_thm(...^"[cv_rep]",...)` always takes the persistent path.
- `zDefine` (used by cv_typeLib for from-functions, `cv_typeLib.sml:514`)
  only skips computeLib registration; still a persistent definition.

### 3.4 Blunt assessment and options

The PLAN.md §3.3 idea "define + cv_auto_trans + cv_eval_raw a fresh loop per
refute call" **cannot be done without touching the user's theory**. The
options the sources support:

**(A) Snapshot/revert wrapper (full whole-loop translation).** Record
`Term.constants "-"` and the binding set before; run
`Define/tDefine + cv_trans + cv_eval_raw`; afterwards `delete_const` every
new constant, `delete_binding` every new binding (or rely on scrub), as in
`Theory.sml:1192-1207`. Exported theory stays clean (scrub at export +
delta self-healing). Costs: in-memory clutter in cv_rep/userdef global
values; each call re-proves cv termination and re-runs translation; must be
careful to *keep* (not delete) demand-derived from/to encodings for user
datatypes, or they'll be re-derived every call — better: run the type
registration once and only revert the per-goal loop function. Risk: relies
on `delete_const`, documented-but-sharp kernel surgery; needs a regression
test that an exporting script using refute produces a byte-identical theory.

**(B) One-time deep-embedded interpreter (no runtime definitions).** Define
*once, in HolRefute's own theory*: the test-plan IR datatype (M1-D2 already
has plan IR), a value universe, an interpreter
`run_plan : plan -> num -> num -> (bindings option)` and the PRNG, and
`cv_trans` them at build time. At refute time only *terms* are built:
`cv_eval_raw “run_plan ^plan_lit seed n”`. Zero theory pollution.
Limitation: the property must be *interpretable* by `run_plan`, i.e. the IR
must include the goal's constants — which is only possible for a fixed
first-order expression language, not arbitrary user constants. Hybrid: make
the plan's `Test` node carry a *cv-translated user constant* applied via a
generic `apply`-through-cv hook — not expressible, since cv functions can't
be data (§2.2). So (B) alone covers only goals within a fixed language.

**(C) Per-chunk term, no fresh function.** Skip the loop-in-HOL; keep the
schedule loop in SML and issue one `cv_eval_raw` per *candidate batch* over
a term built by substitution into the (already-translated) user constants:
e.g. `“MAP (λx. P_const x) ^(literal list of candidates)”` fails (fresh
lambda under MAP, §2.3), but `“FILTER P_const ^candidates”`-style terms with
`P_const` a defined constant work — which still requires the *property* to
be a defined constant... i.e. one runtime `Define + cv_trans` of `P` per
goal, but not of the loop/generators. This shrinks option (A)'s footprint
(one constant pair per goal) and keeps generators/loop as (B)-style
pre-translated machinery taking the candidate stream or seed as data.

Recommendation to carry into design: (B)-style pre-translated loop +
generators keyed by a deep plan, with the property compiled per-goal via a
minimal (A)-style define+cv_trans+revert of a single `prop : args -> bool`
constant, and the whole cv substrate declared inapplicable (fall back to
EVAL substrate) whenever `cv_trans` of `prop` fails — consistent with
PLAN.md line 670 ("strictly best-effort; Auto falls back").

Note also: cv_trans **works fine on constants from ancestor theories**
(`add_prefix` uses the defining theory's name, `cv_transLib.sml:175-178`;
cv_stdScript translates listTheory/sptreeTheory constants from a different
theory), so pre-translating HolRefute's own machinery in refuteTheory is
squarely the intended use.

---

## 4. cv_eval mechanics and performance

Pipeline (`cv_eval_pat`, `cv_transLib.sml:973-1065`):
1. `cv_rep_for [] tm` — derive `|- cv_rep T cv_tm from tm` (translation of
   the *term*, using stored `[cv_rep]` patterns; `cv_repLib.sml:133-261`).
2. `cv_eqs_for cv_tm` — transitively collect the code equations of every
   `cv_*` constant reachable from the term, via DefnBase userdef lookup
   (`cv_transLib.sml:909-962`).
3. `cv_computeLib.cv_compute cv_eqs` — the evaluator.
4. Recombine with `cv_rep_eval` + `from_to` to get `tm = to (...)`, then
   (cv_eval only) EVAL the decoder application.

The evaluator is a **kernel primitive**, not computeLib:
- `cv_computeLib.cv_compute : thm list -> term -> thm`
  (`cv_computeLib.sig:4`) instantiates `Thm.compute` once (cached,
  `cv_computeLib.sml:126-138`) with ~30 checked constants and ~55
  characteristic equations (`cv_computeLib.sml:21-124`).
- `Thm.compute` (`src/thm/Thm.sml:1479-1529`) wraps
  `Compute.term_compute` (`src/thm/Compute.sig`, `Compute.sml:584-641`): a
  **native SML interpreter** — code equations are compiled to a first-order
  `cexp` bytecode-ish datatype with de Bruijn variables and function-index
  `App` nodes (`Compute.sml:85-91,270-303`), values are
  `Num of Arbnum.num | Pair of cval * cval` (`Compute.sml:82-83`), and
  arithmetic runs directly on Arbnum (`Compute.sml:128-164`). The resulting
  theorem is minted by the kernel (`make_thm Count.Compute`,
  `Thm.sml:1520-1526`) after the characteristic equations were checked
  against fixed shapes (`check_thms`, `Compute.sml:555-575`); design is the
  verified Candle compute primitive (Manual cites \cite{ITP23},
  `libraries.smd:2078-2084`, `Compute.sml:1-8` authors
  Abrahamsson/Myreen).

Performance:
- Manual: "will often execute several orders of magnitude faster than
  computeLib" (`libraries.smd:2073-2076`); `fact 1234` "in less than two
  tenths of a second" (`libraries.smd:2237-2242`).
- In-tree comparison test: `theory_tests/someplaceguyScript.sml:12-18` times
  `cv_eval` vs `EVAL` on the same term.
- Per-call overheads relevant to a testing loop: steps 1-2 and the cexp
  compilation in step 3 are proportional to the term and the *number of
  reachable code equations*, re-done on every `cv_eval` call. But
  `cv_compute eqs` is curried (`Compute.sml:624-640`,
  `cv_computeLib.sml:138`): **partially applying it to a fixed equation set
  yields a reusable `term -> thm` evaluator** that skips recompilation. A
  substrate doing one call per schedule chunk should build
  `val eval = cv_computeLib.cv_compute (cv_eqs_for loop_cv_tm)` once and
  reuse it, rather than calling `cv_eval_raw` each time (or accept the
  modest per-chunk setup cost — fine if chunks are thousands of tests).
- Result decoding: use `cv_eval_raw`/`cvRaw` and destruct the small cv
  literal; avoid `cv_eval`'s EVAL pass over big values
  (`cv_transLib.sml:996-1002`) and `cvName`'s definition-making
  (`:1011-1027`).

---

## 5. Randomness in HOL

No executable PRNG exists in-tree at the HOL-definition level: searches for
LCG / "linear congruential" / xorshift / PRNG over `src` and `examples`
theories only hit unrelated "congruential rewriting" (arithmeticScript,
CooperShell) and the probability formalizations (`examples/miller/prob/*` —
Bernoulli sequences as measure theory, not evaluable generators). SML-side
`Random` exists in the tooling but is useless for an in-logic loop.

So M2 must define one in refuteTheory. Feasibility under cv: an LCG
`next s = (a * s + c) MOD m` is non-recursive over `:num` — `*`, `+`, `MOD`,
`DIV`, `<` all have primitive cv_reps (`cv_primScript.sml:60-131`) and
execute natively on Arbnum (`Compute.sml:138-147`); `EXP` is also covered
(`cv_rep_exp`, `cv_primScript.sml:102-105`, backed by `cv_exp` special-cased
in `cv_eqs_for`, `cv_transLib.sml:905-911`). A word-sized LCG could also use
the word encodings (`from_word = Num ∘ w2n`, `cv_typeScript.sml:110-121`)
but plain `:num` with an explicit MOD is simpler and avoids fcp side
conditions. `cv_trans next_def` will take the `new_definition` path (§1.1) —
no termination or precondition obligations.

---

## 6. Interrupt/timeout behavior

- `Thm.compute` has **no fuel or step limit**; `Compute.exec`
  (`Compute.sml:110-126`) is a plain SML recursion with no exception
  handlers and no interrupt masking — a nonterminating cv program loops
  forever inside the kernel call.
- HOL's `Timeout.apply` (`src/portableML/poly/concurrent/Timeout.sml:12-31`,
  Isabelle-derived) arranges an `Event_Timer` that calls
  `Standard_Thread.interrupt_unsynchronized self`; the wrapped computation
  runs with the caller's (interruptible) thread attributes
  (`Thread_Attributes.sml:74-77`: normal execution uses
  `InterruptAsynchOnce`-style attributes). Poly/ML delivers such
  asynchronous interrupts at safe points (allocations), and `exec` allocates
  on essentially every step (`Num`/`Pair`/env conses), so a
  `Timeout.apply`-wrapped `cv_eval` is interruptible in practice; the
  `Interrupt` propagates out of `exec` uncaught. Caveat: this is reasoned
  from the sources, not demonstrated by an in-tree test — no in-tree caller
  wraps `cv_eval` in `Timeout.apply` (grep found none), so M2 should include
  a smoke test (spin `cv_eval` on an unbounded loop under
  `Timeout.apply 1s`, assert `TIMEOUT`).
- Belt-and-braces for the substrate: make the HOL loop fuel-bounded (it is,
  by design — size/count loop), so the deadline only has to cover a bounded
  chunk, and treat `Timeout.TIMEOUT` as "chunk abandoned".

---

## 7. Precedents and sharp edges

Maturity evidence (largest in-tree users):
- **examples/Crypto/Keccak** (`keccakScript.sml`, ~4000 lines): full SHA-3
  with `cv_auto_trans`, many `cv_auto_trans_pre` with word preconditions,
  `cv_trans_deep_embedding` for constant tables, `CONV_TAC cv_eval` proving
  concrete hash equations (`keccakScript.sml:3691-3928`). SHA-2, RIPEMD, MD
  padding similarly (`examples/Crypto/*`).
- **examples/bootstrap**: an in-logic compiler translated with
  `cv_auto_trans*` (`compiler_funs_cvScript.sml`, 311 lines of translation
  calls incl. mutual recursion with custom termination tactics) and then
  **bootstrapped by evaluation**: `Theorem compiler_asm = time cv_eval
  “compiler_asm”` (`compiler_evalScript.sml:22-30`).
- **examples/cv_compute**: `cv_eval_exampleScript.sml` (cv_eval_pat
  patterns), `cv_golScript.sml` (symbolic game-of-life over a user
  datatype), `finite_fun_exampleScript.sml` (function-as-data workaround).
- **cv_stdTheory / cv_string_fmapTheory** translate a large slice of
  list/rich_list/sptree/string/word/byte stdlib
  (`cv_stdScript.sml:60-783`), so most goal vocabulary M2 cares about is
  already covered in ancestry.
- Regression: `automation/selftest.sml` (365 lines: records, mutual
  recursion, HO specialization, failure cases),
  `automation/theory_tests/*` (word bytes at multiple widths via
  `CONV_TAC cv_eval`; EVAL-vs-cv_eval agreement).

Sharp edges observed in sources/comments:
- Error UX is print-then-fail (`cv_print Silent` + `failwith`); a library
  should set `cv_memLib.verbosity_level := Silent` — even the Manual's
  build does this because status lines go straight to stdout
  (`libraries.smd:2364-2369` comment) — and catch `HOL_ERR`s to classify
  "inapplicable".
- `cv_auto` can enter worklist loops (guarded with an explicit failure,
  `cv_transLib.sml:790-811`) and its HO specialization is heuristic
  (`inst_ho_args` silently falls back to the unspecialized def,
  `cv_transLib.sml:787-788`).
- `use_long_names : bool ref` and verbosity are global mutable state
  (`cv_memLib.sig:7-8`).
- Rebinding: repeated translation of the same function in one script fails
  outside interactive mode (§1); cv_typeLib wraps its own defs in
  `Theory.allow_rebinds` but cv_transLib does not.
- Words with symbolic/exotic index types bring fcp side conditions
  (finiteness rewrites baked into pre-simplification,
  `cv_repLib.sml:217-219`).
- `selftest.sml:307-326` shows a mutually recursive datatype size function
  needing `cheat` for cv termination — auto termination is good but not
  complete; `_rec` variants are the escape hatch.

## Pointers for the M2 design doc

- Substrate applicability check = "does `cv_trans` succeed on a freshly
  defined `prop` constant" (catch `HOL_ERR`/`NeedsTranslation` path);
  inapplicable on: function-typed generator targets, `real`, unproved
  preconditions, cv termination failure.
- Use `cv_eval_raw` (never `cv_eval`/`cvName`) and decode the option-of-
  bindings cv literal directly.
- Keep loop+PRNG+plan-interpreter in refuteTheory (translated at build
  time); per-goal runtime footprint = one `prop` constant + its cv twin,
  wrapped in a snapshot/revert modeled on `Theory.try_theory_extension`
  (`Theory.sml:1192-1207`).
- Verify-by-test: theory export cleanliness after a refute call, and
  `Timeout.apply` interruption of a spinning `cv_eval`.
