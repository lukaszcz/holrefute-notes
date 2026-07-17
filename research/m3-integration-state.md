# M2 implementation state — ground truth for M3 (Kodkod core) planning

Date: 2026-07-16.

**Method.** Full reads of every file in `src/HolRefute/` at the current
working tree — i.e. commit `d5c091374` ("HolRefute: select and report
execution substrates") **plus the three uncommitted modifications**
(`Refute_EvalCv.sml`, `Refute_EvalSML.sml`, `selftest.sml`; described in
§9 and marked "uncommitted" wherever cited).  Also read:
`src/HolRefute/Holmakefile`, `theory_tests/*`, `refuteScript.sml`,
`refute_cvScript.sml`, `src/HolSmt/selftest.sml` (gating precedent),
`src/HolSmt/{Z3,SolverSpec}.sml`, `tools/Holmake/Systeml.sig`,
`src/portableML/poly/concurrent/*`, `src/parallel_builds/core/Holmakefile`,
`src/1/ThmSetData.sml`, `.agent-files/PLAN.md` §3, `PLAN_M2.md` outline,
and the previous baseline `research/m2-m1-implementation-state.md` (at
the M1 tip; this report supersedes it for M3 purposes).  All line
numbers were read directly from the working tree.  Anything not
verified is explicitly marked *unverified*.

All paths are relative to the repo root
`/home/lukasz/dev/HOL/worktrees/nitpick/`.

---

## Contents

1. [Backend registry and orchestration](#1-backend-registry-and-orchestration)
2. [Config record](#2-config-record)
3. [Problem type, preprocessing, monomorphization, outcome types](#3-problem-type-preprocessing-monomorphization-outcome-types)
4. [Certification (Refute_Cert)](#4-certification-refute_cert)
5. [refuteScript.sml — what exists, what §3.4 MF scaffolding does not](#5-refutescriptsml)
6. [Selftest structure and theory_tests; Kodkodi gating precedent](#6-selftest-structure-and-theory_tests)
7. [Holmakefile / build wiring](#7-holmakefile--build-wiring)
8. [External-process and timing infrastructure available](#8-external-process-and-timing-infrastructure)
9. [Uncommitted working-tree changes](#9-uncommitted-working-tree-changes)
10. [Gaps between PLAN §3 and current code — M3 must resolve](#10-gaps-between-plan-3-and-current-code)

Appendix A: file inventory.  Appendix B: substrate seam (context only).

---

## 1. Backend registry and orchestration

### 1.1 The backend record — as implemented

`Refute_Core.sml:82-86`:

```sml
type backend =
  { name : string,
    weight : int,
    configured : unit -> bool,
    run : config -> instance list -> outcome }
```

**This differs from PLAN §3.1**, which specifies
`run : config -> problem -> outcome` (PLAN.md:368-372).  The
implemented `run` receives a list of *preprocessed instances*
(`Refute_Core.sml:75-80`):

```sml
type instance =
  { goal : term,          (* normalized, quantifier-expanded, monomorphic *)
    original : term,      (* assumptions ==> goal, monomorphic, pre-normalization *)
    evals : term list,
    card : int,           (* 1-based index of the rf-type instantiation *)
    size_matters : bool } (* any free var of non-enumerable type *)
```

The raw `problem` (`{goal, assumptions, evals}`, Refute_Core.sml:35-38)
is consumed by `preprocess` before any backend runs and never reaches a
backend (see §1.4 and §3).

### 1.2 Registration

- Registry: `val backend_registry : (string * backend) list ref = ref []`
  (Refute_Core.sml:672), kept sorted ascending by `weight`, ties by
  name (`backend_before`, :674-676; `insert_backend`, :678-681).
- `register_backend` (Refute_Core.sml:683-690) removes any existing
  entry with the same name and inserts — re-registration replaces.
- `registered_backends ()` (:692), `lookup_backend` (:694-696),
  `selected_backends names` (:698-708): filters by requested-name list
  (`NONE` = all) **and** by `(#configured backend) ()` — an
  unconfigured backend is silently dropped.  If nothing survives,
  `refute_problem` returns `Unknown ["no configured backend"]`
  (:856).
- Existing backends and weights: `exhaustive` weight 20, `random`
  weight 30, both `configured = fn () => true`
  (Refute_QC.sml:476-487).  Isabelle's `try` weights are
  quickcheck 20 / nitpick 50 (PLAN.md:246-248), so **a "kodkod"
  backend registers with `Refute_Core.register_backend
  {name = "kodkod", weight = 50, configured = <HOL4_KODKODI probe>,
  run = ...}`** and sorts after the QC backends.
- Load-time forcing: registration is a load-time side effect of
  `Refute_QC` (`register_backends`, Refute_QC.sml:489-496, called at
  :496), *and* the public facade calls it again explicitly so that
  merely loading `Refute` pulls the QC module in
  (Refute.sml:19-23).  An MF module will need the same treatment: a
  `Refute_ModelFinder.register_backends ()` (or equivalent value reference) in
  `Refute.sml`, otherwise the module is never loaded and never
  registered.  `Refute.register_backend` is re-exported publicly
  (Refute.sig:38, Refute.sml:47).

### 1.3 Orchestration: threads, racing, Timeout

`Refute_Core.refute_problem` (Refute_Core.sml:847-891):

1. `selected_backends (#backends cfg)` (:849).
2. `preprocess cfg problem` (:853) — if `NotExecutable reasons`, return
   `Unknown reasons` **without running any backend** (:854).
3. Build per-backend jobs `(backend, ref NONE : outcome option ref)`
   (:859-860).
4. Race: `#sequential cfg` chooses
   `ParList.get_first (run_backend cfg instances) jobs` else
   `ParList.get_some ...` (:862-867).  `ParList` is the M1-added
   Isabelle-`Par_List` port in
   `src/portableML/poly/concurrent/ParList.sig` (`get_some`,
   `get_first`).
5. `run_backend` (Refute_Core.sml:801-818): wraps each backend run in
   `Timeout.apply timeout (#run backend cfg) instances` where
   `timeout = if #timeout cfg <= 0.0 then Time.fromReal 0.0 else
   Time.fromReal (#timeout cfg)` (:804-806).  Catches
   `Timeout.TIMEOUT` → `Unknown [name ^ " timed out"]`,
   `Refute_Gen.NoGenerator` → `Unknown [...]`, re-raises `Interrupt`,
   any other exception → `Unknown [name ^ ": " ^ exn_to_string e]`
   (:807-814).  Stores result in the job ref; returns `SOME result`
   only when `decisive` (i.e. `Counterexample _`, :787-788) — this is
   what wins the race and interrupts the other threads (via
   `ParList.get_some` semantics).

### 1.4 Outcome merging

If no backend returned a `Counterexample` (:869-882):

- `has_no_counterexample jobs` (:790-794): **if any job recorded
  `NoCounterexample`, the merged outcome is `NoCounterexample`**
  (:872), regardless of other backends' `Unknown`s.
- Otherwise all `Unknown` reasons are collected, each prefixed
  `"<backend name>: "` (`unknown_results`, :820-830; a job whose ref is
  still `NONE` contributes `"<name> was interrupted"`), merged into one
  `Unknown` (:873-881).

Then `finish` (:850-851): `report_outcome` (trace-gated print,
:784-785), `check_expect` (:836-845, raises `HOL_ERR` on `expect`
mismatch — the selftest driver), return.

### 1.5 QC-only assumptions currently hardcoded in the shared path

These are things an MF backend inherits whether it wants them or not
(all verified; expanded in §10):

1. **Executability gate before backend dispatch**: `preprocess`
   rejects goals with un-expandable binders
   (`has_unexpanded_binder`, Refute_Core.sml:449-468 — includes
   `is_select`, i.e. Hilbert choice, and lambdas over non-enumerable
   types) and goals mentioning constants without compset equations
   (`nonexecutable_constants`, :495-519, consulting
   `computeLib.listItems (!computeLib.the_compset)` and
   `TypeBase.is_constructor`).  Result: `Unknown ["not executable: ..."]`
   with **no backend ever invoked** (:597-602, :853-854).  Nitpick's
   whole raison d'être is non-executable goals.
2. **Quantifier expansion**: `expand_quantifiers`
   (Refute_Core.sml:402-447) rewrites ∀/∃ over finitely enumerable
   types into conjunctions/disjunctions *in the shared path*;
   `normalize` (:389-400) applies `NOT_EXISTS/NOT_FORALL/AND_IMP_INTRO/
   FUN_EQ_THM/PULL_EXISTS/PULL_FORALL` first.  MF wants the original
   quantifier structure.
3. **`instance list` interface**: `card` is the QC schedule key
   (`Refute_QC.schedule`, Refute_QC.sml:185-200 orders `(card, size)`
   entries by `card + size`), `size_matters` is a QC scheduling flag
   (Refute_Core.sml:550-553).
4. **eval-term augmentation**: `add_equation_eval_terms`
   (Refute_Core.sml:539-548) appends both sides of an equational
   conclusion to `evals` — a QC-report convenience baked into
   `preprocess` (:574).
5. **`Refute_Gen.NoGenerator` handled in core** (:811-812, :885-886) —
   a QC-generator exception caught in shared orchestration (harmless
   for MF).
6. **No certification in orchestration**: PLAN §3.1 step 4
   ("Certify (§3.2)") is *not* in `refute_problem`; certification is
   inside the QC driver (`Refute_QC.record_candidate`, see §4.3).
7. `Refute.quickcheck` presets `backends := SOME ["exhaustive",
   "random"]` (Refute.sml:35-37); there is **no `Refute.nitpick`**
   preset (PLAN.md:415-416 promises one).  Plain `Refute.refute` runs
   all configured backends, so a registered+configured kodkod backend
   would participate by default.

---

## 2. Config record

### 2.1 Fields as implemented

`Refute_Core.sml:48-73`:

```sml
type qc_config =
  { size : int, iterations : int, depth : int,
    finite_types : bool, finite_type_size : int,
    default_type : hol_type list,
    substrate : substrate_choice,          (* Auto|Compute|Cv|NativeSML, :46 *)
    allow_function_inversion : bool, use_subtype : bool,
    seed : int option,
    smart_quantifier : bool, optimise_equality : bool }

type config =
  { timeout : real, backends : string list option, sequential : bool,
    genuine_only : bool, abort_potential : bool, no_assms : bool,
    evals : term list, expect : expectation,
    max_counterexamples : int, tag : string,
    qc : qc_config }
```

Defaults (`default_qc_config` :88-100, `default_config` :102-113):
timeout 30.0, backends NONE, sequential false, genuine_only false,
abort_potential false, no_assms false, evals [], expect NoExpectation,
max_counterexamples 1, tag ""; qc: size 10, iterations 100, depth 10,
finite_types true, finite_type_size 3, default_type `[:num]`,
substrate Auto, allow_function_inversion false, use_subtype false,
seed NONE, smart_quantifier true, optimise_equality true.  Global
mutable default: `the_config = ref default_config` (:115).

**PLAN §3.1 coverage check** (PLAN.md:378-395):
- Common fields present: timeout, backends, genuine_only,
  abort_potential, evals, expect, max_counterexamples — all there.
  Additional implemented fields not named in PLAN §3.1's common list:
  `sequential` (the determinism knob PLAN.md:409-410 mentions),
  `no_assms`, `tag`, `qc.seed`, `qc.smart_quantifier`,
  `qc.optimise_equality`, `qc.default_type`.  `depth` sits in the QC
  sub-record.  There is no `verbose` field — verbosity is the trace
  (see §2.3), matching PLAN's "`verbose` (via
  `Feedback.register_trace "Refute"`)".
- QC sub-record fields: all of PLAN's list present.
- **MF sub-record: entirely absent.**  None of `card`, `iter`, `bits`,
  `bisim_depth`, `box`/`finitize`/`mono`/`wf`/`total_consts`,
  `sat_solver`, `batch_size`, `user_axioms`, `specialize`,
  `destroy_constrs`, `star_linear_preds`, `binary_ints`,
  `datatype_sym_break`, `kodkod_sym_break`, `max_potential`,
  `max_genuine`, `atoms`, `whack`, `need`, `format`,
  `show_consts/skolems/types`, `tac_timeout`, `max_threads`, `debug`,
  `overlord` exists anywhere in `src/HolRefute` (grepped; zero hits
  outside PLAN files).

### 2.2 Updater structure (what adding an `mf` sub-record costs)

The record is functional with one hand-written updater per field —
there is no generic record-update mechanism:

- `map_qc f cfg` (Refute_Core.sml:117-133) rebuilds the full top-level
  record, spelling out **all 11 top-level fields**, applying `f` to
  `qc`.
- Top-level updaters `upd_timeout` .. `upd_tag`
  (:135-261) each spell out all 11 fields.
- QC updaters `upd_size` .. `upd_optimise_equality` (:265-379) are all
  `map_qc` wrappers, each spelling out **all 12 qc fields**.
- `upd_qc value = map_qc (fn _ => value)` (:263) — a whole-sub-record
  setter exists as precedent.
- `show_config` (:628-670) prints every field by hand.

Consequence for the M3 plan: adding `mf : mf_config` to `config`
requires editing `map_qc` (or adding a sibling `map_mf`), **all 11
existing top-level updaters** (each names every field), the two default
records, `show_config`, and mirroring new `upd_*` functions in
`Refute.sig`/`Refute.sml` (`Refute.sig:47-73` lists each updater
individually; `Refute.sml:56-83` re-exports them one by one).  The
selftest pins updater locality (`size_update_is_local`,
selftest.sml:205-239, checks every field of both records), so any new
field also extends that test.  A whole-sub-record setter
(`upd_mf : mf_config -> config -> config`, analog of `upd_qc`) plus
per-field MF updaters is the established shape.

### 2.3 Trace / verbosity mechanism

`Refute_Core.Private` (Refute_Core.sml:605-626):

```sml
val trace = ref 1
val _ = Feedback.register_trace ("Refute", trace, 4)
fun enabled level = !trace >= level
fun say level message = if enabled level then Feedback.HOL_MESG message else ()
```

Observed level conventions:
- level 1 — outcome reports (`report_outcome`, :784-785; `show_config`
  prints via `say 1`, :634).
- level 2 — substrate selection decisions (Refute_QC.sml:285-299,
  316-326), per-schedule-entry timing (Refute_QC.sml:443-447), native
  compile-failure reasons (Refute_EvalSML.sml:367, 418).
- level 3 — pretty-printed plans (Refute_QC.sml:356-361), generated
  SML source (Refute_EvalSML.sml:352-355), synthesized cv HOL loops
  (Refute_EvalCv.sml:1328-1333, 1421-1426).
- level 4 — per-candidate compute traces
  (Refute_EvalCompute.sml:125-137).

Selftests silence it via `Feedback.set_trace "Refute" 0`
(selftest.sml:283-285) or `Feedback.with_traces [("Refute", 0)]`
(uncommitted selftest diff, `quiet_refute`).  An MF backend should
reuse `Refute_Core.Private.say` with the same level conventions
(level 3 is the natural home for emitted `.kki` text, mirroring the
generated-SML precedent).

---

## 3. Problem type, preprocessing, monomorphization, outcome types

### 3.1 Entry points

- `Refute.refute cfg tm` = `Refute_Core.refute cfg tm` =
  `refute_problem cfg {goal = tm, assumptions = [], evals = []}`
  (Refute.sml:25, Refute_Core.sml:893-894).
- `Refute.refute_goal cfg (asms, g)` packs assumptions into the
  problem (Refute.sml:28-30); `refute_top` pulls
  `proofManagerLib.top_goal ()` (:32-33); `REFUTE_TAC` raises with the
  formatted report on `Counterexample`, else `ALL_TAC` (:39-45).

### 3.2 `preprocess` — exact current behavior

`Refute_Core.preprocess` (Refute_Core.sml:555-603), in order:

1. Drop assumptions if `no_assms` (:557-558); build
   `original_goal = list_mk_imp (assumptions, goal)` (:559).
2. **Strip outer universal quantifiers** (`strip_outer_forall_body`,
   :560-561) — universal closure is implicit: the goal's outer ∀s are
   removed and their variables become free (test) variables.  (There
   is no explicit `list_mk_forall` closure step here; closure happens
   only at certification time, §4.)
3. `normalize` (:397-400): one `Ho_Rewrite.REWRITE_CONV` pass with
   `NOT_EXISTS_THM, NOT_FORALL_THM, AND_IMP_INTRO, FUN_EQ_THM,
   PULL_EXISTS, PULL_FORALL` (:389-395), then strip outer ∀ again.
4. `expand_quantifiers` (:402-447): every remaining ∀/∃ whose bound
   variable's type is finitely enumerable
   (`Refute_Gen.enumerate ty = SOME values`; enumeration cap
   `enum_cap = 256`, Refute_Gen.sml:5) becomes a finite
   conjunction/disjunction; others are left in place.
5. **Monomorphization** (:563-589): collect the type variables of the
   expanded goal + eval terms.  If none: a single instance with
   `card = 1` (the `Type.bool` "replacement" is applied to an empty
   tyvar list, i.e. a no-op, :583-584).  If some:
   `monomorphic_types (#qc cfg)` (:532-537) yields
   `[rf1, ..., rfN]` with `N = clamp 1..6 finite_type_size` when
   `finite_types` (rf types from the `refute` theory, :527-528), else
   `#default_type` — and **one instance per replacement type, with
   every tyvar mapped to that same type** (`theta` maps each tyvar to
   the single `replacement`, :569-570); `card` = 1-based index in the
   list.  No cross-product over tyvars.  Both `goal` (expanded) and
   `original` (pre-normalization) are instantiated with the same theta
   (:571-572), so **every instance a backend receives is monomorphic —
   PLAN §3.1's "the MF backend receives only monomorphic problems"
   promise holds** at the type level, *conditioned on the goal
   surviving the executability gate* (next item).
6. **Executability gate** (:590-602): if the expanded goal still
   contains a binder (∀/∃/@ or a λ over a non-enumerable type) →
   `NotExecutable ["not executable: unexpanded binder"]`; else if any
   mentioned constant lacks compset equations and is not a TypeBase
   constructor → `NotExecutable ["not executable: <constants>"]`
   (literals are exempted via `Literal.is_literal`,
   :470-493).  `NotExecutable` short-circuits to `Unknown` before any
   backend runs (:853-854).

### 3.3 Outcome / certainty types — implemented vs PLAN §3.1

Implemented (Refute_Core.sml:15-33):

```sml
datatype certainty = Genuine | QuasiGenuine of string list
                   | Potential of string list

type counterexample =
  { backend : string,
    substrate : string,       (* NOT in PLAN §3.1 — added by M2 *)
    certainty : certainty,
    bindings : (term * term) list,
    evals : (term * term) list,
    cert : thm option,
    scope : (hol_type * int) list option,   (* reserved for MF; always NONE today *)
    stats : (string * int) list }

datatype outcome = Counterexample of counterexample list
                 | NoCounterexample | Unknown of string list
```

Deltas vs PLAN.md:347-372: `certainty`/`outcome` match exactly; the
`counterexample` record gains a mandatory `substrate : string` field
(the M2 substrate report; QC fills `"compute"|"cv"|"native"`).  An MF
counterexample must supply *some* substrate string (no `option`); the
formatter prints it unconditionally
(`format_counterexample`, :744-767: header
`"Refute found a counterexample (backend: X, substrate: Y, size .., ..s):"`).
`scope` exists exactly as planned and is `NONE` everywhere today
(grep: set only in `Refute_QC.record_candidate` as `NONE`,
Refute_QC.sml:228, and the selftest's synthetic record).
**`QuasiGenuine` is never produced anywhere** — it exists only in the
datatype (:17) and the formatter (:761); the MF verdict formula is its
intended first producer.

`format_stats` (:713-727) understands `"size"` and `"msec"` keys;
`stats` is otherwise free-form (`"card"`, `"tests"`,
`"match_failures"`, `"discarded"` used by QC).
`format_outcome`/`report_outcome` (:769-785) and `check_expect`
(:836-845) are backend-agnostic.
`NoCounterexample` prints as "Refute: goal holds for all tested finite
instantiations" (:775-776) — wording written for QC exhaustion; see
§10 item 8.

---

## 4. Certification (Refute_Cert)

### 4.1 Entry point and contract

`Refute_Cert.sml` is a small unascribed structure.  The single entry
point (Refute_Cert.sml:61-95):

```sml
datatype result = Certified of counterexample | Potential of counterexample
                | Discarded                                      (* :4-7 *)

fun certify {original : term,           (* the instance's #original *)
             evals : term list,
             env : (term * term) list,  (* variable |-> witness value *)
             cex : Refute_Core.counterexample}
```

Steps:
1. `closure_of original` (:41-49): strips outer ∀, appends the body's
   remaining free variables, rebuilds `closure = ∀vars. body`.  So the
   universal closure is (re)computed *here*, from the *original*
   (pre-normalization, monomorphic, assumptions-as-implication) term.
2. Instantiate the body with `env` (`Term.subst`, :9-11) and evaluate
   with `computeLib.CBV_CONV (!computeLib.the_compset)` (:15, :66) —
   plain EVAL against the global compset; **no cv fallback is
   implemented** (PLAN §3.2's "fallback `cv_eval` when translatable"
   does not exist; cv participates only as a *test-running* substrate).
3. If evaluation raises or the RHS is neither `T` nor `F` →
   `Potential` with reason `"evaluation stuck on: <head constant>"`
   (:66-79, head extraction :17-34).  If `T` → `Discarded` (a false
   alarm; the caller must retry, :75).
4. If `F`: forward proof (:81-94):
   `EQF_ELIM` the evaluation theorem, `ASSUME closure`,
   `SPECL witnesses`, `MP`, `DISCH`+`NOT_INTRO` ⇒
   `⊢ ¬(∀vars. body)` — attached as `cert`, certainty set to
   `Genuine`, and each requested `eval` term instantiated+EVALed into
   the `evals` field (`eval_term` returns a `?` variable on failure,
   :36-39).

`replace` (:51-59) rewrites certainty/evals/cert on the caller's
counterexample record, preserving backend/substrate/bindings/scope/
stats.

### 4.2 What an MF backend must produce for certification to run

- A witness environment `env : (term * term) list` binding **every
  free variable of the original monomorphic goal** to a closed HOL
  term that the global compset can evaluate (constructor terms,
  numerals, `combin$UPDATE` chains for functions — the shapes QC
  produces).  Variables missing from `env` survive as ∀-bound in the
  closure and simply remain quantified in the cert — but then
  `eval instance` will be stuck on the unbound variable, giving
  `Potential`, so in practice the env must be total.
- The instance's `original` term (assumption-implication form) — for
  MF this is whatever the backend negated, in the same variable
  namespace as `env`'s redexes.
- A pre-built `counterexample` record (backend/substrate/bindings/
  stats filled in) for `replace` to decorate.

If the goal is not executable, `certify` cannot succeed and the MF
verdict formula must decide `Genuine`/`QuasiGenuine`/`Potential`
directly with `cert = NONE` (PLAN §3.2, PLAN.md:429-431) — note the
current shared preprocessing would have rejected such goals before MF
ever ran (§10 item 2).

### 4.3 Where certification is called from (important)

**Not from `Refute_Core`.**  The only production caller is the QC
driver: `Refute_QC.record_candidate` (Refute_QC.sml:206-247) calls
`Refute_Cert.certify` on each raw hit and implements the
Isabelle-parity retry protocol: `Certified` → record; `Discarded` →
increment `discarded`, retry with the candidate added to the `ignored`
list; `Potential` → if `abort_potential` record it, else print it
(`report_outcome`) and retry genuine-only (:236-247).  The
genuine/potential loop, `max_counterexamples` cutoff, and stats
assembly all live in `Refute_Eval.strategy_run`
(Refute_QC/Refute_Eval boundary; Refute_Eval is the substrate
registry, the *driver* `strategy_run` lives in Refute_QC.sml:350-474).
An MF backend therefore **calls `Refute_Cert.certify` itself** inside
its `run` and assembles its own `counterexample list` /
`NoCounterexample` / `Unknown` — the core gives it nothing beyond
timeout wrapping and reason merging.  The invariant enforced by
convention (and by the selftest's `cex_is_genuine_certified`,
selftest.sml:2433-2436): **`Genuine` is only ever attached together
with `cert = SOME _`** (today `Genuine` is produced in exactly one
place: Refute_Cert.sml:92).

---

## 5. refuteScript.sml

Current contents (refuteScript.sml:1-41), a 40-line theory named
`refute` with `Ancestors real sorting words` and `Libs EnumType`:

1. **rf enum types**: `rf1`..`rf6` with constructors `rfN_1..rfN_N`
   via `EnumType.enum_type_to_tyinfo` + `TypeBase.export`
   (:7-17).
2. **ThmSetData registries — these DO exist**:
   `ThmSetData.export_list {settype = "refute_simp", initial = []}`
   and likewise `refute_psimp`, `refute_unfold` (:19-21).
   They are *also* exported at library-load time in
   `Refute_Core.sml:6-13` (the returned `{export, ...}` records back
   `Refute.export_refute_simp/psimp/unfold`, Refute.sml:52-54,
   Refute.sig:43-45).  `ThmSetData` registration is a
   `Symtab.update` (src/1/ThmSetData.sml:227, 293), so the double
   registration replaces rather than raises; the selftest asserts all
   three sets are empty initially (selftest.sml:45-52).  **No code
   consumes these sets yet** (grep: only export sites) — they await the
   MF definitional-table builder.
3. **The unified PRNG** (M2-D4): `rand_next` (64-bit LCG, MMIX
   constants), `rand_out`, `rand_below` (:23-41) — the normative
   random stream, mirrored in SML (Refute_Eval.sml:47-63) and
   cv-translated in refute_cvScript.sml:11-13.

### 5.1 §3.4 MF scaffolding — none of it exists

Verified absent from `refuteScript.sml` (and from the whole directory,
by grep): `FunBox`/`PairBox` (funbox/pairbox datatypes), the `word`
datatype over `unsigned_bit`/`signed_bit` typedecls (binary ints),
`bisim_iterator`, `refute_bisim`/`refute_bisim_max`, `Quot`,
`safe_The`, `unknown`, ersatz definitions `wf'`, `card'`, `sum'`,
`fold_graph'`, `wfrec'`, and any `Frac`-style rat/real representation
machinery.  Also absent: codatatype registrations, frac-type
registrations, term postprocessors (PLAN.md:529-532).  M3 adds all of
these (or the M3 subset) to `refuteScript.sml`, under the constraint
that `refuteTheory`'s ancestry stays cv-free (§7.2) — its parents are
pinned by a selftest (`cv_ancestry_is_separate`, selftest.sml:58-68:
parents of `refute` must be exactly `real, sorting, words`; extend
that test if ancestors change).

The second theory `refute_cv` (refute_cvScript.sml, 413 lines,
ancestors `refute cv_std`) contains only cv translations of the PRNG
and the build-time cv generator table (num/int/char/bool/rf1-6/
word8-64/num list/num#num/num option/string) — nothing MF-relevant,
but it is the template for "second theory in the same directory"
build mechanics.

---

## 6. Selftest structure and theory_tests

### 6.1 Layout of selftest.sml (3145 lines, working tree)

One flat file, driven by `testutils`: `tprint` + `require_msg
(check_result ...)`, with `diemode := Remember erc` and final
`exit_count0 erc` (selftest.sml:21-22, 3145) so failures accumulate
rather than abort.  Section order (by `tprint` banner, line refs):

- :24-68 skeleton/support-theory checks (rf types, empty ThmSetData
  sets, cv-free ancestry).
- :70-129 unified PRNG pin (SML vs EVAL vs cv_eval against a pinned
  stream).
- :131-203 build-time cv generators vs compute substrate.
- :205-302 core config locality, backend-registry order/replacement
  (dummy backends with negative weights, :243-266), report formatting.
- :304-877 generator derivation; extraction golden tests (compile
  extracted source with `PolyML.compiler` directly, :392-438);
  extraction generators/plans (:802).
- :878-1230 enumeration/registries; preprocessing/executability;
  QC plan compiler.
- :1232-1690 QC exhaustive and random backend tests.
- :1693-1699 `selftest_level` from `OS.Process.getEnv
  "HOLSELFTESTLEVEL"` (default 1).
- :1701-1770 cv clean-theory bracket (snapshot equality on success/
  exception/interrupt paths).
- :1887-2422 level-2-gated cv per-goal synthesis, cv/native substrate
  smoke, native timeout+benchmark, cv conformance slice, cv
  hygiene-under-failure/timeout/racing tests.
- :2424-2960 the `expect` corpus: `corpus_config` (timeout 5, seed 1,
  sequential, exhaustive-only, :2424-2428); driver `tc {name, cfg, tm,
  expect}` which sets `upd_expect` and additionally demands a
  *certified* cex for `ExpectCex` (:2443-2457); corpus families
  (`corpus_smoke/classics/smart_quantifiers/default_quickcheck/
  polymorphism/functions/quantifiers/hol4_specific/literals/soundness/
  registries/parlist`) — smoke always, the rest at
  `selftest_level >= 2` (:2962-2977).
- :2738-2959 (uncommitted) the M2 substrate-conformance matrix and
  candidate-stream conformance (§9).
- :2979-3143 certification/potential-retry tests, public facade tests,
  level-2 `corpus_potential`.

**Expect driver**: the `expect` field of the config is the test
oracle — `Refute_Core.check_expect` raises on mismatch, and `tc`
converts that into `die`.  This is the pattern an M3 corpus reuses
(PLAN §5: "configuration-gated for Kodkodi (skip + note when absent,
HolSmt pattern)").

### 6.2 The HolSmt gating precedent (verified)

`src/HolSmt/selftest.sml`:
- :28-35 — at load, print `"(Z3 not configured, some tests will be
  skipped.)"` etc. when `Z3.is_configured ()` is false.
- :103-107 — `fun mk_test_fun is_configured expect_fun name smt_tac =
  if is_configured then (fn g => (expect_fun name smt_tac g; print
  ".")) else Lib.K ()` — unconfigured ⇒ each test becomes a no-op.
- `Z3.is_configured` (src/HolSmt/Z3.sml:23-26):
  `OS.Process.getEnv "HOL4_Z3_EXECUTABLE"` is `SOME` and non-empty.

**How a Kodkodi-gated section slots into HolRefute's selftest**: a
`Refute_Forl.is_configured ()` probing `HOL4_KODKODI`
(PLAN.md:542-547); at the top of the MF section, print a skip notice
when unconfigured; wrap each `tc` call in the `mk_test_fun`-style
conditional (or one `if is_configured () then mf_corpus () else
print "(Kodkodi not configured, MF tests skipped.)\n"`).  Combine with
the existing `selftest_level >= 2` gate for the expensive corpus, as
the cv/native sections already do (selftest.sml:2401-2422).  Parser/
serializer unit tests on checked-in transcripts (PLAN.md:679-681) need
no gating and belong with the always-run sections.

### 6.3 theory_tests/

`theory_tests/Holmakefile` (3 lines): `CLINE_OPTIONS = --no_prereqs`,
`INCLUDES = ..`, `HOLHEAP = ../refuteheap`.  Two script files:
- `refuteCvCleanScript.sml` — builds a theory that *uses* the cv
  substrate mid-script (asserts a certified cv counterexample,
  :19-26).
- `refuteCvCleanCheckScript.sml` — a child theory asserting no
  `refute_cv_*`/`from_*`/`to_*` constant or binding leaked into the
  parent's export (:5-26).

Driven from the parent Holmakefile only when `POLY` and
`HOLSELFTESTLEVEL` ∉ {0,1} (Holmakefile:26-37, target `theory-tests`
runs `Holmake -C theory_tests --no_prereqs`).  This is the mold for
any M3 theory-level regression (e.g. an MF run inside a script must
leave no residue), though MF creates no theory content unless it
chooses to.

---

## 7. Holmakefile / build wiring

`src/HolRefute/Holmakefile` (66 lines):

- **INCLUDES** (:1-3): `src/portableML/poly/concurrent`, `../n-bit`,
  `../sort`, `../real`, `cv_compute`, `cv_compute/automation`.
- **Module discovery**: there is no explicit module list — Holmake
  compiles every `.sml`/`.sig`/`*Script.sml` in the directory.  Adding
  `Refute_Forl.sml` etc. requires **no Holmakefile change** unless new
  INCLUDES are needed.
- **Poly-gating**: the directory is only entered under `ifdef POLY`
  from `src/parallel_builds/core/Holmakefile` (`ifdef POLY / INCLUDES
  += ../../HolRefute`, parallel_builds/core/Holmakefile:26-29 — the
  `SRCRELNAMES` list at :4-19 does *not* contain HolRefute; the
  POLY-conditional INCLUDES line is the entry point).  Inside the
  Holmakefile, the mosml branch still defines a `selftest.exe` link
  rule (:15-18) but is effectively dead.
- **Heap**: `HOLHEAP = $(HOLDIR)/bin/hol.state` for compiling the
  library (:51), so `refuteTheory`'s ancestry stays cv-free; a
  dedicated `refuteheap` (:63-65) is built from `bin/hol.state` +
  `bossLib, wordsLib, sortingTheory, realTheory, cv_transLib,
  cv_stdTheory, refuteTheory` (REFUTE_DEPS :54-57) and used by
  `selftest.exe` (a generated shell wrapper running
  `bin/hol --gcthreads=1 run --holstate=refuteheap selftest`, :9-14)
  and by `theory_tests` (its HOLHEAP).  Comment :49-50 states the
  intent: "Keep refuteTheory's ancestry cv-free."
- **Selftest wiring**: under `HOLSELFTESTLEVEL`, `all:
  holrefute-selftest.log` (tee of `./selftest.exe`, :20-24);
  `theory-tests` at level ≥ 2 (:26-37).  `EXTRA_CLEANS = selftest.exe
  holrefute-selftest.log refuteheap` (:39, 52).
- **sigobj**: `link-to-sigobj` under `HOLBUILD` (:41-46).

**Constraints on adding theory content for M3** (refuteScript
additions):
1. New definitions/typedecls in `refuteScript.sml` rebuild
   `refuteTheory` → `refute_cvTheory` → `refuteheap` → selftest;
   no wiring changes.
2. New *ancestors* for `refuteTheory` must extend the Holmakefile
   INCLUDES (if outside the current set), the `Ancestors` header, and
   the ancestry selftest (selftest.sml:58-68).  cv-anything is
   forbidden in `refuteTheory`'s ancestry by design.
3. A new theory (e.g. hypothetical `refute_mfScript.sml`) follows the
   `refute_cv` precedent: `Theory <name> Ancestors refute ...`; the
   selftest wrapper already loads all `*Theory.uo` targets listed in
   the `selftest.exe` rule (:9) — extend that dependency list if the
   selftest must import it.

MF modules planned by PLAN §3 (`Refute_Forl.sml`, `Refute_ForlSat.sml`,
`Refute_ModelFinder_*.sml`, `Refute_ModelFinder.sml`) — none exist yet (directory
listing; only the QC-side files are present, Appendix A).

---

## 8. External-process and timing infrastructure

All verified in this tree:

- **Systeml** (`tools/Holmake/Systeml.sig:4-7`):
  `systeml : string list -> OS.Process.status` (argv-style, no shell),
  `system_ps : string -> OS.Process.status` (shell string — supports
  redirection), `systeml_out : {outfile:string} -> string list ->
  status`, `exec : string * string list -> 'a`.
- **HolSmt SolverSpec pattern** (`src/HolSmt/SolverSpec.sml`):
  `FileSys.tmpName ()` for in/out files (:24-25),
  `Library.write_strings_to_file` (:27), `Systeml.system_ps cmd`
  (:34) where the command string embeds infile/outfile redirection,
  post-run parse, `OS.FileSys.remove` cleanup with `SysErr` swallowed
  (:79).  This is exactly the shape `Refute_Forl`'s Kodkodi invocation
  should copy (`kodkodi -max-msecs T ... < f.kki`, PLAN.md:225-229).
- **Env-var configuration precedent**: `OS.Process.getEnv
  "HOL4_Z3_EXECUTABLE"` in `Z3.is_configured` (Z3.sml:23-26) and at
  each invocation site (:31, :64); same in CVC.sml:22.  →
  `HOL4_KODKODI` per PLAN.md:542-547.
- **JVM**: **no JVM/`java` invocation exists anywhere** in `src/`,
  `tools/`, `tools-poly/`, or `bin/` — the only textual hit is a
  comment in `src/portableML/poly/Counter.sml:6` ("NB: ML ticks
  forwards, JVM ticks backwards.").  PLAN §2.4's "no JVM dependency
  anywhere" claim is verified; Kodkodi will be the first, optional at
  runtime.
- **Isabelle-style concurrency/timing in portableML**
  (`src/portableML/poly/concurrent/`): `Timeout` (`exception TIMEOUT
  of Time.time; val apply : Time.time -> ('a -> 'b) -> 'a -> 'b`),
  `ParList` (`get_some`, `get_first`), `Event_Timer`, `Future`,
  `Parmap`, `Task_Queue`, `Sref`, `ThreadLocal`; plus
  `src/portableML/poly/`: `Multithreading`, `Standard_Thread`,
  `Thread_Attributes`, `Thread_Data`, `Random` (Paulson LCG — no
  longer on the Refute seam after M2-D4).  HolRefute already uses
  `Timeout.apply` (Refute_Core.sml:808, Refute_EvalSML.sml:336),
  `Multithreading.synchronized` + `Mutex` (Refute_EvalCv.sml:60-78),
  `Thread_Attributes.uninterruptible` (Refute_EvalSML.sml:60-73 etc.),
  and `Exn.capture/release` for bracket cleanup
  (Refute_QC.sml:467-473).  SML Basis `Time`/`Timer` are used
  directly for elapsed-time stats (Refute_QC.sml:202-204).
  Timeout-fudge bookkeeping for JVM startup (PLAN.md:231-232) has no
  existing helper; it is arithmetic on `Time.time` at the call site.

---

## 9. Uncommitted working-tree changes

`git status`: modified `Refute_EvalCv.sml`, `Refute_EvalSML.sml`,
`selftest.sml` (+291/−2 lines; various dotfiles and `.idea/.vscode`
are untracked local noise, not project content).  Full diff read;
summary:

1. **Refute_EvalCv.sml** (+26):
   - `validate_supported` now rejects *nested* recursive datatypes
     (recursion through a type outside the mutual family), reason
     `"nested recursive datatype generator"`
     (Refute_EvalCv.sml:216-232 in the working tree).
   - New selftest-only hook `dump_cv_random_candidates`
     (:1647-1693): evaluates the translated random generators directly
     via `cv_transLib.cv_eval` inside the clean-theory bracket, one
     draw per Gen variable; falls back to
     `Refute_EvalCompute.dump_random_candidates` when cv is
     inapplicable (function/nested types).
2. **Refute_EvalSML.sml** (+44): selftest-only stream hook —
   `dump_plan` (replace every `Test`/`Prune` with `Test F` so every
   candidate "hits", :437-450) and `dump_native_random_candidates`
   (:452-477) which compiles the mutated plan through the real native
   pipeline and harvests one environment per draw.
3. **selftest.sml** (+223):
   - New `rg_stream_record` datatype (:355-356).
   - A substrate **conformance harness** (:2741-2860): for each case,
     run compute/cv/native × {exhaustive, random seed 1/2/3} with
     `sequential = true`, compare outcomes against the compute
     baseline (`same_conformance_outcome` compares binding lists for
     cexes), check per-substrate *expected inapplicability* strings
     (e.g. `"cv: :rg_rose - nested recursive datatype generator"`,
     `"cv: precondition for HD"`), and enforce the case's expectation
     (certified cex for `ExpectCex`).
   - `conformance_smoke_cases` (2 boolean cases) always run
     (:2940-2946); `conformance_full_cases` (13 cases: lists,
     arithmetic, enums, chars, MAP/FILTER, higher-order, words,
     records, nested rose, partial HD, custom generators, soundness)
     plus `stream_conformance` (compute vs native vs cv candidate
     streams for 8 types × seeds 1..3, using the three dump hooks) at
     `selftest_level >= 2` (:2948-2960).

**Meaning for M3 planning**: this is the M2 acceptance item
"substrate conformance suite" (PLAN.md:622-624) landing; M3 should
assume it is committed and green.  Two direct reuses: (a) the
conformance driver is the template for the planned QC-vs-MF
differential tests (PLAN §5(b) — both must agree on cex existence at
finite scope); (b) the per-substrate expected-inapplicability strings
show the established pattern for asserting *reasons*, which the MF
"not configured"/"potential-only" behaviors will need.  Note the diff
is selftest/diagnostic machinery plus one cv-applicability tightening —
no interface changed.

---

## 10. Gaps between PLAN §3 and current code

Ordered by how strongly they constrain M3; items marked **[owner]**
look like owner-decision candidates rather than mechanical fixes.

1. **Backend `run` signature** — implemented as
   `config -> instance list -> outcome` (Refute_Core.sml:86), PLAN
   §3.1 says `config -> problem -> outcome` (PLAN.md:371).  The
   instances are QC-preprocessed (quantifiers expanded, outer ∀
   stripped, eval terms augmented).  **[owner]** M3 must pick: (a)
   keep the instance interface and have kodkod consume
   `#original`/`#goal` per instance (monomorphization for free, card
   index available for `scope` reporting), (b) widen `instance` with
   the pre-expansion goal, or (c) split preprocessing per backend
   class.  Option (a) is closest to zero-churn but collides with
   item 2.
2. **The executability gate blocks MF's core clientele.**
   `preprocess` returns `NotExecutable` → `Unknown` before any backend
   runs (Refute_Core.sml:597-602, 853-854) for: any goal with a
   quantifier over a non-enumerable type (∀n:num...), any `@`/SELECT,
   any λ over a non-enumerable type, any constant without compset
   equations.  These are precisely Nitpick-shaped goals.  **[owner]**
   M3 must restructure `refute_problem` so the gate is per-backend (or
   becomes a backend capability flag), while preserving current QC
   behavior and reason strings (the selftest asserts them).
3. **Shared normalization is QC-tuned**: `normalize` rewrites with
   `FUN_EQ_THM`/`PULL_*` and `expand_quantifiers` turns finite ∀/∃
   into conj/disj (Refute_Core.sml:389-447) before instances are
   built.  MF prefers original structure (its own preprocessing does
   quantifier handling, PLAN.md:166-172).  Follows from item 1/2's
   resolution.
4. **Certification is not in orchestration.**  PLAN §3.1 step 4
   ("Certify (§3.2) ...") is unimplemented at core level; the only
   `Refute_Cert.certify` caller is `Refute_QC.record_candidate`
   (Refute_QC.sml:232-247).  The MF backend must invoke certification
   itself and implement the verdict formula for the non-executable
   case; `QuasiGenuine` currently has zero producers (§3.3).  The plan
   should state this explicitly rather than imply the core does it.
5. **No MF config sub-record** (§2.1) — every PLAN §3.1 MF field is
   missing.  Adding `mf : mf_config` touches the 11 hand-written
   top-level updaters, both defaults, `show_config`, `Refute.sig`/
   `Refute.sml` re-exports, and the updater-locality selftest (§2.2).
   Purely mechanical, but the plan should enumerate the fields for M3
   (scope/solver/batch subset) vs M4 (mono/wf/bisim/... surface).
6. **No `Refute.nitpick` preset** and no MF modules at all
   (`Refute_Forl*`, `Refute_ModelFinder*` absent).  `Refute.quickcheck`
   exists and pins QC backends (Refute.sml:35-37); registration
   pathway for kodkod is clear (§1.2) but needs the load-time forcing
   hook in `Refute.sml`.
7. **`certify` has no cv fallback** (PLAN §3.2 "fallback `cv_eval`
   when translatable"; Refute_Cert.sml:15 uses only `CBV_CONV`).
   Already flagged by M2-D5 as a compatible future refinement; M3's
   plan should not promise it implicitly.
8. **`NoCounterexample` merge semantics** **[owner]**: any single
   backend's `NoCounterexample` wins over other backends' `Unknown`s
   (Refute_Core.sml:790-794, 872), and the formatter prints "goal
   holds for all tested finite instantiations" (:776).  For MF,
   "none" means "no model within the attempted scopes" — arguably the
   same bounded claim, but the plan must decide whether kodkod maps
   scope exhaustion to `NoCounterexample` (and whether the message
   wording still fits) or to `Unknown ["no model up to card N"]`.
9. **Single shared `timeout : real`** wrapped around the whole backend
   run by `Timeout.apply` (Refute_Core.sml:804-808).  MF needs to
   derive Kodkodi's `-max-msecs` (plus the 250 ms JVM fudge,
   PLAN.md:231-232) from the remaining budget itself, as
   `Refute_EvalSML` already does with its deadline arithmetic
   (Refute_EvalSML.sml:340-344).  Note the current code maps
   `timeout <= 0.0` to a zero-length timeout (:804-805), not to
   "no timeout" — semantics unverified beyond the code text; worth a
   plan note if "0 = unlimited" was ever intended.
10. **Monomorphization is same-type-per-instance** (§3.2 item 5): all
    tyvars ↦ rf_k in instance k; no cross-product, `card` = k.  This
    satisfies "MF receives monomorphic problems" but differs from
    Nitpick's per-type cardinality rows; MF's own scope machinery
    (`Refute_ModelFinder_Scope`) will layer per-type cards *within* an already
    monomorphic goal — compatible, but the plan should say which layer
    owns what.
11. **`refute_simp/psimp/unfold` sets exist but are producer-only**
    (§5 item 2); the MF table builder is their first consumer.  Also
    note the benign double `export_list` (theory + library); if M3
    adds set-consuming code, decide which handle is canonical
    (`Refute_Core.refute_simp` etc. carry the export functions the
    facade uses).
12. **`counterexample.substrate` is mandatory** (§3.3): the MF backend
    must fill something (e.g. `"kodkod"` or the SAT solver name); the
    formatter prints it in the header unconditionally
    (Refute_Core.sml:748-749).  `scope` is ready and unused —
    exactly the MF hook PLAN promised.
13. **selftest/Kodkodi gating**: nothing exists yet; slot in per §6.2
    (HolSmt `is_configured` + skip notice + `selftest_level` gates),
    with JVM-free parser/serializer unit tests un-gated
    (PLAN.md:679-681 wants captured transcripts under
    `src/HolRefute/tests/` — that directory does not exist yet).

---

## Appendix A — file inventory (working tree, src/HolRefute/)

| File | Lines | Role |
|---|---|---|
| `Refute.sig` / `Refute.sml` | 74 / 84 | public facade (only opaquely-ascribed module besides Refute_Eval) |
| `Refute_Core.sml` | 895 | types, config, registry, preprocess, orchestration, reporting |
| `Refute_Cert.sml` | 96 | EVAL certification |
| `Refute_Gen.sml` | 567 | genspec derivation, enumerate/cardinality caches, user+abstract registries |
| `Refute_Eval.sig` / `.sml` | 54 / 89 | plan IR re-home, PRNG (SML side), substrate registry |
| `Refute_QC.sml` | 497 | plan compiler, schedule, driver `strategy_run`, exhaustive/random backends |
| `Refute_EvalCompute.sml` | 597 | compute substrate (plan interpreter over EVAL) |
| `Refute_EvalCv.sml` | 1703* | cv substrate (per-goal synthesis + clean-theory bracket) |
| `Refute_EvalSML.sml` | 486* | native substrate (compile_install, tables, deadline hooks) |
| `Refute_Extract.sml` | 2548 | HOL→SML extraction + test-program codegen (installs `extract_tests_hook`, :2528-2546) |
| `refuteScript.sml` | 40 | rf1..rf6, ThmSetData sets, PRNG |
| `refute_cvScript.sml` | 413 | cv translations of PRNG + fixed generator table |
| `selftest.sml` | 3145* | see §6.1 |
| `Holmakefile` | 66 | see §7 |
| `theory_tests/` | — | cv export-cleanliness regressions (§6.3) |

\* includes uncommitted changes (§9).

## Appendix B — substrate seam (context only; MF does not use it)

The QC substrate interface (`Refute_Eval.sig:4-46`): plan IR
(`Test/Gen/Bind/Split/Guard/Prune`), `strategy = Exhaustive | Random of
{seed}`, `substrate = {name, priority, compile : config -> strategy ->
plan list -> compile_result}` with `compile_result = Compiled of
{run : run_input -> run_result, close : unit -> unit, last_stats} |
Inapplicable of string list`; registry priority-ordered
(native 10 < cv 20 < compute 30; Refute_EvalSML.sml:480,
Refute_EvalCv.sml:1696, Refute_EvalCompute.sml:589-591), `Auto`
selection walks it (Refute_QC.sml:276-303).  The MF backend sits
*beside* this whole subsystem at the backend-registry level — it never
touches plans or substrates — but the `Inapplicable`-with-reasons and
`close`-bracket conventions are the house style M3's Kodkodi driver
should mirror (compile once per problem, `close` deletes temp files /
kills the process).
