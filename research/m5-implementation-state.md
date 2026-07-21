# M4 implementation state — ground truth for M5 (parity completion) planning

Date: 2026-07-21.

**Method.**  Full reads of `Refute.sig`, `Refute.sml`, `Refute_Core.sml`,
`Refute_QC.sml`, `Refute_Gen.sml`, `Refute_Eval.sig/.sml`,
`Refute_Cert.sml`; full reads of `Refute_EvalCompute.sml` /
`Refute_EvalSML.sml` and structural read of `Refute_EvalCv.sml`;
targeted reads (registration APIs, frac sites, mono `inv`/`O`,
driver registration) of the `Refute_ModelFinder*` modules; selftest /
tests / theory_tests / Holmakefile / theory-script structure; plus two
live probes through `Refute.refute` (lambda gating, bounded-num).
Working tree is **clean** at commit `b751e4f3f` ("Fix M4 model finder
review findings") — M4 complete per `M4_ACCEPTANCE_SWEEP.md`.  All line
numbers read directly from this tree.  Supersedes
`m4-implementation-state.md` (the M3-tip baseline) for M5 purposes.

All paths relative to `/home/lukasz/dev/HOL/worktrees/nitpick/`;
unqualified files live in `src/HolRefute/`.

M5 scope being planned against (PLAN.md:692-711): native narrowing
engine as a 4th QC strategy; predicate-mode smart generators;
`find_unused_assms` analog; `try_refute` polish (weights, quiet mode);
`Manual/Description/Refute.smd` + help docs; deferred MF parity —
`lbtree`/`path` codata registrations, quotient/typedef DB harvest,
`merge_type_vars`, Frac/ersatz `rat`; mono promotion of relation
`inv`/`O`; bounded-num embedded quantifiers (M1-D3 deferral).

---

## Contents

1. [QC strategy seam](#1-qc-strategy-seam)
2. [Config surface](#2-config-surface)
3. [Registration APIs at the M4 tip](#3-registration-apis)
4. [Mono at the M4 tip: inv and O](#4-mono-inv-o)
5. [Front-end](#5-front-end)
6. [Embedded-quantifier preprocessing](#6-embedded-quantifiers)
7. [Tests](#7-tests)
8. [Build wiring](#8-build-wiring)
9. [TODO/deferred comment inventory](#9-deferred-comments)
10. [Summary of PLAN.md assumptions falsified at this tip](#10-falsified)

---

## 1. QC strategy seam

### 1.1 The strategy datatype — two arms, not a registry

`Refute_Eval.sig:21-23` (identical in `Refute_Eval.sml:21-23`):

```sml
datatype strategy =
    Exhaustive
  | Random of {seed : IntInf.int}
```

**There is no strategy registry.**  M2-D1's "strategy-as-data" landed as
this closed datatype plus one *backend* per strategy: `Refute_QC`
registers two `Refute_Core.backend` records — `exhaustive_backend`
(`{name = "exhaustive", weight = 20, requires = ExecutableGoal,
input = MonoInstances, run = strategy_run Exhaustive}`,
Refute_QC.sml:466-472) and `random_backend` (`weight = 30`,
`run = fn config => strategy_run (Random {seed = strategy_seed
config}) config`, :474-481) — through the generic
`Refute_Core.register_backend` (:487-488).  The extensible registry is
the *backend* registry (`Refute_Core.sml:1053-1103`); the strategy
datatype itself is closed.

**Where a 4th (narrowing) and 5th (smart generators) strategy plug
in**: a new `strategy` constructor in `Refute_Eval.sig/.sml` + a new
backend record in (or beside) `Refute_QC` + handling in every
substrate's `compile` (each dispatches on `strategy`; an unsupported
strategy must become `Inapplicable`, which today would be a
non-exhaustive match — all three substrates pattern-match the two
constructors directly, see §1.4).  Alternatively a narrowing engine can
bypass `strategy` entirely and register only as a backend (its `run`
need not go through `strategy_run`/the substrate seam at all) — the
backend registry supports that without touching `Refute_Eval`; the
cost is losing the substrate seam's Auto fallback and the shared
`schedule`/`record_candidate` scaffolding (:174-236, 334-464).

### 1.2 The substrate record — as actually implemented

`Refute_Eval.sig:42-46` (structure `:>`-ascribed, so this is exact):

```sml
type substrate =
  { name : string,
    priority : int,
    compile : Refute_Core.config -> strategy -> plan list ->
      compile_result }
```

- No `applicable` field: applicability = `compile` returning
  `Inapplicable of string list` (`compile_result`, :38-40).
- `compile_result = Compiled of compiled_test | Inapplicable …`;
  `compiled_test = {run : run_input -> run_result, close : unit ->
  unit, max_chunk : int option, last_stats : (string * int) list ref}`
  (:32-36); `run_input = {genuine_only, card, size, draws : int,
  ignored : candidate list}` (:25-30); `run_result = CexFound of
  candidate | Exhausted of {complete : bool} | GaveUp of string`
  (:16-19); `candidate = {env : (term * term) list, genuine : bool}`
  (:12).
- Substrate registry: `substrate list ref` sorted ascending by
  `priority`, ties by name (`Refute_Eval.sml:144-165`); registration
  replaces same-named entries.  Priorities: native = 10, cv = 20,
  compute = 30 → Auto tries native, cv, compute in that order
  (`Refute_QC.compile_auto`, :277-294, folding over
  `get_substrates ()`); an explicitly selected substrate never falls
  through — `Inapplicable` becomes `SelectionFailed` ⇒ `Unknown`
  (`compile_explicit`, :296-311).

### 1.3 The plan IR as frozen

`Refute_Eval.sig:4-10` — **six** constructors, not the five in
PLAN/M1-D2 (`Prune` was added):

```sml
datatype plan =
    Test of term
  | Gen of term * plan
  | Bind of term * term * plan option * plan
  | Split of term * (term * term list * plan) list
  | Guard of term * plan
  | Prune
```

Payloads: `Gen (variable, next)`; `Bind (variable, rhs_expression,
optional_fallback_plan, next)` — the fallback regenerates the variable
when the bind expression is stuck; `Split (scrutinee,
[(constructor, fresh_vars, branch_plan)])`; `Guard (premise, next)`;
`Prune` = "no hit here, continue" leaf.  The production plan compiler
(`Refute_QC.compile_plan`, :65-137 — the `mk_smart_test_term'` port,
with the algorithm documented in the comment :44-64) never emits
`Prune`; only `Refute_EvalCv`'s internal translation-probe plan does
(`List.foldr Guard Prune payloads`, Refute_EvalCv.sml:1111).
`smart_quantifier = false` degrades to
`gen_all (free_vars goal) (Test goal)` (:133-136); `optimise_equality`
gates the `Bind`/`Split` equality optimizations (:119-130).
Helpers exported for substrate writers: `plan_gen_types`, `same_env`,
`ignored_candidate`, `fully_applied_constructor`, and the
selftest-only `dump_plan`/`dump_stream` stream hooks
(`Refute_Eval.sig:57-64`).

### 1.4 How strategies drive plans; the ground-candidate assumption

`Refute_QC.strategy_run strategy config instances` (:334-464):
compile one plan per instance (:337-338; dumped at trace ≥ 3,
:339-345) → substrate selection (:347-349) → `schedule instances size`
(:174-189: `(card, size)` pairs ordered by `card + size` then `card`
when any instance's `size_matters`, else one entry per card at full
size) → per entry, call `#run compiled` with `run_input`; exhaustive
calls once with `draws = 0` (:428), random loops `chunks` over
`iterations` in `max_chunk`-bounded draws (:400-427).  Hits go through
`record_candidate` (:195-236): filter env to goal frees, certify via
`Refute_Cert.certify`; `Certified` accumulates, `Discarded` retries
with the candidate added to `ignored`, `Potential` is printed and the
search retries genuine-only (Isabelle's keep-searching flow).
Terminal mapping :448-455: cexs ⇒ `Counterexample`, `complete` ⇒
`NoCounterexample`, else `Unknown ("random search exhausted" /
"search space not exhausted" :: gave_up)`.

Substrate internals (each dispatches `case strategy of Exhaustive …
| Random …` exactly once):

- **compute** (`Refute_EvalCompute.sml`): `compile` at :553-560
  (validation up front via `validation_reasons` :489-551, then
  `exhaustive_compile` :201-231 / `random_compile` :416-454).  The
  interpreter `traverse` (:117-199) is CPS — generation and testing
  *interleave* (a `Gen` continuation contains the rest of the plan,
  so premise `Guard`s prune generation-space as designed), but every
  `Gen` yields a **ground term** before anything downstream runs, and
  `Test`/`Guard`/`Bind`/`Split` all `computeLib.EVAL_CONV` a fully
  instantiated term to a literal `T`/`F`/constructor (:12-18,
  130-189).
- **cv** (`Refute_EvalCv.sml`): `compile` :1479-1569; strategy
  dispatch in `compile_card` :1411-1477 (`define_exhaustive` /
  `define_random` build whole-loop HOL functions, evaluated via
  `cv_eval`; option/sum result decoding at :1424-1473).  Theory
  bracket: `snapshot`/`revert` :35-68 (delete_type/const/binding +
  `Theory.scrub` + `cv_memLib.prune_stale_entries`),
  `with_clean_theory` under `theory_mutex` + uninterruptible :94-105.
  cv-`Inapplicable`: out-of-fragment types (`validate_supported`
  :223-263 — tyvars, custom generators, functions in data positions,
  nested recursive datatypes), partial constants (`partial_names`
  :1037-1040: HD/TL/EL/LAST/FRONT/THE/OUTL/OUTR ⇒ `Precondition`),
  residual `cv_auto_trans` preconditions (:1105-1113), any `HOL_ERR`
  (:1564-1569).  `max_chunk = SOME 1024` (:1561) — the only substrate
  with a chunk bound.
- **native** (`Refute_EvalSML.sml`): `compile` :410-420 →
  `compile_locked` :326-408; strategy only seeds the PRNG state
  (:360-364) — the strategy split is baked into the generated SML by
  `Refute_Extract` (`extract_tests_hook` :42-46, installed by
  `Refute_Extract.install_extractor` from `Refute.sml:28`).  Generated
  code is compiled via the `PolyML.compiler` loop (:216-255) under
  `compiler_mutex` (:261-290); hits reconstruct ground HOL terms via
  thunk tables (:89-201).

**Narrowing violates the seam's central assumption.**  Every substrate
evaluates the property only on *ground* candidates (candidate-at-a-
time in the sense that matters: a full environment of closed terms
exists before `Test` runs).  `candidate.env` is `(term * term) list`
of ground bindings; `run_input`/`ignored` assume ground envs
(`same_env` equality).  Property-directed refinement of partial values
needs (a) a partial-value carrier in the candidate/plan types, (b) a
`Test` evaluator that residuates instead of demanding `T`/`F`, and
(c) a refinement loop driven by which variable position blocked —
none of which the `compile : config -> strategy -> plan list ->
compile_result` contract expresses.  Realistic M5 options: (i) new
`strategy` constructor + a dedicated narrowing interpreter registered
as a *substrate* that only accepts that strategy (all other substrates
return `Inapplicable` for it — requires adding the new match arm in
all three), reusing `strategy_run`'s scheduling/certification; or
(ii) a self-contained narrowing backend beside `Refute_QC` that
consumes the plan IR (or the raw instance) directly and reuses only
`record_candidate`-style certification.  The plan IR itself is
narrowing-compatible (Gen/Guard/Split structure is exactly the
premise-pruning skeleton narrowing wants); the `compiled_test`
run-loop contract is what does not fit.

### 1.5 PRNG

One 64-bit LCG, normative constants in `Refute_Eval.sml:48-73`
(`rand_next` = `6364136223846793005 * s + 1442695040888963407`
mod 2^64, output = high 32 bits, `rand_below` via multiply-shift;
`rand_below_limit` = 2^32), mirrored in `refuteTheory` and the cv
translation.  Consumption discipline lives in
`Refute_EvalCompute.random_*_with` (:238-389), explicitly
parameterized over the draw primitive so cv candidate dumps replay the
identical stream (Refute_EvalCv:1590-1618 routes draws through
`cv_eval` then reuses `Refute_EvalCompute.random_entry_with`).
Session seed: `session_seed : IntInf.int ref = ref 42`
(Refute_Eval.sml:75), advanced per random run when `#seed qc = NONE`
(`Refute_QC.strategy_seed`, :320-329).  A narrowing engine has no
PRNG obligation, but a 5th random-flavored strategy would inherit the
lockstep-across-substrates constraint (CLAUDE.md "Determinism"
paragraph).

## 2. Config surface

### 2.1 qc_config — `depth` exists and is dead

`Refute_Core.sml:57-69`, defaults :149-161:

| field | default | consumer |
|---|---|---|
| `size` | 10 | schedule (Refute_QC:353, 174-189) |
| `iterations` | 100 | random chunk loop (Refute_QC:403) |
| `depth` | 10 | **none** — reserved (grep: only updaters, `show_config` :991, updater-locality test selftest.sml:8049) |
| `finite_types` | true | monomorphization (:833-838) |
| `finite_type_size` | 3 (clamped 1-6, :831) | ditto |
| `default_type` | `[num]` | ditto |
| `substrate` | `Auto` | `compile_selected` (Refute_QC:313-316) |
| `allow_function_inversion` | false | **none** — reserved (function-value random generation runs unconditionally via `random_function_with`, Refute_EvalCompute:241-389) |
| `use_subtype` | false | **none** — reserved (abstract-generator predicates are *always* inserted as `Guard`s via `Refute_Gen.predicate_of` in `guarded_gen`, Refute_QC:18-23) |
| `seed` | NONE | `strategy_seed` (Refute_QC:320-329) |
| `smart_quantifier` | true | plan compiler (Refute_QC:133) |
| `optimise_equality` | true | plan compiler (Refute_QC:119) |

`depth` is the natural narrowing-depth knob (Isabelle's `depth` is
narrowing-only) — it is already plumbed end-to-end
(`upd_depth`, sig :92) and merely unconsumed.  **There is no
narrowing/strategy enum anywhere in the config**: `substrate_choice =
Auto | Compute | Cv | NativeSML` (:55) selects evaluation substrates,
not strategies; strategies are selected via `backends`
(`SOME ["exhaustive", "random", …]`).  A narrowing strategy therefore
surfaces to users as a new backend name (and/or a new
`substrate_choice` arm if implemented as a substrate).

### 2.2 mf_config — no unimplemented-value guards remain

Type :71-105, defaults :163-197.  Changes vs. the M3 tip: **every M4
guard clause is gone from `validate_mf_config`** (:515-548), and the
formerly-guarded fields now default to their Isabelle values:
`specialize = true`, `box = [(NONE, NONE)]` (smart),
`binary_ints = NONE` (smart), `bits = [1..10]`,
`star_linear_preds = true`, `iter = [(NONE, [0,1,2,4,8,12,16,20,24,
28])]`, `bisim_depth = [9]`, `finitize = [(NONE, NONE)]` (smart),
`whack = []`, `need = NONE`, `max_potential`/`max_genuine` = 1 but
unclamped upward.

What `validate_mf_config` still raises on (all *range* checks, not
feature guards; `range_error` :511-513 raises
`HOL_ERR {origin_function = "validate_mf_config"}`):
`max` row keys must be constants or variables (:517-521); `bits`
values in 1..31 (:522-526); `iter` rows nonempty/nonnegative
(:527-531); `bisim_depth` ≥ -1 (:532-535); `max_genuine` ≥ 1
(:540-542, with the comment explaining the zero-budget ambiguity);
`max_potential` ≥ 0 (:543-545).  **PLAN.md's M3-D3 sentence "Config
fields exist; unimplemented values raise" is obsolete at this tip** —
there is no unimplemented mf value left; the only "not implemented"
surfaces remaining are the two dead qc fields above and `format`
(present, updatable, still zero functional consumers — grep:
`show_config` :1031 and the updater tests only).

Updater mechanism unchanged from M3: `mf_update` datatype with 34
constructors (:550-584), `change_mf` (:586-645), `upd_*` per field
(:651-684), every route through `validate_mf_config` (:647-649).
The add-a-field cost list from m4-implementation-state §3 item 8 still
applies verbatim.

### 2.3 `expect` machinery (post-M3-D6, unchanged shape)

`expectation` seven-way (:46-53).  `certainty_expectation` (:1502-
1504) maps certainty → expectation; `expectation_holds` (:1514-1523)
— `ExpectCex` accepts any non-empty list; specific expectations
compare against `best_certainty` (:1383-1389, max by
`certainty_rank`); `check_expect` (:1525-1530) raises
`HOL_ERR "Refute" "expect"` with expected/actual names plus the
formatted outcome.  `refute_problem` always reports, then checks, then
returns (:1532-1535).

### 2.4 New since M3: per-backend certainty ceilings

`backend_registration = {backend, certainty_ceiling}` (:145-147);
`certainty_ceiling = config -> instance list -> certainty` (:143,
contract comment :140-142: must upper-bound `run`'s best certainty —
overestimate costs an early stop, underestimate suppresses stronger
backends).  `register_backend` defaults the ceiling to `Genuine`
(:1077-1080); `register_backend_with_ceiling` is public
(Refute.sig:53-54, re-wrapped in Refute.sml:59-65).  The race's
`decisive` now compares against the *max ceiling of the selected
backends* (:1391-1398, computed in `refute_problem` :1562-1573)
instead of a fixed rank ≥ QuasiGenuine — commit `e8c30deac`.  Kodkod
registers `kodkod_certainty_ceiling`
(Refute_ModelFinder.sml:859-886, registered :954-956): `Genuine` iff
certification is reachable (`falsify` ∧ some executable instance) or
the genuine-fallback conjuncts all hold (no `wf := true`, no forced
finitize, `total_consts ≠ SOME true`, mono nondefs covered, no poly
nondefs — checked against the live ancestry via
`MFH.all_nondefs_of ()`), else `QuasiGenuine`.  Any new M5 backend
should ship a ceiling (a narrowing backend's is `Genuine` only when
certification can run; partial-value cexs are `Potential`).

## 3. Registration APIs at the M4 tip

All registries are session-level ML refs declared together in
`Refute_ModelFinder_HOL.sml:371-375` (record types :357-367; comment
:369-370 stresses registration never extends the theory).  Everything
in this section **is** exported through `Refute.sig` — the M3-era
"no public facade" gap is closed.

### 3.1 `register_codatatype`

`Refute.sig:57-59` / `Refute.sml:68`:

```sml
val register_codatatype :
  {tyop : {Thy : string, Tyop : string},
   case_const : term, constructors : term list} -> unit
```

Definition `Refute_ModelFinder_HOL.sml:2061-2136`: validates
non-empty/constant/distinct constructors, result-operator agreement,
rejects interpreted and function operators, cross-registry conflicts
(:2086-2093), then prepends to `codatatype_registry` (shadowing).
**Built-in table** `builtin_codatatypes` :1973-1981 — four descriptors
keyed `{Thy, Tyop, case_name, constructor_names}`:
`llist$llist` (LNIL/LCONS), `ltree$ltree` (Branch),
`itree$itree` (Ret/Div/Vis), `itreeTau$itree` (Ret/Tau/Vis).
Lazy: descriptors resolve to terms only `if theory_is_available Thy`
(:1950-1952, 1957-1968), memoized in `builtin_codatatype_cache`
(:1983); `codatatype_for` checks explicit registry then built-ins
(:2008-2011); `current_codatatype_registry` merges (:2013-2024).
**M5's `lbtree` and `path` registrations are two more rows in
`builtin_codatatypes`** (plus availability-gated constant descriptors
and corpus tests).

### 3.2 `register_typedef` + the detection guard

`Refute.sig:63-64` / `Refute.sml:70`:

```sml
val register_typedef :
  {ty : hol_type, abs : term, rep : term, absrep_thm : thm} -> unit
```

Definition :2381-2430; the *stored* `typedef_info`
(:364-366) is richer — `{ty, rty, abs, rep, pred, inverse_axioms :
term list, univ : bool}` — derived by `parse_absrep` (:2316-2379) and
cross-checked against the theory's own `<tyop>_TY_DEF` via
`raw_typedef_data` (:2294-2314; registration *raises* if the TY_DEF is
absent, :2410-2411).

**Unregistered-typedef guard** (M4-D9): recognizer
`unregistered_typedef_type` :3305-3321 (a constant of function type
whose abstract side is uninterpreted, unregistered anywhere, and whose
`raw_typedef_data` matches — i.e. it looks like a Rep/Abs morphism);
`first_unregistered_typedef` :3323-3329 scans constants;
`unregistered_typedef_reason` :3331-3335 produces
`"unregistered typedef <Tyop>: register with Refute.register_typedef"`.
Two driver call sites: pre-search over `#original`/`#evals`
(Refute_ModelFinder.sml:903-905 → `Unknown [reason]` :941-942) and
post-preprocess over `nondef_ts @ def_ts` (:318-320, raising
`NOT_SUPPORTED`, caught at :922-923) — the latter catches morphisms
entering via unfolded wrappers.  **M5's "DB harvest" replaces the
degradation with automatic registration**; `raw_typedef_data` is
already the harvesting primitive (it reads `DB.fetch Thy
(Tyop ^ "_TY_DEF")`).

### 3.3 Quotients

`register_quotient` exists and is public (`Refute.sig:60-62`,
definition `Refute_ModelFinder_HOL.sml:2244-2292`).  The theorem shape
is authoritative over the caller's `partial` flag:
`quotient_theorem_info` :2211-2231 accepts a total-extensionality
theorem (`dest_total_equivalence` :2166-2194) or a bare
`quotient$QUOTIENT` theorem (:2196-2209, defaulting to the sound
partial encoding, comment :2279-2282).  `quotient_registry` (:372)
has **no built-ins and no DB harvest** — `Refute_Gen`'s QC-side
`quotient_types ()` (Refute_Gen.sml:109-128, reading the `"quotient"`
ThmSetData set plus `named_quotient_types = ["real", "rat"]` :120)
shows what an MF-side harvest would read, but it is used only to
refuse QC generation with a better message.

### 3.4 `rat`/Frac — scaffolding only, nothing live

- `frac_registry : frac_info list ref` (:374; `frac_info = {tyop,
  ersatz : ersatz list}` :367) is declared and **never assigned** —
  there is no `register_frac`, so `is_frac_type` (:3067) is constantly
  false and the frac disjunct of `is_data_type` (:3069-3072) plus the
  frac conflict guards in the three registration functions
  (:2090, 2262, 2400) are dead.  `rat` is registered nowhere.
- Nut: `cst` carries `Gcd | Lcm | Fracs | NormFrac`
  (Refute_ModelFinder_Nut.sml:22, 105); `choose_rep` has rep branches
  for `Fracs`/`NormFrac` (:1128-1141) and Gcd/Lcm in the arithmetic
  rep list (:1150-1161) — all commented "unreachable by the M3
  closure proof" / "retained for M4 API stability"; **no producer
  emits any of the four**.
- Kodkod: the `to_r` cases for Gcd/Lcm/Fracs/NormFrac **raise** via
  `m4_translation` (:2261-2270; `m4_translation` :1833-1835 raises
  `NOT_SUPPORTED (location ^ ": feature not yet translated")` — note
  the M3-era message text was reworded).  The *relation tabulators*
  for `gcd_rel`/`lcm_rel`/`norm_frac_rel` are live code but never
  driven (`isa_norm_frac` :387-392, tabulation :438-446).
- Peephole: index reservations `gcd_rel = (3,~11)`, `lcm_rel =
  (3,~12)` (:136-137), `norm_frac_rel = (4,~1)` (:138), comments
  "retained for index/API stability" (:134-135).
- Preproc: `binary_int_blockers` (:108-111) is a **live** list naming
  `frac$abs_frac`, `frac$rep_frac`, `gcd$gcd`, `gcd$lcm`,
  `refute$nat_gcd`, `refute$nat_lcm`, `refute$Frac`,
  `refute$norm_frac` — it *disables* binary-int encoding on rational
  content (`may_use_binary_ints` :113+), and the driver has a user
  message about it (Refute_ModelFinder.sml:341-344).  The `refute$…`
  names it anticipates do **not** exist in `refuteScript.sml` yet —
  M5's Frac work adds the theory-side `Frac`/`norm_frac`/`nat_gcd`/
  `nat_lcm` constants (Nitpick.thy parity) plus a `register_frac`
  entry, producers in nut conversion, and the model-side normalizer.
- Model: **no term-postprocessor registry exists** (grep for
  postprocess: none).  Reconstruction is structural
  (`term_for_data_type` applies constructors at
  Refute_ModelFinder_Model.sml:575); the only post-pass is
  `friendly_term`/`user_friendly_const` (:668-760, already
  special-casing quotient-normal reserved names at :700-701) — the
  natural hook points for a `rat`/`real` Frac normalizer.  PLAN §3.4's
  "term postprocessors (ML-level, session-only)" registry is
  **unbuilt**.

### 3.5 `register_ersatz`

Public (`Refute.sig:65-67`).  `builtin_ersatz` still the single
`pred_set$CARD → refute$card'` row
(Refute_ModelFinder_HOL.sml:3407-3409); `register_ersatz` :3411-3418
(replace-by-original), `current_ersatz_table` :3420-3424 (user rows
shadow built-ins), consumed via `mf_context.ersatz_table` (:403,
populated :4699) and preproc matching
(Refute_ModelFinder_Preproc.sml:1395-1420).

## 4. Mono at the M4 tip: inv and O

**Surprise: relation inverse and composition are already promoted.**
PLAN.md's M5 bullet ("Revisit monotonicity handling of relation
inverse and composition (`inv` and `O`), promoting them only after
dedicated soundness and scope-fusion coverage") and README:165-169
("intentionally not in M4: … monotonicity promotion for relation
inverse and composition") describe the *pre-M4-decision-15* plan.
PLAN_M4.md decision 15 superseded it ("`relation$inv`/`relation$O`
promotion (Converse/Composition are ported and reachable) is done in
the same commit — free precision"), and the code confirms:

- **Nut producers exist**: `nut_from_term` emits
  `Op1 (Converse, …)` for `relation$inv`
  (Refute_ModelFinder_Nut.sml:687) and `Op2 (Composition, …)` for
  `relation$O` (:692-695, with the comment noting HOL4's `R1 O R2`
  applies R2 first so the argument order is swapped);
  `is_fully_representable_set` handles `Converse` (:812).
- **Kodkod translation is live**: `to_r` cases for `Converse`
  (Refute_ModelFinder_Kodkod.sml:2339) and `Composition` (:2529, with
  an arity check raising at :2602).
- **Mono calculus handles both natively**: `do_converse`
  (Refute_ModelFinder_Mono.sml:1083-1093) and `do_composition`
  (:1095-1108), dispatched from `const_like` at :1214-1219 (between
  `relation$TC` → `do_fragile_operation` :1208-1213 — comment: "TC is
  translated natively as Closure, so mono must retain Nitpick's
  fragile-set-operation mtype" — and the selector/constructor cases).
  Both build `relation_mtype` arrows (:1071-1081) sharing one fresh
  annotation variable and constrain it `Neq (A New)`
  (`add_annotation_atom_comp Neq [] (V variable) (A New)`), i.e.
  exactly Isabelle's `converse`/`relcomp` cases in `nitpick_mono.ML`.
- **No deferral comment exists in the file** (grep for
  M5/defer/later/TODO in Mono.sml: nothing).  The selftest's mono
  section includes relation-builtin mtype pins
  (selftest.sml:1994-2434 region; Mono_Nits table :2227-2355).

Remaining M5 substance here is therefore only what the PLAN bullet's
subordinate clause asks for — *dedicated soundness and scope-fusion
coverage* (and updating README:169) — not implementation.

Mono wiring facts M5 inherits: the public surface is
`formulas_monotonic : mf_context -> bool -> hol_type -> term list *
term list -> bool` + `trace : bool ref` + a `Test` substructure
exposing the calculus internals
(`Refute_ModelFinder_Mono.sig:54-60`, test signature :1-52).  The
Scope module still holds the M3 `is_type_actually_monotonic _ = false`
stub (Refute_ModelFinder_Scope.sml:689-691) for its *default*
`mono_partition`; the driver overrides it via the parameterized seam —
its own `is_type_actually_monotonic` (Refute_ModelFinder.sml:354-372)
calls `MFMono.formulas_monotonic` under
`Timeout.apply (#tac_timeout context)` (:361-363, timeout/BAD →
false + trace report :364-367), memoized per run in
`calculus_mono_cache` (:355-357), threaded through
`MFS.mono_partition_with` (:384-385).  `solve` inside the calculus is
additionally bounded by `tac_timeout`
(Refute_ModelFinder_Mono.sml:1698).

## 5. Front-end

### 5.1 Public entries (`Refute.sml`)

`refute = Refute_Core.refute` (:32); `refute_def tm` = refute under
`!the_config` (:33); `refute_goal cfg (asl, g)` =
`refute_problem cfg {goal = g, assumptions = asl, evals = []}`
(:35-37); `refute_top ()` pulls `proofManagerLib.top_goal ()`
(:39-40); `quickcheck tm` = preset `backends := SOME ["exhaustive",
"random"]` (:42-44); `nitpick tm` = preset `SOME ["kodkod"]`
(:46-48); `REFUTE_TAC` raises `HOL_ERR "Refute" "REFUTE_TAC"` carrying
the fully formatted counterexample report when one is found, else
`ALL_TAC` (:50-56).  Load-time side effects (:25-30):
`Refute_Extract.install_extractor ()`, `Refute_QC.register_backends
()`, `Refute_ModelFinder.register_backends ()`.

**`try_refute` does not exist** (grep over all sources; README:166
lists the try-style polish among not-in-M4 work only implicitly via
the M5 list).  **`find_unused_assms` does not exist** (README:166
names it as intentionally not in M4).

### 5.2 Backend registry and what weights do today

Registry: `(string * backend_registration) list ref` kept sorted
ascending by weight, ties by name (`backend_before`/`insert_backend`,
Refute_Core.sml:1053-1064).  Registered weights: exhaustive 20,
random 30 (Refute_QC:468, 476), kodkod 50
(Refute_ModelFinder.sml:948).  Weight effects at this tip:

1. **Sequential execution order**: `#sequential cfg` uses
   `ParList.get_first` over jobs built in registry order (:1574-1583)
   — lowest weight runs first (exhaustive → random → kodkod).
   Parallel mode (`ParList.get_some`) races them unordered.
2. **Tie-breaking**: among non-decisive counterexample results of
   equal certainty rank, *lower* weight wins
   (`best_counterexample_result`, :1400-1420).

There is no try-style budget scaling or weight-proportional anything —
the M5 `try_refute` item starts from these two behaviors.

### 5.3 Printing / verbosity

One trace: `Feedback.register_trace ("Refute", trace, 4)`, default 1
(`Refute_Core.Private`, :919-926).  Levels: 1 = outcome reports
(`report_outcome` :1376-1377, also the potential-then-keep-searching
prints from `record_candidate`, Refute_QC:233-235); 2 = substrate
selection (Refute_QC:265-275), schedule-entry timings (:433-437),
excluded-QC-backend reasons (Refute_Core:1555-1557); 3 = plan
pretty-print (Refute_QC:339-345, via `pp_plan` :139-172); 4 =
registered but unused headroom.  MF additionally surfaces Kodkodi
stderr at trace ≥ 2 (Refute_Forl) and solver warnings at 1.  A
`quiet` mode for meta-tools (PLAN M5) = trace 0 today; nothing
config-level.

### 5.4 Orchestration facts M5 inherits

`refute_problem` (:1532-1613): select configured backends (filtered by
`requires` vs. per-form executability, :1538-1557; excluded-QC reasons
merged into terminal Unknowns :1594-1602), compute ceiling, race via
ParList, winner = first `decisive` result; else best counterexample by
rank-then-weight, else `NoCounterexample` if any backend said so, else
merged Unknowns.  Backend exceptions → `Unknown [name ^ ": " ^ …]`
(`run_backend` :1433-1451, incl. per-backend `Timeout.apply` and
`NoGenerator` mapping :1444-1445).  Instances carry `qc_gate :
string list option` (NONE = executable), `card`, `size_matters`
(:121-127); backends declare `input : MonoInstances | PolyOriginal`
(:130-138) — kodkod consumes `PolyOriginal`
(Refute_ModelFinder.sml:951).

## 6. Embedded-quantifier preprocessing

All in `Refute_Core.sml`; runs inside `preprocess_forms`'
`make_instance` (:868-893) per monomorphized instance:

1. `strip_outer_forall_body` (:686-688) strips the outer universal
   closure; `normalize` (:690-701) rewrites with `NOT_EXISTS_THM`,
   `NOT_FORALL_THM`, `AND_IMP_INTRO`, `FUN_EQ_THM`, `PULL_EXISTS`,
   `PULL_FORALL`, then strips again.
2. `expand_quantifiers` (:703-748): recursive descent; a `∀`
   (`boolSyntax.is_forall`) whose bound variable's type satisfies
   `Refute_Gen.enumerate ty = SOME values` becomes
   `list_mk_conj` of substitution instances; `∃` dually with
   `list_mk_disj`; non-enumerable binders are left in place.
3. `has_unexpanded_binder` (:750-769): any remaining
   `is_forall`/`is_exists`/**`is_select`** ⇒ true; **an abstraction
   whose bound variable's type is not enumerable ⇒ true**
   (:754-761); combs descend.
4. Gate (:877-885): binders remaining ⇒ `qc_gate = SOME
   ["not executable: unexpanded binder"]`; else the compset check
   `nonexecutable_constants` (:796-820, constructor- and
   literal-aware :771-794) ⇒ `SOME ["not executable: <constants>"]`;
   else `NONE`.

**The enumerability oracle** is `Refute_Gen.enumerate`
(Refute_Gen.sml:497-567), capped by `cardinality` (:440-480) at
`enum_cap = 256` (:6): enum datatypes ≤ 256; char (256); words with
2^width ≤ 256; non-recursive datatypes and function types by capped
product/power; `GenNum Num`/`Int` are `NONE` (:461-462) — hence
`num`/`int` quantifiers never expand.  There is **no bounded-num
recognizer**: nothing pattern-matches `∀n. n < k ⇒ P n` /
`∀n. n ≤ k ⇒ P n` (grep for such recognizers over
Refute_Core/Refute_QC: none) — that is exactly the M1-D3 → M5 gap,
and the insertion point is `expand_quantifiers`' forall/exists cases
(recognize the bound, expand to the finite conjunction, cap by
`enum_cap`).

**Live-probe results at this tip** (via `Refute.refute`,
`backends = SOME ["exhaustive"]`):

- `q (!n:num. n = 0)` ⇒ `Unknown ["not executable: unexpanded
  binder"]` (also pinned by selftest.sml:9738-9750).
- `!m. m < n ==> m * m < n * n` ⇒ runs (outer binders are generated
  variables + `Guard`, not embedded quantifiers).
- **Surprise:** `MAP (\n:num. n + 1) xs = xs` and
  `EVERY (\n:num. n < 5) xs` ⇒ `Unknown ["not executable: unexpanded
  binder"]`.  The abstraction clause of `has_unexpanded_binder`
  (:754-761) gates *any literal lambda over a non-enumerable type*,
  even though EVAL reduces such applications fine (the extraction
  goldens use exactly `MAP (\n. n+1)…`, selftest.sml:8984, via the
  substrate layer which has no such gate).  Isabelle's Quickcheck
  handles these.  No selftest pins this behavior for lambdas (the
  pinned cases use genuine quantifiers), and no comment marks it
  deliberate.  M5's bounded-num work should widen this gate too:
  a λ-binder is only a problem when the *quantified expansion* left
  it, not when it is an ordinary function argument.

## 7. Tests

### 7.1 selftest.sml (14,345 lines) — structure and gating

One program; `diemode := Remember erc` (:22-23), `exit_count0 erc`
(:14345); sections delimited by `tprint` headers (no banners).
`selftest_level` from `HOLSELFTESTLEVEL`, default 1 (:25-32).

Level-2 gate sites: cv per-goal synthesis (:10598), native
timeout/benchmark (:10854), cv conformance + streaming/racing
(:11118), full substrate-conformance matrix + candidate-stream
equality (:11762; the level-1 path runs a conformance *smoke*,
:11752), full public corpus (:11775; level 1 runs `corpus_smoke`
:11790), the whole Kodkodi MF corpus `run_level2_mf_corpus`
(:14341) and `corpus_potential` (:14343).  Kodkodi-configured gates:
`bridge_configured` (:7005) for the live-bridge `local` block
(:6986-7846; interrupt cleanup additionally needs level ≥ 2, :7840),
the kodkod registration pin (:11982), `run_mf_task20_suites`
(:14091) and `run_mf_acceptance` (:14308) skip-with-message.

Section map (by tprint, M4-tip line ranges): skeleton/support-theory
:33-116; cv ancestry :118-130; **Refute_PropSat** :132-259; MF names
:261-403; MF HOL tables + registration guards + (co)inductive
recognition/wf/unroll goldens :404-1650; MF HOL synthesis :1652-1992;
**MF mono** :1994-2434 (Mono_Nits :2201-2355); **MF preproc goldens**
:2437-3846 (bisim axioms :2444, quotient/typedef axioms :2520,
binarize :2654, destroy :2863, box/uncurry :3093, specialization
:3540); scope :3848-4185; util :4187-4257; rep :4259-4775; kodkod
bounds/SUA/need :4777-5209; peephole atoms :5211-5240; nut
:5242-5633; kodkod translation + model reconstruction (incl.
codata cycles/recheck, binary-integer backend :6507) :5635-6580;
peephole :6582-6710; FORL serializer goldens :6712-6906; transcript
parser :6908-6984; live bridge :6986-7846; PRNG + cv build-time
generators :7848-7979; **core config** :7981-8298 (the
`*_default_and_unlock_are_pinned` family :8102-8248,
`range_guard_is_pinned` :8271-8298); registry/ceilings/racing
:8300-8811; refined expectations :8814-8839; generators + extraction
:8841-9429; enumeration/registries :9432-9560; preprocessing +
executability + gate merging :9563-9811; QC plan compiler + substrate
seam :9813-9936; QC backends :9938-10405; cv/native substrate suites
:10409-11140; public corpus :11140-11440; conformance :11470-11790;
certification/facade :11792-11955; MF facade pins :11957-12020;
**M4 acceptance corpus** :12022-13643; differential + soundness +
incremental :13645-14059; task-20/timed drivers :14090-14345.

Guard pins at this tip: **`range_guard_is_pinned`** (:8271-8298) pins
the nine surviving `validate_mf_config` range errors (max row key,
max_genuine ≥ 1, max_potential ≥ 0, bits 0/32, iter empty/negative,
bisim_depth empty/−2) — the M3-era `m4_guard_is_pinned` is gone.  The
"default-and-unlock" family (:8102-8248) pins each formerly-guarded
field's new default and that overrides are accepted.  No `m5` string
exists anywhere in the file.

M4 acceptance corpus: `mf_acceptance_cases` = 24 base cases
(:12186-12285); base config `batch_size 8`, `card [1..6]` (:12064),
enforced kodkod/`max_threads 1`/`timeout 30`/sequential (:12069);
**13 groups** (`mf_acceptance_groups` :13636-13643): M3 baseline,
Induct_Nits, Special_Nits, Integer_Nits, Datatype_Nits, Record_Nits,
Pattern_Nits, Typedef_Nits, Core_Nits, Refute_Nits, Manual_Nits,
Hotel_Nits, M3 refusal flips; count pins :13601-13622 (integer 38,
integer_nits 80, datatype 16, record 15, typedef 17, core 38,
refute 40, manual 36, hotel 1); each group runs under MiniSat_JNI
then a SAT4J `sat4j_smoke` subset via `run_timed_mf_group` (:14291).

**Where M5 corpora slot in** (house pattern: `tprint` +
`require_msg (check_result f) …`, cost-gated on `selftest_level`):
narrowing execution suites next to the QC backends (:9938-10405) and
its conformance next to the substrate conformance block
(:11470-11790); smart-generator derivation near the generator/
extraction region (:8841-9429); `find_unused_assms` near the facade
suites (:11900-11955); new Kodkodi-dependent cases extend
`mf_acceptance_cases`/`mf_acceptance_groups` + the count pins; a new
level-2 driver block joins :14330-14343.

### 7.2 tests/ (checked-in data)

Six `.kki` serializer goldens byte-compared with an injected header
(selftest :6892-6904): `forl-layout.kki`, `forl-expressions.kki`,
`forl-multi.kki`, `mf-kodkod-translation.kki`, plus the M4 additions
`mf-binary-integers.kki` (:6898) and `mf-bisim.kki` (:6901).
Transcript fixtures `kodkodi-{sat,unsat,batch,timeout,error}.stdout` +
`kodkodi-{timeout,error}.stderr` parsed at :6937-6980.  All are
prerequisites of `holrefute-selftest.log` (Holmakefile:65-77).

### 7.3 theory_tests/ — now three pairs

Driven by the parent Holmakefile :82-89 (POLY + level ≥ 2 only, never
from `selftest.exe`).  The M2 cv pair (`refuteCvClean(Check)Script`)
and M3 MF pair (`refuteMfClean(Check)Script`) are joined by the M4
**registration pair**: `refuteRegistrationCleanScript.sml` (parents
`refuteTableZoo`) registers a `zoo_tree` codatatype + `zoo_three`
typedef, refutes `zoo_wf_lfp 1 ∧ (x:zoo_three) = zoo_three_abs 0`,
and `refuteRegistrationCleanCheckScript.sml` asserts zero exported
residue — the template for any M5 registration-API hygiene test
(Frac, DB harvest).

### 7.4 Wall time

`holrefute-selftest.log` (197 KB, 3,941 lines; raw selftest stdout,
no date/level banner) records a full level-2 run: **909 OK lines**;
per-group MiniSat_JNI timings (:3457-3833 of the log — Manual_Nits
37.66 s and Integer_Nits 30.97 s the largest) plus SAT4J smokes, and
the summary line `Refute MF complete level-2 corpus: 246.48s`
(log:3925).  Whole-executable wall time is not in the log; selftest
comments record ~402.8 s full / 270.76 s corpus (selftest.sml:
12035-12037).  M5 additions must respect M4-D11's ~10 min re-tiering
threshold against these numbers.

## 8. Build wiring

- **Holmakefile** (119 lines): INCLUDES adds
  `../n-bit ../sort ../real ../coalgebras` + cv_compute(+automation)
  + portableML concurrent (:1-3); explicit `.uo` dep stanzas —
  `selftest.uo` lists every `Refute_ModelFinder_*` +
  `refuteTableZooTheory` (:8-18), `Refute_Util` alias deps (:20-26,
  needed because holdep can't follow `structure Util = Refute_Util`),
  FORL stack (:28-30, note `Refute_Forl.uo: … Refute_PropSat.uo`),
  Mono/Scope/driver ordering + `Refute.uo: Refute_ModelFinder.uo`
  (:32-46).  `selftest.exe` wrapper :48-60; selftest log target +
  golden/transcript prerequisites :62-77; theory_tests driving
  :79-89; `refuteheap` under `ifdef POLY` :101-119 (`REFUTE_DEPS` =
  bossLib wordsLib sortingTheory realTheory cv_transLib cv_stdTheory,
  built from `bin/hol.state` + `refuteTheory` — keeps the heap
  cv-in-but-refuteTheory-cv-free split).
- **A new M5 module** (`Refute_Narrow.sml`): add to the
  `selftest.uo` list, any `Util`-alias stanza, and the ordering
  stanzas of whatever opens it; register from
  `Refute_QC.register_backends` or its own load-time hook referenced
  in `Refute.sml:25-30`.  **A `rat` ancestor for Frac**: extend
  INCLUDES (`../rat`), `REFUTE_DEPS`, the `Ancestors` line of
  `refuteScript.sml:3`, and the pinned-ancestry selftest
  (`cv_ancestry_is_separate`, selftest.sml:118-130); cv translations
  of any new executable constants go in `refute_cvScript.sml`
  (ancestry split is a hard constraint).
- **Tree entry**: `src/parallel_builds/core/Holmakefile:26-29` —
  `ifdef POLY … INCLUDES += ../../HolRefute`; sequence
  `more-theories`; nothing else in the tree INCLUDEs HolRefute, so
  the tree-level check remains `bin/build -F` (per directory
  CLAUDE.md the `upto-parallel` pass never reaches this directory).
- **Theory content at the tip** (`refuteScript.sml`, 159 lines):
  `Theory refute`, `Ancestors real sorting words`, `Libs EnumType`
  (:1-5); rf1..rf6 (:7-17); the three theorem sets (:19-21); PRNG
  defs (:26-40); `unknown`/`is_unknown`/`safe_The` equation-free
  constants (:46-48); `card'_def` (:50-56); set members —
  `Eps_psimp`, `one_case_unfold`, `num_case_unfold`, **`RTC_unfold`,
  `RC_unfold`** (star trick), `list_size_simp`, and the M4-D5
  Suc-free binarize restatements `num_pre_simp`/`list_length_simp`/
  `list_take_simp`/`list_drop_simp` (:58-128); M4 datatypes/types —
  `funbox`, `pairbox`, `unsigned_bit`/`signed_bit`,
  `bisim_iterator` + `bisim`/`bisim_iterator_max`/`bisim_suc`/
  `bisim_zero`/`Quot` constants, `bitword` (:130-159).  PLAN §3.4's
  Frac machinery and the `wf'`/`card'`-beyond ersatz family
  (`sum'`, `fold_graph'`, `wfrec'`) remain absent — the ersatz table
  has exactly one row (§3.5).  `refuteTableZooScript.sml` grew to 850
  lines with the M4 (co)inductive/typedef/quotient fixtures and the
  Hotel port (`zoo_hotel_reach` :805, `zoo_hotel_pinned` :846);
  ancestors now `refute ltree itreeTau fixedPoint` (:1-5).
- **Docs**: `Manual/Description/Refute.smd` does not exist; README
  (169 lines) is the only documentation — its "Known limitations"
  section (:157-169) is the authoritative M5-deferral list (with the
  inv/O staleness noted in §4).

## 9. TODO/deferred comment inventory

Grep over all `src/HolRefute/*.sml`/`.sig` (excluding selftest) for
TODO/XXX/FIXME/M5/defer/later/"not implemented"/"unsupported until":

- **No TODO, XXX, or M5 markers exist anywhere.**  The M3-era
  "unsupported until M4" strings are all gone.
- Ported upstream FIXMEs (bug-for-bug, keep):
  `Refute_ModelFinder_Peephole.sml:114` ("FIXME: needed?" on
  `initial_pool`); `Refute_ModelFinder_Scope.sml:564-565`
  ("looks wrong; other types than just functions might be
  abstract"); `Refute_ModelFinder_Scope.sml:611` (fun/pair card-row
  repair "bug-for-bug"); `Refute_ModelFinder_Preproc.sml:1831`
  ("why ~1? … mirrors Nitpick's axiom-side" skolem depth);
  `Refute_ModelFinder_Preproc.sml:2419-2420` ("Upstream leaves
  automatic needed-value inference as a FIXME.  NONE therefore
  deliberately enables no needed-value reasoning");
  `Refute_ModelFinder_Nut.sml:720` ("Ported bug-for-bug from
  Nitpick").
- Deliberate-dead scaffolding comments (the §3.4 frac family):
  Nut :1129-1134, 1154-1155 ("M4-only frac path; unreachable…",
  "retained for M4 API stability"); Kodkod :2262-2263; Peephole
  :118-119, 134-135 ("retained for index/API stability").  These
  comments still say "M4-only"/"M3 closure proof" although M4 has
  shipped — they now effectively mean "M5 frac work".
- The deferral list itself lives in prose, not code markers:
  README:157-169 (unregistered-typedef degradation, `rat`
  unregistered, and the "intentionally not in M4" list — native
  narrowing, predicate-mode smart generators, `find_unused_assms`,
  `lbtree`/`path`, quotient/typedef DB harvest, `merge_type_vars`,
  fraction/`rat`, and the stale inv/O mono line).

---

## 10. Summary of PLAN.md assumptions falsified at this tip

1. **"Config fields exist; unimplemented values raise" (M3-D3) is
   over**: `validate_mf_config` has only range checks (§2.2); every
   M4 mf field is live with Isabelle defaults.
2. **The plan IR has six constructors** (`Prune` added), and
   M2-D1's "strategy-as-data" is a closed two-arm datatype + two
   backends, not a strategy registry (§1.1, §1.3).
3. **The substrate seam is ground-candidate by construction** — the
   narrowing strategy cannot ride the existing `compiled_test`
   contract without a partial-value carrier (§1.4).
4. **`inv`/`O` are already promoted** (nut/kodkod/mono); the M5
   bullet reduces to coverage + README fix (§4).
5. **`depth`, `use_subtype`, `allow_function_inversion` are dead qc
   fields** — reserved knobs waiting for M5 consumers (§2.1).
6. **Literal lambdas over non-enumerable types are QC-gated** as
   "unexpanded binder" (live-probe verified) — a preprocessing gap
   adjacent to, and arguably bigger than, the recorded bounded-num
   deferral (§6).
7. **All four registration APIs are public** in `Refute.sig`
   (codatatype/quotient/typedef/ersatz) — M5's harvest work builds on
   finished plumbing; only `register_frac` and the term-postprocessor
   registry are missing (§3).
8. **`try_refute` and `find_unused_assms` do not exist**; weights
   today order sequential execution and break certainty ties only
   (§5.2), and per-backend certainty ceilings (new since M3) are the
   mechanism any new backend must feed (§2.4).
