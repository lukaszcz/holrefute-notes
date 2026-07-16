# M1 implementation state — ground truth for M2 planning

Date: 2026-07-16.  Sources: full reads of every file in
`src/HolRefute/` plus `ParList.{sig,sml}`, cross-checked against
`.agent-files/PLAN_M1.md` (§4, §6.1–6.8) and
`.agent-files/tasks_m1/PROGRESS.md` (all 14 tasks done, M1 complete;
PROGRESS.md:1-22).  All paths below are relative to the repo root
`/home/lukasz/dev/HOL/worktrees/nitpick/`; all line numbers were read
directly.

Git tip at time of writing: `e5d70250a HolRefute: fix literal
executability; data-drive quotient names` (branch `nitpick`, clean).

---

## 1. The substrate seam as implemented (Refute_QC.sml)

None of `Refute_Core.sml`, `Refute_Gen.sml`, `Refute_QC.sml`,
`Refute_Cert.sml` has a `.sig` file — they are unconstrained
structures.  Only the facade has an opaque signature
(`Refute.sig`; ascription `:>` at src/HolRefute/Refute.sml:1).

### 1.1 Plan IR

src/HolRefute/Refute_QC.sml:5-11:

```sml
datatype plan =
    Test of term
  | Gen of term * plan
  | Bind of term * term * plan option * plan
  | Split of term * (term * term list * plan) list
  | Guard of term * plan
  | Prune
```

Payloads:
- `Test tm` — the (env-open) conclusion term.
- `Gen (variable, k)` — `variable` is a HOL free variable (`Term.mk_var`),
  `k` the continuation.
- `Bind (variable, expression, fallback, k)` — fallback is
  `SOME (guarded_gen v k)` iff the variable's type has a genspec
  (Refute_QC.sml:107-116, using `genspec_available`, :22-24).
- `Split (scrutinee, branches)` — each branch is
  `(constructor, fresh vars, k)`.  The compiler only ever emits a
  **single-branch** Split (Refute_QC.sml:134-135); the interpreter
  supports multi-branch (:366-389).  Unlisted constructors prune with
  `match_failures++` (:375-381).
- `Prune` is **never constructed by the compiler** — it appears only in
  the datatype (:11), `pp_plan` (:188), `traverse` (:334) and
  `plan_has_gen` (:644).  Dead constructor kept for IR completeness.

Abstract-generator predicates are compiled in as
`Gen (v, Guard (P v, k))` by `guarded_gen` (Refute_QC.sml:26-31,
consulting `Refute_Gen.predicate_of`).

Plan compilation (`compile_plan : Refute_Core.config -> term -> plan`,
Refute_QC.sml:84-156) is the Isabelle `mk_smart_test_term'` port
(spec comment :63-83).  It splits the goal by `strip_imp` (:86), and
honours `#smart_quantifier (#qc config)` (:152-155, naive plan
`gen_all frees (Test goal)` when false) and
`#optimise_equality (#qc config)` (:138-149, tries `l = r` then
`r = l`).  A pretty-printer `pp_plan` exists (:158-191).

### 1.2 Candidate / verdict / run_result / compiled_test / substrate

src/HolRefute/Refute_QC.sml:193-211:

```sml
type candidate = {env : (term * term) list, genuine : bool}   (* :193 *)
datatype verdict = Continue | Found of candidate              (* :195 *)

datatype run_result =                                          (* :197-200 *)
    CexFound of candidate
  | Exhausted of {complete : bool}
  | GaveUp of string

type compiled_test =                                           (* :202-207 *)
  { run : {genuine_only : bool,
           card : int,
           size : int,
           ignored : candidate list} -> run_result,
    last_stats : (string * int) list ref }

type substrate =                                               (* :209-211 *)
  { name : string,
    compile : Refute_Core.config -> plan list -> compiled_test }
```

`env` maps generated HOL variables to ground HOL terms, innermost
binding first (bindings are consed on: :358, :384, :410, :727).

### 1.3 Compute substrate registration and selection

- `compute_compile : Refute_Core.config -> plan list -> compiled_test`
  (Refute_QC.sml:400-433).  `run` picks the plan by
  `List.nth (plans, card - 1)` (:405) and calls the shared interpreter
  `traverse` with an exhaustive `gen` callback (:406-424).
- `val compute_substrate : substrate = {name = "compute", compile =
  compute_compile}` (:435-437).
- `val substrates : substrate list ref = ref [compute_substrate]`
  (:439) — **a registry that nothing consults**.  Selection is
  hard-coded:

  ```sml
  fun selected_substrate Refute_Core.Auto = SOME compute_substrate  (* :441 *)
    | selected_substrate Refute_Core.Compute = SOME compute_substrate
    | selected_substrate _ = NONE                                    (* :443 *)
  ```

  `Cv`/`NativeSML` therefore make the exhaustive backend return
  `Unknown ["requested substrate is unavailable"]`
  (Refute_QC.sml:653-655).  The only reader of `!substrates` is the
  selftest (selftest.sml:537-544).

### 1.4 The shared interpreter and how strategies drive Gen

`traverse gen genuine_only ignored plan` (Refute_QC.sml:318-398) is
the single interpreter both strategies use (comment :318-321).  It
allocates three refs per run — `complete`, `match_failures`, `tests`
(:324-326) — and returns
`{result : verdict, complete : bool, stats : (string*int) list}` with
`stats = [("tests", n), ("match_failures", m)]` (:394-397).

Node semantics (`visit env genuine node`, :332-391):
- `Test` — `tests++`; EVAL to boolean; `IsFalse` yields a candidate iff
  `genuine orelse not genuine_only`; `IsStuck` sets
  `complete := false` and yields a `genuine = false` candidate unless
  `genuine_only` (:335-346).
- `Guard` — `IsFalse` prunes; `IsStuck` sets `complete := false` and
  continues with `genuine := false` unless `genuine_only` (:347-354).
- `Bind` — stuck RHS sets `complete := false` and runs the fallback
  with `genuine := false` (pruned under `genuine_only` or `fallback =
  NONE`) (:355-365).
- `Split` — evaluates the scrutinee; a value that is not a
  fully-applied constructor, or a constructor with no matching branch,
  or a stuck evaluation, all set `complete := false` and
  `match_failures++` (:366-389).
- `Gen (v, k)` — delegated: `gen visit complete env genuine v k`
  (:390-391).  The callback signature is
  `gen : ((term*term) list -> bool -> plan -> verdict)  (* visit *)
       -> bool ref                                      (* complete *)
       -> (term*term) list -> bool -> term -> plan -> verdict`.

**Exhaustive gen** (inside `compute_compile`, :406-421): for the
variable's type, `Refute_Gen.enumerate ty` returning `SOME values`
iterates the complete list (check_all — completeness preserved);
`NONE` sets `complete := false` and falls back to size-bounded
CPS enumeration `exhaustive_values (Refute_Gen.spec_of ty) size`
(:412-421).

**Random gen** (inside `random_compile`, Refute_QC.sml:716-741): draws
one value via `random_term (Term.type_of variable) size rng` and
recurses once (:722-728); each `run` call is one draw.
`random_compile` is **not** a `substrate` — its type is
`plan list -> Random.generator -> compiled_test` (no config
argument), and `random_run` never consults `selected_substrate`
(:743-801).  See §6 deviations.

Candidate filtering against the ignore-set happens inside `traverse`
via `ignored_candidate` / `same_env` (aconv on env lists,
Refute_QC.sml:213-221, applied at :328-330).

### 1.5 The (card, size) schedule and the driver loops

`schedule : instance list -> int -> (int * int) list`
(Refute_QC.sml:445-460): if any instance has `size_matters` (set by
preprocessing when some free variable's type is not enumerable,
Refute_Core.sml:549-552), the schedule is all `(card, size ∈ 1..size)`
pairs sorted by `card + size` then `card` (:449-457); otherwise each
card once at the nominal size (:459).

`exhaustive_run` (Refute_QC.sml:646-710):
1. compiles one plan per instance (:649-651),
2. resolves the substrate (:653), compiles once
   (`#compile substrate config plans`, :658),
3. iterates the schedule; per entry calls
   `#run compiled {genuine_only, card, size, ignored}` (:670-676),
   timing each entry (`elapsed_msec`, :462-464),
4. outcome folding: any incomplete entry or `GaveUp` clears the
   `complete` flag (:678-681; **the GaveUp reason string is
   discarded**); all entries complete ⇒ `NoCounterexample`, else
   `Unknown ["search space not exhausted"]` (:705-708),
5. stops when `length counterexamples >= Int.max (1,
   #max_counterexamples config)` (:696-703).

`random_run` (Refute_QC.sml:743-801) mirrors this but: seeds the rng
from `#seed (#qc config)` or the session generator (:749-752), runs
`Int.max (0, #iterations (#qc config))` draws per schedule entry
(:781-794), initializes `complete` as "no plan contains a Gen node"
(`plan_has_gen`, :633-644, used at :755-756), and reports
`Unknown ["random search exhausted"]` when incomplete (:800).

### 1.6 genuine_only / match_failures / stats flow

- `genuine_only` originates in `#genuine_only config`
  (Refute_Core.sml:65), is passed into every `#run` call
  (Refute_QC.sml:670-675, :764-767, seeded at :701, :786), consumed
  inside `traverse` (prunes stuck paths), and is flipped to `true` on
  retry after a reported potential (record_candidate, :505-509).
- `match_failures`/`tests` are counted in `traverse` (:325-326,
  :336, :372, :380, :388) and surfaced only through the
  `last_stats` ref of `compiled_test`, written after every run
  (:425, :731).
- Backend drivers assemble the final `stats` field of a
  counterexample as `!last_stats @ [("discarded", d)]? @
  [("size", s), ("card", c), ("msec", ms)]` — exhaustive
  (:665-669); random has **no msec** (:760-763).  `discarded` counts
  certification `Discarded` results (:500-501).
  `Refute_Core.format_stats` pretty-prints known keys and falls back
  to `key value` for others (Refute_Core.sml:710-736).

---

## 2. genspec and generator services (Refute_Gen.sml)

### 2.1 Datatypes

src/HolRefute/Refute_Gen.sml:5-26:

```sml
val enum_cap = 256                                             (* :5 *)
datatype numkind = Num | Int | Char | Word of int              (* :7 *)
type rng = Random.generator                                    (* :9 *)
type custom_gen =                                              (* :11-13 *)
  { enumerate : (int -> term list) option,
    random : (int -> rng -> term) option }
datatype genspec =                                             (* :15-24 *)
    GenDatatype of
      { constrs : (term * hol_type list) list,
        recursive : bool list list,
        min_size : int list list,
        family : hol_type list }
  | GenEnum of term list
  | GenNum of numkind
  | GenFun of hol_type * hol_type
  | GenCustom of custom_gen
exception NoGenerator of hol_type * string                     (* :26 *)
```

### 2.2 spec_of derivation and caches

`spec_of : hol_type -> genspec` (Refute_Gen.sml:193-325).  Lookup
order: user registry (`generator_of`, :194-195) → abstract registry
(:197-198) → cache (:200-201) → derivation.  Derivation: numeric kinds
(num/int/char/word, :86-90, :308-309) → function types (:311-312) →
`TypeBase.fetch` datatypes (:314-315, `datatype_spec` :270-305 with
family/floor fixpoint :204-268) → quotient types raise
`NoGenerator (ty, "quotient type; register a generator")`
(:317-319; quotient detection via the `"quotient"` ThmSetData set
:92-114 plus `named_quotient_types = ["real", "rat"]` :119) →
otherwise `NoGenerator (ty, "no TypeBase information; register a
generator")` (:190-191, :321).  All-nullary datatypes collapse to
`GenEnum` (:297-298).  Recursion under a function arrow is rejected
with the Isabelle message (:277-286).

Three memo caches keyed by `Type.compare`:
`spec_cache`, `cardinality_cache`, `enumerate_cache`
(Refute_Gen.sml:28-35), all flushed by `invalidate_cache` which is
registered as a theory hook `"Refute_Gen.spec_of"`
(:55-61) and also called on generator registration (:74, :392).

### 2.3 Registries

- `user_generators : (hol_type * custom_gen) list ref` (:37);
  `register_generator` rejects `{NONE, NONE}` and replaces per type
  (:67-74).
- `abstract_specs` / `abstract_predicates` (:38-39);
  `abstract_generator {ty, constructors, pred}` (:329-395) fabricates
  a single-family `GenDatatype` over pseudo-constructors (validation
  :331-356), stores the optional predicate (consumed by the plan
  compiler through `predicate_of`, :65).

### 2.4 Services

- `cardinality : hol_type -> int option` (Refute_Gen.sml:439-479),
  capped arithmetic via `cap_product`/`cap_sum`/`cap_power`
  (:397-429); `GenCustom` and recursive constructors ⇒ `NONE`.
- `enumerate : hol_type -> term list option` (:496-566) — complete
  value lists (guarded by `cardinality`, :557-559): enum constants,
  256 chars, `2^w` words, datatype products (`term_products`,
  :487-494), function graphs as `UPDATE` chains over a `λx. hd range`
  base (:530-543).  `GenNum Num/Int` and `GenCustom` ⇒ `NONE`.
- `own_floor` (min over constructors of max over args of `min_size`)
  used as the random budget floor (:185-188).
- `int_power` (:431-437) — used by QC for word ranges.

### 2.5 How strategies interpret genspec

Exhaustive (Refute_QC.sml:237-316): `exhaustive_values spec size k`
CPS-enumerates — `GenEnum` full list; `GenNum` via `numeric_terms`
(:237-249: Num `0..size`; Int `−size..size`; **Char always all 256
regardless of size**; Word `0..min(size, 2^w−1)`); `GenCustom` with
`enumerate = SOME e` uses `e size`, with only `random` **silently
yields nothing** (`Continue`, :303); `GenDatatype` yields nothing at
`size ≤ 0`, else per constructor enumerates all args at `size − 1`
(:304-314); `GenFun` first tries the complete graph list, else
constant functions then up to `size` UPDATE layers
(`exhaustive_function`, :259-287).

Random (Refute_QC.sml:512-631): two-parameter scheme
`random_value spec {budget, size} rng` (:582-629).  Constructor
weights (:596-607): non-recursive `1`; recursive whose recursive args
all have floor 0 → `budget`; recursive needing depth `k > 0` →
`budget` if `budget > k` else `0` (the `beyond` semantics).  Recursive
args recurse at `budget − 1`, non-recursive args restart at
`random_entry` which re-floors the budget at
`Refute_Gen.own_floor spec` (:527-533, :535-547).  `GenNum` uniform
(:516-525); `GenCustom` without `random` **raises
`Fail "Refute_QC.random_value: no random generator"`** (:591-592),
converted to `GaveUp` by random_compile's handler (:737-738);
`GenFun` generates an eager UPDATE-chain graph — enumerable domain
uses the full point list, else `size` random points (:551-580).
check_all in the random strategy exists only inside `random_function`
(:565-567); random `Gen` nodes never enumerate.

---

## 3. Preprocessing → `plan list` (Refute_Core.sml + Refute_QC.sml)

`preprocess : config -> problem -> preprocess_result`
(Refute_Core.sml:554-602), where
`problem = {goal, assumptions, evals}` (:34-37) and

```sml
datatype preprocess_result =            (* Refute_Core.sml:380-382 *)
    Preprocessed of instance list
  | NotExecutable of string list

type instance =                          (* Refute_Core.sml:74-79 *)
  { goal : term,          (* transformed, monomorphized, quantifier-free *)
    original : term,      (* asms ⇒ goal, monomorphized, NOT normalized *)
    evals : term list,
    card : int,           (* 1-based index into the instance list *)
    size_matters : bool }
```

Pipeline (:554-602): build `asms ⇒ goal` honouring `no_assms`
(:556-558) → strip outer ∀ (:559) → rewrite with `NOT_EXISTS_THM`,
`NOT_FORALL_THM`, `AND_IMP_INTRO`, `FUN_EQ_THM`, `PULL_EXISTS`,
`PULL_FORALL` (`normalize`, :388-399) → re-strip ∀ (:560) → expand
remaining ∀/∃ over enumerable types into conjunctions/disjunctions
(`expand_quantifiers`, :401-446) → monomorphize: every type variable
in goal+evals mapped to the **same** replacement per instance —
`rf1..rf(clamp(1..6, finite_type_size))` when `finite_types`, else the
`default_type` list (:531-536, :563-588; no tyvars ⇒ single instance
instantiated at `:bool`, card 1, :581-583) → per instance, equation
conclusions add both sides as eval terms
(`add_equation_eval_terms`, :538-547) → executability gate:
`has_unexpanded_binder` (:448-467, includes SELECT and abstractions
over non-enumerable types) and `nonexecutable_constants` (every
constant must be a TypeBase constructor or have a nonempty transform
list in `!computeLib.the_compset`; literals exempted, :469-518)
⇒ `NotExecutable ["not executable: …"]` (:595-601).

**Plan terms carry monomorphized HOL terms with free variables** —
`Term.inst theta` is applied to goal/original/evals in
`make_instance` (Refute_Core.sml:566-580); variables are only
instantiated to values at interpretation time via `env`.

What the substrate `compile` receives: `config` and `plan list`, one
plan per instance in card order — the plans are compiled **inside the
backend run functions**, not during preprocessing
(exhaustive: Refute_QC.sml:649-651; random: :746-748), then passed to
`#compile substrate config plans` (:658) / `random_compile plans rng`
(:753).  The substrate never sees `instance` records; `card` indexes
the plan list at run time (:405, :721).

Backends receive `instance list` (not `problem`):
`type backend = {name, weight, configured : unit -> bool,
run : config -> instance list -> outcome}` (Refute_Core.sml:81-85).
Preprocessing happens once in `refute_problem` before backend
dispatch (:861-863), so all racing backends share instances.

---

## 4. Config as implemented (Refute_Core.sml)

```sml
datatype substrate_choice = Auto | Compute | Cv | NativeSML   (* :45 *)

type qc_config =                                               (* :47-59 *)
  { size : int, iterations : int, depth : int,
    finite_types : bool, finite_type_size : int,
    default_type : hol_type list,
    substrate : substrate_choice,
    allow_function_inversion : bool, use_subtype : bool,
    seed : int option, smart_quantifier : bool,
    optimise_equality : bool }

type config =                                                  (* :61-72 *)
  { timeout : real, backends : string list option,
    sequential : bool, genuine_only : bool, abort_potential : bool,
    no_assms : bool, evals : term list, expect : expectation,
    max_counterexamples : int, tag : string, qc : qc_config }
```

Defaults: `default_qc_config` (:87-99 — size 10, iterations 100,
depth 10, finite_types true, finite_type_size 3, default_type
`[:num]`, substrate `Auto`, seed NONE, smart_quantifier true,
optimise_equality true); `default_config` (:101-112 — timeout 30.0,
max_counterexamples 1); mutable global `the_config` (:114).

Updaters: hand-written per-field records — top-level `upd_timeout` …
`upd_tag`, `upd_qc` (:134-262) and flattened qc updaters via `map_qc`
(:116-132): `upd_size` … `upd_optimise_equality` (:264-378), incl.
`upd_substrate` (:322-330) and `upd_seed` (:351-359).  All re-exported
verbatim through `Refute.sig`:48-70 / `Refute.sml`:58-81, and
`substrate_choice` is re-exported as a public datatype
(Refute.sig:22, Refute.sml:11).  `show_config` prints every field
(:625-667, substrate via `substrate_to_string`, :616-619).

Seed policy: `#seed = SOME s` ⇒ fresh
`Random.newgenseed (Real.fromInt s)` per random run (reproducible;
Refute_QC.sml:749-751); `NONE` ⇒ the module-level
`session_rng = ref (Random.newgenseed 42.0)` (:512, used at :752) —
a stateful generator shared across calls in a session (the ref itself
is never reassigned; the generator mutates internally).  The
exhaustive backend uses no randomness.

**Reserved/unread fields**: `depth`, `allow_function_inversion`, and
`use_subtype` are written by updaters and printed by `show_config` but
read nowhere in Refute_QC/Gen/Cert (verified by grep; only
`#iterations` beyond the obvious ones appears, Refute_QC.sml:793).
`timeout` is enforced per backend by `Timeout.apply` in
`run_backend` (Refute_Core.sml:809-826); `timeout ≤ 0.0` becomes a
zero-length timeout (:812-814).

---

## 5. Certification interface (Refute_Cert.sml)

```sml
datatype result =                                (* Refute_Cert.sml:4-7 *)
    Certified of Refute_Core.counterexample
  | Potential of Refute_Core.counterexample
  | Discarded

val certify : {original : term, evals : term list,
               env : (term * term) list,
               cex : Refute_Core.counterexample} -> result   (* :60-94 *)
```

`certify` closes over **all** free variables of `original` (bound-∀
prefix first, then remaining frees; `closure_of`, :41-49),
instantiates `body` with the full env (`instantiate` = `Term.subst`,
:9-11), EVALs it (`eval = computeLib.CBV_CONV (!computeLib.the_compset)`,
:15): RHS `T` ⇒ `Discarded` (:74); non-`F` / stuck ⇒
`Potential` with reason `"evaluation stuck on: <head const>"`
(`head_name`, :17-34; :66-70, :75-78); RHS `F` ⇒ forward proof
`EQF_ELIM` → `ASSUME closure` → `SPECL witnesses` → `MP ∘ NOT_ELIM` →
`NOT_INTRO ∘ DISCH` yielding `⊢ ¬(∀…body)` (:80-88), eval terms
computed (stuck ones render as a `?` variable, `eval_term`, :36-39,
:89), result `Certified` with `certainty = Genuine`, `cert = SOME thm`
(:91-92).  No oracle path anywhere.

The module also exports the EVAL primitives that Refute_QC reuses via
`open Refute_Cert` (Refute_QC.sml:3): `instantiate` (:9), `rhs_of`
(:13), `eval` (:15) — these are what `eval_rhs`/`eval_boolean` in the
interpreter call (Refute_QC.sml:223-235).

**What substrates return as candidates**: `CexFound {env, genuine}`
with `env` = HOL variable ↦ ground HOL term.  The shared driver
`record_candidate` (Refute_QC.sml:471-510) then:
- filters env to the free variables of `#goal instance` for the
  printable `bindings` (:481-485, reversed to goal order :491),
- builds an initial `counterexample` with
  `certainty = Potential []` (genuine) or
  `Potential ["evaluation stuck during testing"]` (:487-492),
- calls `Refute_Cert.certify {original = #original instance, evals =
  #evals instance, env, cex}` (:495-497),
- `Certified` ⇒ record; `Discarded` ⇒ `discarded++` and retry with the
  candidate added to the ignore-set (:500-501); `Potential` ⇒ under
  `abort_potential ∧ ¬genuine_only` record it, under `genuine_only`
  retry silently, otherwise report it (trace ≥ 1) and retry with
  `genuine_only := true` (:502-509).
A `genuine = false` candidate that certifies is thereby upgraded to
`Genuine` (plan §6.9 parity; exercised by selftest.sml:1098-1110,
1170-1178).

---

## 6. Deviations from PLAN_M1.md §6.5–6.7 (and neighbours)

1. **`substrate` lost the `applicable` field.**  Plan
   (PLAN_M1.md:509-513) specifies
   `applicable : problem * plan list -> bool`; implemented record has
   only `{name, compile}` (Refute_QC.sml:209-211).  The executability
   check moved wholesale into `Refute_Core.preprocess`
   (Refute_Core.sml:589-601) and is substrate-independent — M2's
   "Auto" selection has no per-substrate applicability hook to build
   on yet.
2. **`compiled_test` grew two members.**  Plan (PLAN_M1.md:502-503)
   has `run : {genuine_only, card, size} -> run_result`; implemented
   `run` also takes `ignored : candidate list` and the record carries
   `last_stats : (string * int) list ref` (Refute_QC.sml:202-207).
   Both are load-bearing: `ignored` implements the certify/retry loop,
   `last_stats` is the only stats channel out of a substrate.
3. **Retry semantics differ.**  Plan (PLAN_M1.md:417-423) says
   "continue the same search … **from the current position**".
   Implementation restarts the search from scratch with an ignore-set
   of previously found candidates (Refute_QC.sml:220-221, :328-330,
   :493, retry continuations :690-691, :778).  Observationally similar
   but O(candidates × search) and the ignore-set comparison is a
   linear aconv scan per candidate.
4. **The random strategy bypasses the substrate seam entirely.**
   `random_run` never calls `selected_substrate`; `random_compile`
   has type `plan list -> Random.generator -> compiled_test` — not a
   `substrate` (no config, extra rng) (Refute_QC.sml:716-753).
   Consequence: with `substrate = Cv/NativeSML` the exhaustive backend
   degrades to `Unknown` but random silently keeps running on the
   EVAL interpreter.  The plan's framing "strategies … differ only in
   how Gen nodes are driven" (PLAN_M1.md:440-441) is true of
   `traverse`, but the *seam* as frozen couples substrate = one
   strategy: `compute_compile` hard-codes the exhaustive `gen`
   callback (:406-421).  This is the central M2 design issue: in M2
   the substrate axis (EVAL / cv / native) must become orthogonal to
   the strategy axis (exhaustive / random).
5. **`substrates` registry is vestigial.**  It exists (:439) but
   `selected_substrate` pattern-matches the `substrate_choice`
   directly (:441-443).  There is no `register_substrate` function.
   M2 must either make the registry real (name-keyed, Auto scans it)
   or delete it.
6. **`backend.run` takes `instance list`, not `problem`.**  Plan §6.1
   (PLAN_M1.md:180-183) had `run : config -> problem -> outcome`; the
   implementation hoists preprocessing/monomorphization out of the
   backends into `refute_problem` (Refute_Core.sml:81-85, :861-875)
   and introduces the `instance` type (:74-79) which the plan did not
   name.  Plan compilation stayed *inside* each backend run
   (Refute_QC.sml:649-651, :746-748), so every backend recompiles the
   plans.
7. **`GaveUp` reasons are dropped.**  Both drivers map
   `GaveUp reason` to `complete := false` and discard the string
   (Refute_QC.sml:681, :770); the plan's `GaveUp of string` payload
   (PLAN_M1.md:507) never reaches the user.  Related asymmetry:
   `Refute_Gen.NoGenerator` inside a random run is caught locally and
   turned into `GaveUp` (:737-738), but inside an exhaustive run it
   propagates out to `run_backend`'s handler and becomes a top-level
   `Unknown ["exhaustive: no generator for …"]`
   (Refute_Core.sml:819-820).
8. **Exhaustive size loop is schedule-driven, not unconditional.**
   Plan §6.7 (PLAN_M1.md:464-465) says "Size loop: size = 1 ..
   qc.size"; implemented `schedule` only iterates sizes when some
   instance has `size_matters` (Refute_QC.sml:445-460) — consistent
   with plan §6.8's (card, size) schedule (PLAN_M1.md:547-553), which
   wins.
9. **Random function generation is eager** — acknowledged in the plan
   itself as a deviation to be revisited "with the native substrate in
   M2" (PLAN_M1.md:487-492); implementation at Refute_QC.sml:551-580.
10. **Char exhaustive enumeration ignores size** (all 256,
    Refute_QC.sml:243-245); the plan only fixed random char
    behaviour (PLAN_M1.md:480).  `GenCustom` with only a `random`
    field silently contributes nothing to exhaustive search
    (Refute_QC.sml:303) rather than erroring.
11. **`Prune` and multi-branch `Split` are dead IR territory** —
    supported by the interpreter, never emitted by the compiler
    (§1.1 above).  Plan §6.5 anticipated both.
12. **Stats keys**: plan §6.1 lists `tests, match_failures, size,
    card, msec` (PLAN_M1.md:170-171); implementation adds
    `discarded` (Refute_QC.sml:666-668) and omits `msec` for random.

---

## 7. M2 insertion points and the Refute_QC split

PLAN_M1 §4 (PLAN_M1.md:123-127) promises: M2 splits the substrate
interface into `Refute_Eval.sig` + per-substrate files "without
changing the types".  Assessment of that split against the actual
code:

**Types that must move to the shared interface module**: `plan`
(:5-11), `candidate` (:193), `verdict` (:195 — needed because the
`gen` callback traffics in it), `run_result` (:197-200),
`compiled_test` (:202-207), `substrate` (:209-211).  Note `substrate`
references `Refute_Core.config`, and `plan`/`candidate` are pure
`Term.term` — no obstacle.  Since Refute_QC has no signature file,
"without changing the types" is achievable but the *record shapes*
have drifted from the plan (deviation 2), so M2's `Refute_Eval.sig`
must freeze the implemented shapes, not the planned ones.

**Every Refute_QC-internal helper the compute substrate
(`compute_compile`) transitively depends on**:

| helper | lines | depends on |
|---|---|---|
| `traverse` | 322-398 | `eval_boolean`, `eval_rhs`, `ignored_candidate`, `fully_applied_constructor`, `verdict`, `candidate` |
| `eval_rhs` / `eval_boolean` | 223-235 | `Refute_Cert.{instantiate, eval, rhs_of}` (via `open Refute_Cert`, :3) |
| `ignored_candidate` / `same_env` | 213-221 | — |
| `fully_applied_constructor` | 37-46 | `TypeBase.is_constructor` |
| `exhaustive_values` | 289-316 | `numeric_terms`, `enum_args`, `exhaustive_function`, `Refute_Gen.{spec_of, enumerate, enum_cap}` |
| `numeric_terms` | 237-249 | `Refute_Gen.{numkind, enum_cap, int_power}`, num/int/string/words syntax |
| `enum_args` | 251-257 | mutual with `exhaustive_values` |
| `exhaustive_function` | 259-287 | `Refute_Gen.{enumerate, spec_of}`, `combinSyntax.mk_update` |

Also shared by both strategies but substrate-independent (should stay
in the driver layer, wherever it lands): `schedule` (:445-460),
`elapsed_msec` (:462-464), `record_candidate` (:471-510),
`plan_has_gen` (:633-644), `compile_plan` and its helpers (:13-156),
and the random-value family (:512-631, exhaustive-independent).

The split is **mostly clean** — the compute substrate's dependency
surface is exactly the two clusters above (EVAL primitives from
Refute_Cert; genspec enumeration talking only to Refute_Gen's public
functions).  The three structural decisions M2 cannot avoid:

1. **Decouple strategy from substrate.**  `traverse`'s `gen` callback
   is the natural strategy seam, but it presumes term-level
   interpretation (visit gets an env of HOL terms and a `complete`
   ref).  A native-SML or cv substrate will not walk `plan` per
   candidate — it compiles the whole plan once.  So the strategy
   information (enumerate vs draw, seed, iterations) has to enter
   `compile`/`run` as data instead of as an SML closure, or the
   substrate interface stays per-strategy (one `compiled_test` for
   exhaustive, one for random) and `random_compile` gets a config
   argument and substrate status.  Today's `run` input
   (`genuine_only/card/size/ignored`) carries no strategy parameters —
   iterations and rng live outside (:749-753, :781-794).
2. **Candidate marshalling.**  `run_result` speaks HOL terms.  Fast
   substrates must map native values back to HOL terms (to feed
   `record_candidate` → `certify`) only for the rare hit — that
   boundary is already right, since `ignored`/`env` only matter on
   candidate paths, but `ignored : candidate list` (HOL term envs)
   must be translatable *into* the substrate for the retry loop, or
   the retry loop must move to a "skip n-th hit" protocol.
3. **Auto selection.**  With `applicable` dropped (deviation 1) and
   `substrates` unread (deviation 5), Auto = Compute is hard-coded
   (:441-443).  M2's Auto needs a real registry plus per-substrate
   applicability/cost signals; the natural inputs (instances, plans,
   genspecs used) are all available at the `exhaustive_run` call site
   (:646-658).

Consumers to keep green: selftest reaches into internals —
`!substrates` (selftest.sml:537-544), direct `compute_compile` +
`#run`/`last_stats` use (:596-606), `compile_plan`/`pp_plan`
(:507-533), `schedule` (:600-601), plus `Refute_QC.register_backends`
called from Refute.sml:22 (idempotent registration comment,
Refute_QC.sml:807-816).

Build seam: Holmakefile `INCLUDES` = concurrent, n-bit, sort, real
(Holmakefile:1); Poly heap `refuteheap` built from `boss/bossLib
n-bit/wordsLib sort/sortingTheory real/realTheory` (:26-37).  A
cv_compute substrate adds `src/cv_compute` (and its theories) to both;
a native-SML substrate may need compiler-interface modules instead.

---

## 8. Performance-relevant facts

- **EVAL granularity: one `Term.subst` over the full env plus one
  `computeLib.CBV_CONV` call per Guard/Bind/Split/Test node per
  candidate path** (`eval_rhs`, Refute_QC.sml:223-225, called at
  :337, :348, :356, :367).  Nothing is shared between sibling
  candidates; no incremental instantiation; the compset is the global
  `!computeLib.the_compset` fetched per call (Refute_Cert.sml:15).
- Certification re-EVALs the full original body once per candidate,
  plus one EVAL per eval term (Refute_Cert.sml:65, :89).
- **Existing memoization**: only Refute_Gen's three type-keyed caches
  (spec/cardinality/enumerate, Refute_Gen.sml:28-35), theory-hook
  invalidated (:55-61).  Commit 914395ccf added these.  No term-level
  or plan-level caching anywhere.
- The retry loop restarts the entire enumeration per
  discarded/potential candidate, filtering via a linear
  aconv ignore-set scan at every Test hit (Refute_QC.sml:220-221,
  :328-330).
- `schedule` recomputes nothing per entry, but `#run` does
  `List.nth (plans, card − 1)` per call (:405, :721) — trivial.
- Exhaustive datatype enumeration re-derives child specs via
  `Refute_Gen.spec_of` inside the hot loop (:311, :269, :273-274) —
  cache hits, but still dictionary lookups per node expansion.
- Timing: per-schedule-entry wall clock in the exhaustive driver only
  (:672-676); whole-backend wall clock via `Timeout.apply`
  (Refute_Core.sml:809-826).

These are exactly the costs M2's fast substrates bypass: the compute
substrate spends its time in `Term.subst` + CBV_CONV per node, which
is the seam-level `run` boundary — nothing outside `compiled_test.run`
is hot.

---

## 9. Everything else an M2 planner should know

- **Trace**: `Feedback.register_trace ("Refute", trace, 4)`, default
  1 (Refute_Core.sml:604-606).  Only level 1 is ever used
  (`Private.say 1` in `report_outcome` :792-793 and `show_config`
  :631).  Levels 2–4 are unclaimed headroom for M2 diagnostics
  (substrate choice reporting, per-entry timing, etc.).
- **The only "M2" marker in the source tree** is the selftest message
  "the M2 substrate seam did not contain exactly the compute
  substrate" (selftest.sml:543).  No TODO/FIXME comments exist in
  src/HolRefute (grep verified).
- **ParList** (src/portableML/poly/concurrent/ParList.{sig,sml}):
  `get_first` sequential (sml:4-13), `get_some` forks one
  Standard_Thread per element, first SOME wins, losers are
  interrupt-killed (sml:28-88); worker exceptions are swallowed to
  NONE (sml:8, :61).  Used for backend racing
  (Refute_Core.sml:870-875).  A fast substrate that itself forks
  threads must coexist with being interrupt-killed by `get_some`.
- **Outcome aggregation**: no winner + some backend said
  `NoCounterexample` ⇒ `NoCounterexample` (Refute_Core.sml:798-802,
  :880); otherwise all Unknown reasons are concatenated per backend
  (:828-838, :881-889).  `expect` checking raises `HOL_ERR` on
  mismatch (:844-853).
- **Backends registered**: `exhaustive` weight 20 (Refute_QC.sml:
  712-714), `random` weight 30 (:803-805); registry ordered by
  (weight, name), re-registration replaces
  (Refute_Core.sml:669-693).  `Refute.quickcheck` pins
  `SOME ["exhaustive", "random"]` (Refute.sml:34-36).
- **Initial certainty of every substrate candidate is `Potential`**
  (never `QuasiGenuine`; that constructor — Refute_Core.sml:17 — is
  currently unused by any producer) until certification upgrades to
  `Genuine` (Refute_QC.sml:487-492, Refute_Cert.sml:91-92).
  `scope` is `NONE` everywhere in M1 (Refute_QC.sml:491).
- **`max_counterexamples` is floored at 1** in both drivers
  (Refute_QC.sml:698-699, :783-785, :790-792).
- **Session rng is deterministic per session** (fixed seed 42.0,
  Refute_QC.sml:512) — "unseeded" runs are reproducible from a fresh
  session, which the M2 conformance suite can rely on.
- **Selftest structure** (selftest.sml, 1239 lines): unit sections for
  every module (:13-457), plan-shape checks (:458-533), substrate/
  exhaustive checks (:535-640), random checks (:642-728), then a
  `HOLSELFTESTLEVEL >= 2`-gated corpus (:732-738, dispatch
  :1057-1072) covering classics, smart quantifiers, default
  quickcheck, polymorphism/card schedule, functions (UPDATE
  witnesses), quantifier expansion, HOL4-specific (records, words,
  real-quotient Unknown), literals, soundness (`ExpectNone`),
  registries, ParList parity (:792-1055); certification/potential
  retry and facade tests run ungated (:1074-1235).  Corpus tests
  requiring `ExpectCex` also insist the cex is certified (tc,
  :759-773).  Late tests **poison the `:num list` generator** with
  adversarial custom generators (:1124-1127, :1164-1168) — anything
  appended after them inherits that.  M2's conformance testing hook:
  the corpus is plain functions over `Refute.refute`, easily
  parameterized by `upd_substrate`.
- **Certification is substrate-independent by construction** — it
  re-EVALs `original` (which never went through
  normalize/expand_quantifiers, only monomorphization;
  Refute_Core.sml:558, :571) with computeLib regardless of which
  substrate produced the candidate.  For cv/native substrates this is
  the soundness firewall, but also means `original` must remain
  EVAL-executable even when testing ran elsewhere — the executability
  gate (§3) currently guarantees this for compute, and M2 must decide
  whether non-EVAL substrates keep that gate (they must, for
  certification) or split "testable" from "certifiable".
