# Refute M2 — Fast substrates: implementation plan

Detailed plan for milestone M2 of `.agent-files/PLAN.md` §4. Researched
against the M1 implementation as actually frozen (full reads of
`src/HolRefute/*` — see `research/m2-m1-implementation-state.md`), the
Isabelle2025-2 snapshots in `.agent-files/source/` (compiled-execution
mechanics — `research/m2-isabelle-qc-codegen.md`), this repository's
extraction/compilation assets (`research/m2-hol4-extraction-assets.md`)
and the cv_compute ecosystem (`research/m2-cv-substrate.md`). Line
references into `src/HolRefute` resolve against git tip `e5d70250a`;
all other citations resolve through the four research reports, which
carry the primary `file:line` evidence. Facts marked **[deviation]**
intentionally differ from Isabelle or from PLAN_M1; each names its
reason.

## 1. Scope

M2 delivers the two fast execution substrates and the machinery that
makes them trustworthy:

- the **substrate seam redesigned** so the substrate axis
  (compute / cv / native) is orthogonal to the strategy axis
  (exhaustive / random), with a real registry and per-substrate
  applicability (fixing the M1 conflation where `random_run` bypasses
  substrate selection entirely);
- a **unified PRNG specification** shared by all substrates (same seed
  ⇒ identical candidate streams — the lever that turns the conformance
  suite into strong differential testing);
- **`Refute_Extract`** — HOL→SML extraction of the executable
  fragment — and the **native SML substrate** (generated datatypes,
  generators, and test loop compiled in-process with
  `PolyML.compiler`); performance target ≥10⁵ tests/sec on list/nat
  properties;
- the **cv substrate**: the test plan compiled to a fuel-bounded HOL
  loop with native generation, translated with `cv_transLib`, executed
  by the kernel's `Thm.compute`, with a full snapshot/revert protocol
  so no runtime definition ever escapes into the user's theory;

**Hard invariant (owner directive, 2026-07-16 — PLAN.md §0.1):**
*"Keeping around extra definitions created by REFUTE_TAC just to
generate counterexamples is ABSOLUTELY NOT ALLOWED. No spurious
definitions may ever enter a theory."* This binds every M2 substrate
on every path (success, exception, interrupt): runtime theory content
is fully reverted or the goal is refused (`Inapplicable`) — never
leaked, whatever the performance cost. See M2-D3 and §9.3 for how the
cv substrate discharges it.
- **`Auto` substrate selection** over the registry, and the
  **substrate conformance suite** (all substrates agree on the corpus,
  candidate-for-candidate where streams are deterministic).

Out of scope (later milestones): everything Kodkod/MF (M3–M4),
narrowing and smart generators (M5), `Manual/Description` chapter
(M5), bounded-num quantifier patterns (M5).

## 2. Owner decisions for M2 (settled 2026-07-16)

| # | Decision | Choice |
|---|----------|--------|
| M2-D1 | Substrate seam | **Strategy-as-data**: one substrate record with `compile : config -> strategy -> plan list -> compile_result`, `datatype strategy = Exhaustive \| Random of {seed, ...}`. Both backends dispatch through the seam (fixes the M1 random bypass); the `substrates` registry becomes real, priority-ordered, consulted by `Auto`. Rejected: per-strategy compile fields (record widens per strategy, phantom partial-support), substrate-per-strategy registration (perpetuates the conflation, duplicates Auto logic). |
| M2-D2 | cv architecture | **Hybrid whole-loop**: the plan IR compiles to a fuel-bounded HOL loop with generation *inside* (per-type generator functions + LCG + the smart-quantifier structure as HOL `let`/`case`/`if`), preserving premise pruning of the generation space; the LCG and generators for a fixed set of common monomorphic types are defined and cv-translated **once at build time** in a new `refute_cv` theory; per goal only goal-specific generators, the loop, and the property are defined + translated. Implemented whole-loop-first, table second. Rejected: batched candidates (SML-side generation + per-chunk `cv_eval_raw` over list literals — loses premise pruning of generation, caps throughput at SML term construction). |
| M2-D3 | cv theory hygiene | **Full revert per call**: snapshot the constant/binding sets before the cv substrate runs; afterwards delete everything it created — per-goal machinery *and* demand-derived `from_/to_` type encoders — via `Theory.delete_const` + `Theory.delete_binding` + `Theory.scrub` (the kernel's own `try_theory_extension` pattern, Theory.sml:1192-1207). Zero export footprint, enforced by a `theory_tests` regression. Cost accepted: re-derivation on repeated calls over the same datatypes. Rejected: keeping type encoders (user theories would silently export testing artifacts), no cleanup. **Amendment (2026-07-16, verified)**: full revert of encoders is unsafe against unpatched cv_transLib — the four cv ThmSetData sets keep their live data in `AncestryData`'s `global_value_ref`, which is never pruned on `delete_const` (and their `uptodate_delta = K true` also exempts the persistent delta store); deleted-encoder theorems therefore survive in the live lists, the next translation over the same datatype reuses them and dies with a kernel out-of-date error (theory stays intact, but the datatype is untranslatable for the session). Falsified by direct experiment: merely making `uptodate_delta` a genuine `uptodate_thm` check — it gates only the persistent delta store (AncestryData.sml:194-226), not `global_value_ref` (:246-248). M2 therefore includes a **small cv_memLib fix — lookup-time `uptodate` filtering of the live lists** (a per-set predicate applied in the getter closure: `Theory.uptodate_thm`, or `… o snd` for `cv_rep`'s `(term * thm)` pairs) — as part of the PR; verified end-to-end (stable translate⇄revert cycles with observed re-derivation, residue-free batch exports, cv selftests green; exact diff in m2-claim-verification §D). `delete_binding`+`scrub` already prune the *persistent* delta store, so no `uptodate_delta` change is needed. **Owner constraint (absolute)**: no Refute-originated definition may ever remain in a user's theory — encoder-keeping is not a fallback under any circumstances; if full revert cannot be made safe on some path, the cv substrate must report `Inapplicable` for goals requiring that path instead. |
| M2-D4 | PRNG | **Unified streams**: one LCG plus one normative consumption discipline (§6), defined as HOL functions in `refuteTheory`, implemented identically in the compute interpreter, the native codegen, and (by translation) cv. Same seed ⇒ bitwise-identical candidate streams on every substrate; seeds are substrate-portable. M1's random strategy is rewritten over the spec (portableML `Random` leaves the seam); seeded selftest expectations re-pinned once. Rejected: per-substrate RNGs (random conformance nearly vacuous), shared LCG without a consumption discipline (costs the rewrite, buys no differential power). |
| M2-D5 | Executability gate | **Single EVAL gate kept**: `Refute_Core.preprocess`'s EVAL-executability check remains a precondition for *all* QC substrates, so every testable goal stays certifiable and substrates change speed only, never result semantics. Native/cv applicability is checked additionally and falls back along the Auto chain. Splitting testable/certifiable (incl. certification-via-`cv_eval`) recorded as a compatible future refinement. |

## 3. Minor decisions settled by this plan

1. **`applicable` is subsumed by `compile`.** Instead of restoring the
   planned-but-dropped `applicable` field (PLAN_M1 §6.7), `compile`
   returns `Compiled of compiled_test | Inapplicable of string list`.
   Applicability *is* the outcome of attempting compilation
   (extraction failure, cv translation failure, missing generator), so
   a separate predicate would duplicate the work. Reasons are
   preserved: `Auto` logs them at trace ≥ 2 and falls through; an
   explicitly requested substrate that is inapplicable produces
   `Unknown` carrying the reasons (no silent fallback — M1's
   `"requested substrate is unavailable"` upgraded with specifics).
2. **`NoGenerator` and `GaveUp` unify through the seam.** Generator
   availability for every `Gen` variable is checked at `compile` time
   (all substrates): `NoGenerator (ty, why)` ⇒
   `Inapplicable ["no generator for :ty — why"]`. This removes the M1
   asymmetry (random → local `GaveUp`, exhaustive → backend-level
   `Unknown`; m2-m1-implementation-state §6.7). Drivers stop
   discarding `GaveUp` reason strings: they are merged into the
   backend's `Unknown` reasons when no counterexample is found.
3. **num → `IntInf.int`** in the native substrate (`Arbnum` is IntInf
   on Poly/ML) **[deviation from the EmitML precedent]**, which emits
   num as the ZERO/BIT1/BIT2 datatype — the single biggest
   speed/simplicity divergence, per m2-hol4-extraction-assets §1.4/§4.
   Likewise int → `IntInf.int`, char → `Char.char`, string →
   `String.string`, `:'a word` with concrete `dimindex n` →
   `IntInf.int` reduced mod 2ⁿ at every operation (EmitML's `fromNum`
   semantics minus the ITSELF machinery; signed ops via the msb
   split). Words wider than what enumeration caps allow behave as in
   M1.
4. **Reconstruction thunks call the Term API directly.** Generated
   native code runs in-process, so Isabelle's reflected-term datatype
   is unnecessary: candidate values are paired with
   `unit -> Term.term` thunks that build witness terms through helper
   functions exported by `Refute_EvalSML` (constructor terms captured
   in the closure environment / an installed vector). Thunks are
   forced only on a hit — Isabelle's laziness discipline
   (m2-isabelle-qc-codegen §2) at zero marshalling cost.
5. **Partiality in native code = SML exceptions.** Inexhaustive
   extracted pattern matches raise `Match` natively — the exact
   `catch_match` analog for free. Defined-but-stuck primitives (HOL
   `DIV`/`MOD` by zero and friends, which EVAL leaves unreduced) raise
   a dedicated `Refute_EvalSML.Stuck of string`. Each plan node's
   evaluation region is wrapped individually so the M1 interpreter
   table (PLAN_M1 §6.5) is replicated exactly: `Guard`/`Bind`/`Test`
   raising ⇒ the `genuine := false` path (pruned under
   `genuine_only`), `Split` scrutinee raising ⇒ prune +
   `match_failures++`.
6. **In-process compilation protocol**: one `PolyML.compiler`
   compilation per goal-set (all cards — parametric parity with
   Isabelle's one-compile-per-goal-set, m2-isabelle-qc-codegen §1.6),
   producing a gensym-named structure whose final declaration
   *installs a closure* into `Refute_EvalSML`'s typed hook ref
   (`smlExecute.quse_string` global-ref pattern); `compiled_test.run`
   calls the installed closure — no recompilation per run. Compiler
   chatter silenced (`CPOutStream (fn _ => ())`), errors captured via
   `CPErrorMessageProc` and turned into `Inapplicable` reasons.
   Protocol verified end-to-end by experiment (m2-claim-verification
   §B1): quiet compile, closure lands in the hook ref, bad input
   returns failure with captured error chunks (note: the *first*
   captured prettyPrint chunk can be blank framing — join all chunks
   when building the `Inapplicable` reason).
   Shadowed structures leak a bounded amount of memory per goal-set;
   accepted and documented (the only in-tree mitigation is
   process-level isolation, which M2 does not need).
7. **Deadline checks in the native loop are belt-and-braces, not
   required.** The premise that Poly/ML interrupts land only at
   allocation points (m2-hol4-extraction-assets §5) is **disproven by
   measurement**: `Timeout.apply` delivered `TIMEOUT` after exactly
   1.00 s (and 0.501 s at a 500 ms deadline) in allocation-free
   Word-recursive, ref-based-while, and IntInf-recursive spin loops
   alike (Poly/ML 5.9.2, ARM64; see
   m2-claim-verification §B4/§C). Mechanism confirmed in the Poly/ML
   sources: the code generator emits a stack-limit check on loop
   back-edges (`Arm64ICodeToArm64Code.ML:448` "Put in stack-check
   code to allow this to be interrupted"), and the timer thread
   forces that check to trap, so every tail-call/loop iteration polls
   for interrupts independent of allocation. `Timeout.apply` is
   therefore the primary mechanism; the cheap compiled-in counter
   check (every 2¹² candidates against a deadline hook ref) is kept
   only as belt-and-braces for portability to other Poly/ML
   backends/versions. `Thread.kill` stays out of the design.
8. **`ignored`/retry protocol per substrate.** The seam keeps
   `ignored : candidate list` (HOL-term envs; hits are rare so
   term-level filtering is cheap): the *compute* substrate filters in
   `traverse` as today; the *native* substrate reconstructs the env on
   a hit and consults an installed filter callback
   (`continue?`-style), resuming the search in place; the *cv* loop
   takes a `skip : num` parameter (sound for the deterministic
   exhaustive enumeration) and, for random, resumes from the returned
   post-hit PRNG state. Restart-plus-ignore-set driver semantics
   (M1 as implemented) are unchanged.
9. **Custom and abstract generators are compute-only in M2.**
   `GenCustom`/`abstract_generator` specs produce HOL terms via SML
   closures; native has no term→value injection and cv cannot call
   SML. Plans whose `Gen` types transitively involve them ⇒ native/cv
   `Inapplicable ["custom generator registered for :ty"]`. The
   custom-generator *API changes* under M2-D4: `random` supplies
   `int -> IntInf.int -> term * IntInf.int` (explicit PRNG state per
   §6) instead of `int -> Random.generator -> term`. The registry is
   young (M1); no compatibility shim.
10. **Session seed** remains deterministic: a module-level
    `IntInf.int ref` initialized to 42, advanced by each unseeded
    random run (replaces `Random.newgenseed 42.0`); `qc.seed = SOME s`
    starts a private stream at `s` (exact reproduction, now on *any*
    substrate).
11. **Counterexample records name their substrate**: field
    `substrate : string` added to `Refute_Core.counterexample`
    (`"compute"`, `"cv"`, `"native"`); PLAN.md's "recorded in stats
    for transparency" realized as a proper field since `stats` is
    `(string * int) list`. Reporting prints it alongside the backend.
12. **Module split**: `Refute_Eval.sig/.sml` freezes the seam types as
    *implemented* in M1 (with the M2-D1 strategy extension) — plan IR,
    `candidate`, `verdict`, `run_result`, `compiled_test`, `substrate`,
    registry, plus the SML implementation of the §6 PRNG.
    `Refute_EvalCompute.sml` receives the M1 interpreter (`traverse`,
    `eval_rhs`/`eval_boolean`, `exhaustive_values`/`numeric_terms`/
    `exhaustive_function`, the random-value family) unchanged in
    behavior. `Refute_QC.sml` keeps what is substrate-independent:
    plan compiler, schedule, `record_candidate`, the two backend
    drivers (now unified over `strategy`), backend registrations.
    Only `Refute_Eval` gets a `.sig` (the frozen seam); other modules
    stay unconstrained structures (M1 convention).
13. **Equality in native code is generated structurally** per type
    (`eq_ty : ty -> ty -> bool`) rather than relying on SML
    polymorphic equality (function components break eqtype-ness).
    HOL `=` at a function type extracts only when the domain is
    enumerable (pointwise over the enumeration — consistent with M1's
    quantifier-expansion enumerability rule); otherwise extraction is
    `Inapplicable`.
14. **Benchmarks report, never assert.** The native-throughput
    acceptance figure (≥10⁵ tests/sec) is verified during development
    and printed by a selftest section (trace line), but no selftest
    asserts a rate — CI machines vary and a flaky perf gate is worse
    than none.
15. **Trace levels claim M1's headroom**: 2 = substrate selection with
    Inapplicable reasons + per-schedule-entry timing; 3 = generated
    SML dump / synthesized HOL loop dump / plan dump; 4 = per-candidate
    tracing (compute substrate only).
16. **cv noise and naming**: `cv_memLib.verbosity_level := Silent`
    around all cv substrate work; all runtime definitions use
    gensym'd names (`refute_cv_<n>_...`) so rebinding rules never
    trigger; per-card loops are defined lazily (the first schedule
    entry at a card triggers that card's synthesis + translation),
    since the schedule usually stops at card 1.

## 4. Deliverable file map

```
src/HolRefute/
  refuteScript.sml          -- + part 2: the normative LCG (rand_next,
                               rand_below, rand_split) as HOL functions
  refute_cvScript.sml       -- NEW theory refute_cv: cv_trans of the LCG
                               + pre-translated generators for common
                               monomorphic types (M2-D2 table)
  Refute_Eval.sig/.sml      -- NEW: seam types (plan, candidate,
                               run_result, compiled_test, strategy,
                               substrate, compile_result), substrate
                               registry, SML PRNG implementation
  Refute_EvalCompute.sml    -- NEW: M1 interpreter relocated; compute
                               substrate for both strategies
  Refute_EvalSML.sml        -- NEW: native substrate harness (hooks,
                               term-building helpers, compile/install
                               protocol, deadline, Stuck exception)
  Refute_Extract.sml        -- NEW: HOL -> SML extraction (types,
                               constants, generators, plan compilation)
  Refute_EvalCv.sml         -- NEW: cv substrate (HOL loop synthesis,
                               snapshot/revert, chunked cv_eval_raw)
  Refute_QC.sml             -- slimmed: plan compiler, schedule,
                               record_candidate, unified strategy
                               drivers, backend registrations
  Refute_Core.sml           -- + substrate field, registry re-export,
                               reasons plumbing
  Refute.sig / Refute.sml   -- + register_substrate, substrate report
  selftest.sml              -- + conformance suite, stream-dump test,
                               extraction unit tests, benchmark report
  theory_tests/             -- NEW: export-cleanliness regression for
                               the cv substrate (Holmakefile + scripts)

src/num/theories/cv_compute/automation/
  cv_memLib.sml             -- fix: per-set uptodate predicate filters
                               the live ThmSetData lists at lookup
                               (prerequisite for M2-D3 full revert,
                               §9.3; upstream bug regardless; verified
                               diff: m2-claim-verification §D)
```

PLAN.md §3's `Refute_EvalCv.sml` name is kept; the file map there
listed `Refute_EvalCompute` implicitly under `Refute_Eval` instances —
this plan makes the split concrete. `refute_cvScript.sml` is new
relative to PLAN.md **[deviation]**: cv translations cannot live in
`refuteScript.sml` without dragging the cv_compute ancestry into the
base theory that all substrates (and M1 users) depend on; a separate
theory keeps the base light and is loaded only by `Refute_EvalCv`.

## 5. The substrate seam, redesigned (Refute_Eval)

### 5.1 Types (frozen shapes + strategy)

```sml
(* moved verbatim from Refute_QC (M1 lines 5-11, 193-207) *)
datatype plan = Test of term | Gen of term * plan
              | Bind of term * term * plan option * plan
              | Split of term * (term * term list * plan) list
              | Guard of term * plan | Prune
type candidate = {env : (term * term) list, genuine : bool}
datatype run_result =
    CexFound of candidate
  | Exhausted of {complete : bool}
  | GaveUp of string

(* new in M2 *)
datatype strategy =
    Exhaustive
  | Random of {seed : IntInf.int}

type run_input =
  { genuine_only : bool, card : int, size : int,
    draws : int,               (* Random: attempts this call;
                                  Exhaustive: ignored *)
    ignored : candidate list }

type compiled_test =
  { run : run_input -> run_result,
    last_stats : (string * int) list ref }

datatype compile_result =
    Compiled of compiled_test
  | Inapplicable of string list

type substrate =
  { name : string,
    priority : int,            (* Auto order: lower wins *)
    compile : Refute_Core.config -> strategy -> plan list
              -> compile_result }

val register_substrate : substrate -> unit
val get_substrates : unit -> substrate list   (* priority order *)
```

Changes vs. M1, justified:

- `strategy` enters `compile` (M2-D1): the generated/interpreted code
  differs structurally per strategy (CPS enumerators vs. seeded
  draws — exactly why Isabelle compiles them as separate testers,
  m2-isabelle-qc-codegen §1.2–1.3), so the distinction is a
  compile-time input, not a run-time flag.
- `Random` carries the *initial seed*; the `compiled_test` owns the
  evolving PRNG state internally (a ref), so successive `run` calls
  continue the stream deterministically. `draws` bounds one call's
  work (compute/native: a loop of that many draws; cv: the loop fuel
  for one `cv_eval_raw` chunk). Rationale: per-draw seam calls are
  fine for compute/native (Isabelle does one closure call per draw)
  but ruinous for cv (theorem production per call), so the chunk size
  is a run-input, uniform across substrates.
- `run_result`, `candidate`, `last_stats`, `ignored` keep the M1
  *implemented* shapes (m2-m1-implementation-state §1.2 — the
  `Refute_Eval.sig` freezes what exists, not PLAN_M1's earlier
  sketch).
- Priorities: native 10, cv 20, compute 30 (Auto preference order per
  PLAN.md §3.3). `register_substrate` replaces by name (backend
  registry semantics). The M1 `substrates : substrate list ref`
  dead-code registry and hard-coded `selected_substrate` are deleted.

### 5.2 Driver unification (Refute_QC)

`exhaustive_run`/`random_run` merge into one
`strategy_run : strategy -> config -> instance list -> outcome`:

1. compile one plan per instance (unchanged);
2. resolve the substrate: explicit choice → that substrate only,
   `Inapplicable rs` ⇒ `Unknown rs`; `Auto` → first `Compiled` in
   priority order, reasons of the ones skipped logged at trace ≥ 2;
3. iterate the (card, size) schedule (unchanged; random additionally
   splits `iterations` into `draws`-sized chunks — chunk size = 
   `iterations` for compute/native, a fixed 1024 for cv, both
   overridable through the config only if a need appears later);
4. candidate hits flow through `record_candidate` → `Refute_Cert`
   exactly as in M1 (certification is substrate-independent; M2-D5
   keeps `original` EVAL-executable by preserving the preprocess
   gate);
5. outcome folding as M1, plus: `GaveUp` reasons and compile
   `Inapplicable` reasons are carried into the final `Unknown`
   (minor decision 2), and random gains the `msec` stat
   (m2-m1-implementation-state deviation 12).

The exhaustive backend registers `strategy_run Exhaustive` (weight
20), random `strategy_run (Random ...)` (weight 30) — the backend
layer is otherwise untouched, so `Refute.quickcheck`, racing, expect
checking, and reporting are unaffected.

## 6. The unified PRNG (normative; M2-D4)

One specification, three implementations. Divergence between them is
a conformance-suite failure by construction.

### 6.1 The generator

64-bit LCG (Knuth's MMIX constants) on `:num` / `IntInf.int`:

```
rand_next s  = (6364136223846793005 * s + 1442695040888963407) MOD 2**64
rand_out s   = s DIV 2**32                        (* top 32 bits *)
rand_below n s =                                  (* n ≤ 2**32 *)
  let s' = rand_next s in ((rand_out s' * n) DIV 2**32, s')
```

`rand_below` returns a value in `[0, n)` and the successor state via
the multiply-shift reduction (deterministic; the ≤2⁻³² bias per draw
is documented and irrelevant to testing). Defined in
`refuteScript.sml` as plain num arithmetic (`*`, `+`, `MOD`, `DIV` —
all cv-primitive, m2-cv-substrate §5); implemented in
`Refute_Eval.sml` on `IntInf.int` with the identical equations;
`cv_trans`ed in `refute_cvScript.sml` (the `new_definition` path — no
termination or precondition obligations).

Draws needing `n > 2³²` (num draws never do — sizes are small; word
draws cap at the enumerable range as in M1) are excluded by
construction; the spec states the precondition.

**Cross-substrate agreement verified by experiment**
(m2-claim-verification §A7/§B3): the HOL definitions above
`cv_trans` without obligations, and `cv_eval ``draws 5 1``` (five
`rand_below 1000` draws from seed 1) yields
`[423; 509; 648; 382; 795]` — bitwise-identical to the IntInf
reference implementation's stream.

### 6.2 Consumption discipline

Every substrate consumes the stream identically. Normative order,
matching the M1 interpreter's traversal:

1. **Plan order**: `Gen` nodes draw in plan order (outermost first);
   nothing else consumes the stream (guards, binds, splits, tests are
   deterministic).
2. **`GenDatatype`**: one `rand_below (Σ weights)` selecting the
   constructor (weights and the `beyond` budget arithmetic exactly as
   in M1/PLAN_M1 §6.7, unchanged), then argument draws left-to-right
   (recursive args at `budget − 1`, non-recursive re-floored — the
   existing scheme, only the raw-randomness source changes).
3. **`GenNum`**: `Num` = `rand_below (size+1)`; `Int` =
   `rand_below (2*size+1)` mapped to `[−size, size]`; `Char` =
   `rand_below 256`; `Word n` = `rand_below (2**n)` (n bounded by the
   enumerability cap as in M1).
4. **`GenFun`**: default value drawn first, then point/value draws in
   domain-enumeration order (enumerable domain) or `size` point draws
   (non-enumerable), exactly the M1 eager-graph order.
5. **`GenCustom`**: receives and returns explicit state (minor
   decision 9); compute-only, so cross-substrate conformance is not
   affected.

The M1 random-value family in (the relocated) `Refute_EvalCompute` is
rewritten to thread `IntInf.int` state through this discipline;
`Random.generator` disappears from Refute entirely. Seeded selftest
expectations are re-pinned once.

## 7. Refute_Extract — HOL→SML

A fresh in-memory extractor. EmitML is the *reference implementation*
for dispatch/printing decisions (m2-hol4-extraction-assets §1.5), not
a dependency; nothing file-based is reused.

### 7.1 Interface

```sml
type extraction =
  { source : string,           (* one SML structure body *)
    entry : string }           (* installed-closure expression *)
exception NotExtractable of string list
val extract_tests :
  Refute_Core.config -> Refute_Eval.strategy
  -> Refute_Eval.plan list -> extraction
```

`NotExtractable` reasons become `Inapplicable` verbatim.

### 7.2 Type compilation

Environment `hol_type -> ml_ty` built per goal-set:

- primitives per minor decision 3 (num/int → `IntInf.int`, char,
  string, bool, `one` → `unit`, pairs → tuples, `option`/`list`
  native, function types → SML arrows);
- `:'a word` with concrete `dimindex` (via `fcpLib.index_to_num`) →
  `IntInf.int` + a width constant; every word operation is emitted
  reduced `mod 2^n`;
- TypeBase datatypes (incl. records and the `rf` enums) → generated
  `datatype` declarations, mutual-recursion SCCs (from the shared
  induction theorem, as `Refute_Gen.datatype_spec` already computes)
  emitted as `datatype … and …`, in dependency order;
- per-type structural `eq_ty` functions generated alongside (minor
  decision 13);
- anything else (`real`, quotients, abstract/custom-generated types)
  ⇒ `NotExtractable` (mirrors the `Refute_Gen.NoGenerator` reasons).

### 7.3 Constant compilation

For each non-constructor constant reachable from the plans (goal
bodies, i.e. `Test`/`Guard`/`Bind`/`Split` payloads):

1. **Primitive table first**: a fixed map of HOL constants to native
   ML — num/int arithmetic and orders (`IntInf` ops; HOL num `-` is
   truncated, matching `Arbnum.-`'s semantics; `int_div`/`int_mod`
   are floor — `IntInf.div/mod`, *not* `quot/rem`), word ops
   (mod-2ⁿ wrapped, signed ops via msb split), char/string ops
   (`ORD`/`CHR`/`EXPLODE`/`IMPLODE`/`STRCAT`/…), `bool` connectives,
   `COND`, `LET`, pair/option/list basics where a native mapping is
   profitable (`HD`/`TL`/`APPEND`/… may instead extract from their
   equations — the table holds only what *must* be primitive:
   ConstMapML's mining list, m2-hol4-extraction-assets §1.3, is the
   checklist). `DIV`/`MOD` by zero and other HOL-unspecified points
   raise `Stuck` (minor decision 5).
2. **`DefnBase.lookup_userdef`** → `STDEQNS` user-shape equations;
   `lookup_indn`'s kname list gives the mutual-recursion group,
   extracted together as `fun … and …`. Clause order preserved (HOL's
   first-match `Define` semantics = SML's). Patterns must be
   constructor/variable/literal form; anything else ⇒
   `NotExtractable`. Missing cases are simply absent clauses — SML
   raises `Match`, which is the semantics we want.
3. **TypeBase** for case constants (`case_def_of`), constructors
   (uncurried application form), record accessors/updates (ordinary
   equations from the TypeBase theorems).
4. **Compset fallback**: constants with `RRules` theorems in the
   global compset but no userdef (e.g. `add_persistent_funs` exports)
   extract from those theorems *only if* they are in equational
   constructor-pattern form; `Conversion` entries that are not in the
   primitive table ⇒ `NotExtractable` (the compset is otherwise only
   the executability oracle — M2-D5; pitfalls per
   m2-hol4-extraction-assets §3.2: lazyfied rules and `set_skip`
   entries are never used as extraction sources).

Term forms in RHSs: `if`/`let` (incl. paired), TypeBase `case`,
λ (incl. paired), literals (num/int/char/string/word), full
higher-order application — SML is higher-order, so `MAP f` extracts
directly (the native fragment strictly contains the cv fragment).
Reserved-word escaping per EmitML's `fix_reserved`.

### 7.4 Generator and plan compilation

Per goal type, from the same `genspec` M1 derives:

- **exhaustive**: CPS enumerators, the Isabelle scheme as generated
  SML (`exh_ty : (ty * (unit -> term) -> result option) -> int ->
  result option`), constructor order and uniform `size − 1` argument
  budgets identical to the M1 interpreter (conformance requires equal
  *order*, not just equal sets); enumerable types (`GenEnum`,
  enumerable words/chars, function graphs) iterate their complete
  value list, tracking check_all completeness exactly as M1 does
  (feeds `Exhausted {complete}`);
- **random**: seeded draws per the §6 discipline, weights/`beyond`/
  floors as generated arithmetic;
- both paired with reconstruction thunks (minor decision 4).

The plan compiles to nested SML mirroring the interpreter table:
`Gen` → generator call with the continuation as the CPS body / a draw
followed by the continuation; `Bind` → `let` wrapped in
`handle Match/Stuck` running the fallback with `genuine = false`;
`Split` → `case` with a raising-scrutinee handler doing prune +
`match_failures++`; `Guard`/`Test` → `if` with per-node handlers.
One structure per goal-set contains: datatypes, `eq_ty`s, extracted
constants, generators, and a per-card vector of test functions; the
final declaration installs the dispatch closure (minor decision 6) —
the parametric-cardinality idea realized ML-side
(m2-isabelle-qc-codegen §5).

`Refute_EvalSML` exports what generated code references: the hook
refs (installed closure, deadline, ignored-filter callback), term
helpers (`con_term : int -> term list -> term` over an installed
constructor vector, `num_term`, `int_term`, `char_term`,
`string_term`, `word_term : int -> IntInf.int -> term`,
`fun_term` building `UPDATE` chains), the `Stuck` exception, and the
PRNG (shared from `Refute_Eval`).

## 8. Native substrate (Refute_EvalSML)

`compile cfg strat plans`:

1. `Refute_Extract.extract_tests` (⇒ `Inapplicable` on
   `NotExtractable`);
2. compile the source with `PolyML.compiler` (quse-string loop,
   quiet, `CPErrorMessageProc` captured — a compile error on
   generated code is a Refute bug, reported as `Inapplicable
   ["native: internal: …"]` at trace ≥ 2 rather than crashing the
   call);
3. wrap the installed closure as `compiled_test`: `run` sets the
   deadline hook from the backend's remaining budget, the
   ignored-filter, and per-strategy state (PRNG ref for `Random`),
   invokes the closure, converts the native result — `NONE` ⇒
   `Exhausted {complete}`, `SOME (thunks, genuine)` ⇒ force thunks ⇒
   `CexFound {env, genuine}`, deadline hit ⇒ `GaveUp "deadline"`;
   `last_stats` gets `tests`/`match_failures` from generated
   counters.

Certification then re-checks every hit with EVAL (unchanged M1 flow) —
the extractor is untrusted by design; bugs cost completeness or a
`Discarded` stat, never soundness (PLAN.md §3.2/§6).

Performance — **measured, not projected** (m2-claim-verification
§B2/§audit; Poly/ML 5.9.2, ARM Neoverse-V2): a goal-set-sized CPS
enumeration program compiled through the exact quse-string protocol
in **0.002 s** (warm; compiler already loaded), and exhaustive
testing of `rev (rev l) = l` over lists (alphabet 8, size ≤ 7 =
2,396,745 candidates) ran at **17–21 M tests/sec** across repeated
runs (first un-warmed run ~15 % slower); a cheaper property
(`length (rev l) = length l`) ran at ~41 M tests/sec, confirming the
property evaluation itself is not compiled away. This is ~180× the
≥10⁵ tests/sec acceptance target. Caveat on scope: element values in
the benchmark are small (tagged short ints in Poly/ML), so the
figure evidences list-structured testing throughput, not bignum
arithmetic cost. The profile matches Isabelle's compiled testing
(m2-isabelle-qc-codegen §8) with strictly less boundary overhead (no
reflected-term datatype, no cookie).

## 9. cv substrate (Refute_EvalCv + refute_cv theory)

### 9.1 Build-time theory (`refute_cvScript.sml`)

Theory `refute_cv` (parents: `refute`, `cv_std`): `cv_trans` of
`rand_next`/`rand_below`, plus definitions **and** translations of
generators for the fixed common-type table: `num`, `int`, `char`,
`bool`, `rf1..rf6`, `string`, words at widths {8, 16, 32, 64}, and
the monomorphic instances `num list`, `num # num`, `num option`,
`char list` (= string, shared). Per table type τ, two functions:

```
exh_τ  : num -> τ list                (* all values at size ≤ s;
                                         GenEnum types: complete list *)
rnd_τ  : num -> num -> τ # num        (* size -> state -> value, state' *)
```

following §6's discipline (rnd) and the M1 enumeration order (exh).
Recursive list/datatype enumerators are fuel-recursive
(auto-terminating under `cv_trans`'s measure machinery).

### 9.2 Per-goal synthesis

At `compile cfg strat plans` (lazily per card, minor decision 16),
inside the snapshot/revert bracket (§9.3):

1. **Generators** for goal types not in the table: synthesized as HOL
   definitions of the same two shapes, `cv_auto_trans`ed. Types
   outside the cv fragment (function types in data positions, `real`,
   custom/abstract) ⇒ `Inapplicable` with the cv message.
2. **The loop**: the plan compiles to first-order HOL. Exhaustive:
   per `Gen` node a recursive `find_<var> : τ list -> … -> res
   option` over `exh_τ size`, with `Bind` → `LET`, `Split` → `case`,
   `Guard`/`Test` → `if`, innermost success returning
   `SOME (env tuple)`; a `skip : num` argument threads the
   ignore-count (minor decision 8). Random: a fuel loop threading the
   PRNG state, one candidate per fuel step, returning
   `INL final_state | INR env` so the stream resumes across chunks.
   All primitive/fuel recursion — `cv_trans` needs no interaction.
3. **The property** is inlined in the loop body (the plan's `Test`/
   `Guard` terms *are* the goal's subterms); constants reachable from
   it are translated by `cv_auto_trans`'s worklist. A nontrivial
   precondition anywhere (partial functions — `HD`, `EL`, …) ⇒
   `Inapplicable ["cv: precondition for <const>"]` — the cv substrate
   never tests the potential-counterexample territory; compute/native
   cover it (conformance suite accounts for this declared gap). cv
   candidates therefore always carry `genuine = true`.
4. `run` executes one `cv_eval_raw`-equivalent per call: a curried
   evaluator `cv_computeLib.cv_compute (cv_eqs_for loop_tm)` is built
   once per card and reused across chunks (m2-cv-substrate §4;
   verified: build and repeated calls both ≈0 ms on a realistic
   search loop, and `cv_eval_raw` results keep the
   `to_τ <cv literal>` form so the raw-decode split works as
   planned — m2-claim-verification §A4/§A5). The small result
   cv-literal (`NONE`/`SOME env`) is decoded by one EVAL of the
   decoder application. Deadline: the chunk runs under the backend's
   `Timeout.apply`; `Thm.compute` interruptibility is verified
   (§11.4), and chunks are fuel-bounded by construction so a lost
   chunk costs `draws` tests.

### 9.3 Snapshot/revert protocol (M2-D3)

A bracket `with_clean_theory : (unit -> 'a) -> 'a` in
`Refute_EvalCv`:

- before: record `Term.constants "-"`, `Type.types` likewise, and the
  current segment's binding names;
- run the synthesis/translation/evaluation body;
- after (also on any exception, and on backend interrupt via the
  racing loser-kill — the cleanup runs in a `Finally` discipline):
  `Theory.delete_const` every new constant, `delete_binding` every
  new binding, `Theory.scrub()` — exactly the kernel's
  `try_theory_extension` revert (Theory.sml:1192-1207).
- **Prerequisite (verified, m2-claim-verification §C-D)**: the four
  cv ThmSetData sets (`cv_rep`, `cv_pre`, `cv_inline`, `cv_from_to`)
  are registered via `ThmSetData.export_with_ancestry`
  (cv_memLib.sml:60-73), whose live data is `AncestryData`'s
  `global_value_ref` — mutated only by add/merge, never pruned on
  `delete_const` (AncestryData.sml:246-248). Deleted-encoder
  theorems therefore survive in the lists `cv_typeLib`/`cv_repLib`
  consult, get silently reused by the next translation over the same
  datatype, and the resulting theorem is rejected as out-of-date at
  save time. (The `compute` set self-heals because it uses the
  legacy `ThmSetData.new`/`revise_data` path; merely giving the cv
  sets a genuine `uptodate_delta` is verified INSUFFICIENT — that
  flag gates only the persistent delta store, not the live ref.)
  M2's first cv commit therefore patches `cv_memLib` so stale
  theorems never reach consumers: `register_ThmSetData_list` gains a
  per-set `uptodate` predicate applied in the getter closure
  (`Theory.uptodate_thm`; `… o snd` for `cv_rep`'s `(term * thm)`
  pairs). Verified end-to-end with the patch applied: stale entries
  become invisible after revert, the next call re-derives encoders
  freshly, the translate⇄revert cycle is stable over repeated
  rounds, batch exports carry zero residue in `.sig`/`.dat`
  (including empty `cv_rep.deltas`/`cv_from_to.deltas` — revert
  already prunes the persistent store, so no `uptodate_delta` change
  is needed), and the cv automation selftests stay green. Exact diff
  in m2-claim-verification §D.
- demand-derived `from_/to_` encoders for goal datatypes are created
  inside the bracket and therefore reverted too (M2-D3: full revert;
  measured re-derivation cost ~300 ms per datatype per call). An
  ML-level session cache keyed by type retains the *derivation work
  products* (the synthesized definitions' quotations) so repeat
  calls skip re-synthesis, but re-definition + re-translation per
  call is the accepted cost. Owner constraint (absolute): no
  Refute-originated definition may remain in a user's theory —
  encoder-keeping is not an available relaxation; any revert path
  that cannot be made safe makes the goal `Inapplicable` for cv
  instead.
- guard: any `HOL_ERR` from translation inside the bracket (e.g. an
  out-of-date save on an unpatched tree) is caught and reported as
  `Inapplicable ["cv: <origin>"]` after the revert runs — verified
  tolerable: the failure leaves the theory healthy and exportable.

Interaction with racing: cv synthesis mutates the theory, and two
backends race in threads. The exhaustive and random backends share
one problem and never both select cv concurrently for the *same*
definitions (gensym'd names make collisions impossible), but theory
mutation from a thread that `ParList.get_some` may interrupt-kill
requires the bracket's cleanup to be masked non-interruptible
(`Thread_Attributes` uninterruptible section around the revert),
and the synthesis body itself to tolerate interruption anywhere.
This is spelled out in the implementation as the one
concurrency-sensitive region of M2. The selftest exercises cv under
`sequential := true` *and* a racing section.

## 10. Auto selection, config, reporting

- `Auto` = try registry in priority order (native → cv → compute),
  first `Compiled` wins; every skip's reasons at trace ≥ 2; the
  compute substrate is total for gate-passing problems (its compile
  never returns `Inapplicable` except `NoGenerator`, which would have
  failed all substrates), so Auto always terminates with a substrate.
- Explicit `substrate := Cv/NativeSML/Compute` selects exactly that
  substrate for **both** backends (fixing the M1 random bypass);
  `Inapplicable` ⇒ backend `Unknown` with reasons.
- Config: no new fields in M2 (`substrate` exists since M1; `seed`
  semantics per §6; `use_subtype`/`allow_function_inversion`/`depth`
  remain reserved). `show_config` unchanged.
- Reporting: counterexample line gains the substrate —
  `Refute found a counterexample (backend: exhaustive, substrate:
  native, size 3, 0.4s)`; `Unknown` reasons now include substrate
  inapplicability and `GaveUp` texts.

## 11. Testing

### 11.1 Substrate conformance suite (the M2 acceptance core)

Driver `conform : {name, cfg, tm} -> unit` runs the same problem on
`[Compute, Cv, NativeSML]` × {exhaustive, random × seeds {1,2,3}} and
asserts:

- identical `outcome` constructors and, for `Counterexample`,
  identical `bindings` up to aconv (deterministic strategies and
  unified streams make this exact, not statistical);
- declared inapplicability is the only tolerated divergence: each
  corpus case carries the set of substrates expected to be
  `Inapplicable` (e.g. cv on partial-function goals, native/cv on
  custom-generator cases), and the driver asserts *exactly* that set
  diverges, with the expected reason prefix.

Corpus: the M1 corpus re-used (it is already plain functions over
`Refute.refute`, parameterizable by `upd_substrate` —
m2-m1-implementation-state §9), plus M2-specific cases: HO goals
(`MAP`/`FILTER` properties — native-only vs cv-specialization),
word-heavy goals, record goals, a deep-datatype goal (rose tree).
Gated at `HOLSELFTESTLEVEL ≥ 2` (cv translation latency), with a
smoke slice at level 1.

### 11.2 Stream conformance (M2-D4 pinned)

Each substrate exposes (selftest-only hook) a candidate-dump mode:
first N generated candidates as terms for a given (plan, seed, size).
The test asserts list equality across the three substrates for seeds
{1,2,3} over a representative type zoo (num, int, char, word8,
num list, a record, a rose tree, a function type with enumerable
domain). This is the test that catches consumption-discipline drift
the outcome-level suite might miss.

### 11.3 Extraction unit tests + differential soundness

- extraction golden checks: extract-and-run (via the harness) small
  hand-picked functions and compare against EVAL on a grid of inputs
  (the certification oracle in miniature, but exercised directly);
- the `ExpectNone` soundness corpus runs on all three substrates —
  any counterexample fails the build;
- every `ExpectCex` conformance case still asserts `cert = SOME _`.

### 11.4 cv-specific regressions

- `theory_tests/`: a script theory that calls `Refute.refute` with
  `substrate := Cv` on a datatype-bearing goal and exports; a checker
  script loads the exported theory and asserts no `refute_cv_`-named
  constants/theorems and no unexpected `from_/to_` constants exist
  (DB inspection), i.e. export cleanliness (M2-D3). Runs under
  `HOLSELFTESTLEVEL ≥ 2`.
- `Timeout.apply` smoke test: a deliberately huge cv chunk is
  interrupted within the deadline and the backend returns `Unknown`.
  `Thm.compute` interruptibility — flagged as unverified in-tree by
  m2-cv-substrate §6 — is now **verified by experiment**
  (m2-claim-verification §A11): `Timeout.apply (2 s)` around
  `cv_eval` of a ~10¹² -step recursion raised `TIMEOUT` at 2.00 s and
  the session stayed fully healthy (subsequent `cv_eval` fine). No
  chunked-evaluation fallback is needed; chunking remains only as
  the progress/ignored-skip mechanism.
- revert-under-exception test: synthesis made to fail mid-way (a
  non-translatable goal) leaves the theory diff empty.

### 11.5 Benchmark report

A level-2 selftest section times the native substrate on the classic
list/nat corpus and prints tests/sec (report only, minor decision
14). Development acceptance: ≥10⁵ tests/sec native; cv expected
within 1–2 orders of magnitude of native and well above compute; the
numbers are recorded in the PR description.

## 12. Build and packaging

- `Holmakefile`: `INCLUDES` + `$(HOLDIR)/src/num/theories/cv_compute`
  + `.../cv_compute/automation`; `refuteheap` gains `cv_transLib`
  and `cv_stdTheory` ancestry (heap keeps selftest link time sane).
  **Verified build fact**: `cv_compute/automation` appears in *no*
  build sequence (`tools/sequences/*` lists only `cv_compute` proper
  in base-hol), so a standard build has neither built it nor linked
  it into `sigobj` — HolRefute's `INCLUDES` line is what triggers its
  on-demand build (Holmake recurses into INCLUDES; verified: a plain
  `Holmake` in the automation dir builds all 24 targets in ~41 s).
  Consequence for interactive use: `load "cv_transLib"` fails until
  something with that INCLUDES has been built once.
  `refute_cvScript.sml` builds in-directory; `theory_tests/` gets its
  own Holmakefile entered from the main one under
  `HOLSELFTESTLEVEL ≥ 2` (HolSmt/cv_compute precedent).
- Directory band check: `src/HolRefute` must remain buildable by
  plain `Holmake` from the `src/boss`-onwards band; `cv_std` ancestry
  satisfies this (cv_compute is num-theories territory).
- Poly-only gating unchanged (`parallel_builds/core` `ifdef POLY`).
- `tools/h4pedant` clean from the first commit; generated-SML string
  literals in `Refute_Extract` mind the 80-column rule via string
  concatenation.

## 13. Implementation order

Dependency-ordered; each step compiles and is exercised before the
next (single PR, bisectable commits):

1. **Seam refactor** (no new behavior): `Refute_Eval.sig/.sml`
   (types + registry + strategy), `Refute_EvalCompute.sml` (relocated
   interpreter, both strategies through the seam), unified
   `strategy_run` in `Refute_QC`, reasons plumbing, substrate field,
   selftest internal-poke updates. Everything green — this is the
   riskiest refactor and lands first, alone.
2. **PRNG unification**: `refuteScript.sml` LCG, `Refute_Eval` SML
   implementation, random strategy rewritten over §6, custom-gen API
   migration, seeded expectations re-pinned. (Stream-dump test
   scaffolding lands here, compute-only for now.)
3. **`Refute_Extract`**: types → constants → generators → plan, with
   extraction unit tests (§11.3) driven directly.
4. **Native substrate**: harness (hooks, helpers, compile/install),
   wiring into the seam, conformance suite compute-vs-native,
   benchmark section.
5. **`refute_cvScript.sml`** + **cv substrate**: first the
   `cv_memLib` stale-live-list fix (own commit — standalone upstream
   bugfix, cv selftests green; verified form in
   m2-claim-verification §D); then build-time table, per-goal
   synthesis, snapshot/revert bracket (with the
   uninterruptible-cleanup discipline), chunked evaluation;
   `theory_tests/` + cv regressions.
6. **Auto selection** over the registry, reporting/trace polish.
7. **Full conformance matrix** (§11.1–11.2), README update,
   `bin/build -t --seq=tools/sequences/upto-parallel`, h4pedant,
   fix-ups.

## 14. Acceptance criteria (M2 exit)

- Conformance suite green at `HOLSELFTESTLEVEL = 2`: all three
  substrates agree (outcomes + bindings) on the corpus, exactly the
  declared inapplicability sets diverge, all `ExpectCex` results
  certified, soundness corpus clean on all substrates.
- Stream conformance: identical first-N candidate dumps across
  substrates for the seed/type matrix.
- Native throughput ≥10⁵ tests/sec on the list/nat benchmark corpus
  (dev machine, recorded in the PR).
- Export-cleanliness `theory_tests` green: a theory using the cv
  substrate exports zero Refute-originated artifacts.
- `substrate := Cv/NativeSML` affects both backends; `Auto` selection
  visible at trace ≥ 2 and in the `substrate` field.
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  `tools/h4pedant` clean; non-Poly builds unaffected.
- No oracle tags anywhere; certification remains the only path to
  `Genuine`.

## 15. Risks and mitigations

- **Extraction correctness** (the big one, by design): untrusted;
  certification gates soundness, the conformance + stream suites gate
  drift, extraction unit tests gate basics. Residual risk is silent
  *completeness* loss (native misses cexes EVAL would find) — the
  conformance suite's exact-agreement requirement is the detector.
- **Seam refactor regressions**: step 1 lands alone with the full M1
  selftest as the safety net; seam types are frozen from implemented
  shapes, so the diff is mechanical relocation plus the strategy
  parameter.
- **cv snapshot/revert is kernel surgery**: mimic
  `try_theory_extension` exactly, mask the revert against interrupts,
  and gate on the §11.4 regressions (clean export, revert under
  exception, revert under timeout). The one hole found by
  verification (stale cv ThmSetData live-list entries after encoder
  deletion) is closed by the cv_memLib fix (§9.3); the failure mode
  even without the fix is verified non-corrupting (translation
  errors out, theory stays healthy). Owner constraint:
  keeping encoders is NOT a fallback — any revert hole that cannot
  be closed makes the affected goals `Inapplicable` for the cv
  substrate instead of leaking definitions.
- **cv per-goal translation latency** — now measured
  (m2-claim-verification §A2): 60–125 ms per plain recursive
  definition (`cv_trans`/`cv_auto_trans`), ~300 ms when a datatype's
  `from_/to_` encoders must be derived, and `cv_auto_trans` handles
  both list equality (`REVERSE l = l`) and datatype equality
  (`mirror (mirror t) = t`) out of the box. A realistic synthesized
  loop (~10 definitions) therefore costs ~1 s of one-time
  translation — acceptable given the layered mitigations: the
  build-time table (M2-D2), lazy per-card synthesis, the session
  synthesis cache, and Auto's ordering (native first — cv only runs
  when native is inapplicable or explicitly requested). Curried
  `cv_computeLib.cv_compute` reuse measured at ≈0 ms build and ≈0 ms
  per repeated call. If latency still dominates, chunk sizes and a
  translation-time budget check are the knobs; batched-candidates
  (M2-D2's rejected option) remains the documented escape hatch.
- **Memory of list-based cv enumeration**: `exh_τ size` lists grow
  with the size budget; bounded by QC's small default sizes, and the
  per-`Gen` `find` functions consume lists lazily-in-recursion (no
  global product list is ever built). Documented; revisit with an
  unranking scheme only if a real corpus case hits it.
- **PolyML.compiler misuse / leak**: quse-string is the proven
  in-tree pattern; one compilation per goal-set bounds the shadowing
  leak; compile errors are captured, never crash a refute call.
- **Interrupt behavior of tight native loops**: risk retired by
  measurement — Poly/ML 5.9.2 delivers `Timeout.apply` interrupts at
  loop back-edges even in allocation-free loops (minor decision 7
  has the evidence and mechanism). The compiled-in deadline check is
  retained as cheap insurance against other Poly/ML
  versions/backends behaving differently; no `Thread.kill`.
- **Unified-PRNG consumption drift** across three implementations:
  exactly what the stream-conformance test exists to pin; the
  discipline is specified normatively in §6 and referenced from all
  three implementations.
