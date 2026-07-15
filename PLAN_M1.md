# Refute M1 — Framework + tester on EVAL: implementation plan

Detailed plan for milestone M1 of `.agent-files/PLAN.md` §4. Researched
against the Isabelle2025-2 snapshots in `.agent-files/source/`
(`quickcheck.ML`, `quickcheck_common.ML`, `random_generators.ML`,
`exhaustive_generators.ML`, `abstract_generators.ML`, `try.ML`,
`Quickcheck_Random.thy`, `Quickcheck_Exhaustive.thy`), the papers in
`.agent-files/papers/` (Bulwahn CPP 2012, LPAR-18 2012, PhD 2013;
Berghofer–Nipkow SEFM 2004), and this repository's sources (every HOL4
API named below was verified against its `.sig`/`.sml`). Line
references resolve against those snapshot copies. Facts marked
**[deviation]** intentionally differ from Isabelle; each names its
reason.

## 1. Scope

M1 delivers the first useful release: the Refute framework (config,
backend registry, orchestration, certification, reporting), the QC
backend with *random* and *exhaustive* strategies (smart quantifiers
included) running on the computeLib/EVAL substrate, generator
derivation from TypeBase with user/abstract registries, finite-type
instantiation of polymorphic goals, the public API
(`refute`/`refute_goal`/`REFUTE_TAC`), the support theory (part 1),
build wiring, and an `expect`-driven selftest.

Out of scope (later milestones): native-SML and cv substrates (M2),
everything Kodkod/MF (M3–M4), narrowing/smart generators (M5),
`Manual/Description` chapter (M5).

## 2. Owner decisions for M1 (settled 2026-07-15)

| # | Decision | Choice |
|---|----------|--------|
| M1-D1 | Directory | `src/HolRefute/` (HolSat/HolSmt/HolQbf naming family). `src/Refute` is impossible: it differs from Harrison's `src/refute` only by case, which breaks checkouts on case-insensitive filesystems. Public structure stays `Refute`, theory `refute` → `refuteTheory` (both verified free). |
| M1-D2 | QC execution architecture | **Test-plan IR**: the smart-quantifier transformation compiles a goal into an ML plan datatype (`Gen`/`Bind`/`Split`/`Guard`/`Test`) with HOL terms in the slots; the compute substrate interprets it, calling EVAL per candidate step. The plan is the substrate interface M2 implements (native: compile plan → SML; cv: plan → HOL loop). Rejected: HOL-level test programs (runtime `tDefine` pollution, all-or-nothing stuck evaluation) and naive whole-goal instantiation (no premise pruning — fails the milestone's purpose). |
| M1-D3 | Embedded quantifiers | Preprocessing expands ∀/∃ over finitely enumerable types (per genspec: bool, enums, `rf1..rf6`, small words, finite compounds) into explicit conjunctions/disjunctions. Quantifiers over non-enumerable types ⇒ goal not executable ⇒ `Unknown` with reason. Isabelle parity (their codegen executes `enum`-class quantifiers). Bounded-num patterns (`∀n. n < k ⇒ …`) deferred to M5. |
| M1-D4 | Racing primitive | New `ParList` structure in `src/portableML/poly/concurrent/` (Isabelle `Par_List.get_some` semantics: fork all, first `SOME` wins, losers interrupted), built on `Standard_Thread` + interrupt, independent of `Multithreading.max_threads` (which is 1 in interactive sessions, making `Future` unsuitable). Reusable by later meta-tools; sequential fallback included. |

## 3. Minor decisions settled by this plan

1. **Seed policy.** One module-level `Random.generator` created with
   `Random.newgenseed 42.0` at load; successive `refute` calls advance
   it (session-deterministic, Isabelle-like). `qc.seed : int option`
   config: `SOME s` re-seeds a private generator for that call (exact
   reproduction). Selftest always sets a seed.
2. **`default_type` default.** `[``:num``]` **[deviation]** — Isabelle
   defaults to `[]`, which makes `finite_types := false` on a
   polymorphic goal an immediate error; a `num` fallback is the useful
   general behavior. Only reachable when the user turns `finite_types`
   off.
3. **Size convention.** The derived datatype scheme passes `size − 1`
   to *all* constructor arguments (exhaustive_generators.ML:55,103-109
   — the sources' convention; the CPP paper's `i` for non-recursive
   arguments is a paper-vs-source discrepancy). This uniformly covers
   pairs/records too **[deviation]**: Isabelle's hand-written `prod`
   instance passes the un-decremented `d` (Quickcheck_Exhaustive.thy:
   174-181); we treat `prod` as the TypeBase datatype it is in HOL4.
   Size therefore = constructor depth, uniformly.
4. **Verbosity.** `Feedback.register_trace ("Refute", ref, 4)` replaces
   Isabelle's `quiet`/`verbose`/`timing` booleans. Levels: 0 silent
   (results returned, not printed), 1 default (counterexample report),
   2 progress (per-size/card lines, timings), 3 plan dump +
   per-backend detail, 4 per-candidate EVAL tracing.
5. **Backend weights.** `exhaustive` 20, `random` 30 (exhaustive first:
   thesis §7.1 — random never found anything exhaustive missed).
   Kodkod will take 50 (try.ML parity).
6. **`char`/`string`/`word`.** `char` = enumerable finite type of
   cardinality 256 (Isabelle `check_all`-only parity); `string` is
   HOL4's `char list` — the list datatype generator covers it;
   `:'a word` with concrete `dimindex` `n` (via `fcpLib.index_to_num`)
   is a finite numeric type of cardinality 2^n — enumerable when
   2^n ≤ 256, else random draws uniform `n2w k`, exhaustive enumerates
   `0 .. min(size, 2^n − 1)`.
7. **Enumerability bound.** A type is "finitely enumerable" (eligible
   for `check_all`-style complete enumeration, quantifier expansion,
   and function-domain graphs) if its computed cardinality is ≤ 256
   (product types multiply; function types `a→b`: |b|^|a|; the bound
   is checked on the total). The constant lives in one place
   (`Refute_Gen.enum_cap`) and is not user-visible in M1.
8. **Stuck `Split` scrutinee.** If EVAL cannot reduce a case scrutinee
   to constructor form, the candidate path is pruned and
   `match_failures` incremented **[deviation-detail]**: Isabelle lets
   the Match escape to its per-candidate catch (potential cex);
   pruning is the sound direction (completeness loss only, same class
   as `genuine_only`). Stuck `Guard`/`Bind`/`Test` follow Isabelle
   exactly (§6.5).
9. **testutils.** There is no `testutils.test`; the selftest uses
   `tprint`+`require_msg`/`check_result` and
   `diemode := Remember erc` + `exit_count0 erc`.
10. **Assumption use.** `refute_goal (asl, w)` tests
    `asl₁ ⇒ … ⇒ aslₙ ⇒ w` unless `no_assms`; `refute tm` treats the
    frees of `tm` as test variables (universal closure is implicit;
    an explicit outer `∀` prefix is stripped to frees first).
11. **Theory hygiene of caches.** The genspec cache is invalidated via
    `Theory.register_hook` on theory-delta events (new
    types/definitions), keyed by `(thy, name)` of the type operator.

## 4. Deliverable file map

```
src/portableML/poly/concurrent/
  ParList.sig / ParList.sml   -- get_some racing combinator (M1-D4)

src/HolRefute/
  refuteScript.sml            -- theory `refute`: rf1..rf6, thm-set registries
  Refute_Core.sml             -- types, config, backend registry,
                                 preprocessing, monomorphization,
                                 orchestration, reporting
  Refute_Gen.sml              -- genspec derivation from TypeBase,
                                 user + abstract generator registries,
                                 enumeration/cardinality services
  Refute_QC.sml               -- smart plan compiler, plan IR,
                                 exhaustive + random strategies,
                                 compute-substrate interpreter,
                                 backend registrations
  Refute_Cert.sml             -- EVAL certification
  Refute.sig / Refute.sml     -- public API facade
  selftest.sml
  Holmakefile
  README
```

Deferred from PLAN.md §3's file list to M2: `Refute_Eval*` as separate
modules. In M1 the substrate interface (`§6.7`) is declared in
`Refute_QC` and has one instance (compute); M2 splits it into
`Refute_Eval.sig` + per-substrate files without changing the types.
This avoids empty-shell modules while freezing the interface now.

## 5. Support theory (`refuteScript.sml`, part 1)

1. **Finite enum types** `rf1 … rf6`, cardinalities 1–6, via
   `EnumType.define_enum_type` (src/datatype/EnumType.sig:6-20);
   constructor names `rf<N>_<i>` (e.g. `rf3_1, rf3_2, rf3_3`).
   TypeBase entries exported via `enum_type_to_tyinfo` (gives
   nchotomy, case, distinctness — all ≤ 6 constructors, so plain
   `distinct` theorems, no simpfrag special case). Rationale for six:
   Isabelle caps at `finite_5` (quickcheck_common.ML:213-214, prefix
   of a five-element list); one extra is free and future-proofs
   `finite_type_size ≤ 6`.
2. **Theorem-set registries** via `ThmSetData.export_list`
   (ThmSetData.sig:68-75, the quotient.sml:3543-3580 pattern):
   settypes `"refute_simp"`, `"refute_psimp"`, `"refute_unfold"`,
   initial `[]`. M1 defines and persists them (public `export` entry
   points re-exported through `Refute`); their consumers are the MF
   backend (M3) — documented as such in the README.
3. Nothing else. All Nitpick.thy scaffolding (boxes, bisim, ersatz) is
   M3/M4; adding it now would be dead theory content.

Build note: the theory must be buildable by plain `Holmake` in the
directory band from `src/boss` onwards (it will be; its only parents
are `EnumType`'s requirements, i.e. standard `bossLib` ancestry).

## 6. Design

### 6.1 Core types (Refute_Core)

Exactly PLAN.md §3.1 with M1-relevant refinements:

```sml
datatype certainty = Genuine | QuasiGenuine of string list
                   | Potential of string list

type counterexample =
  { backend   : string,
    certainty : certainty,
    bindings  : (term * term) list,   (* free var |-> witness, goal order *)
    evals     : (term * term) list,
    cert      : thm option,           (* |- ~closure, iff certified *)
    scope     : (hol_type * int) list option,  (* NONE in M1 (MF-only) *)
    stats     : (string * int) list } (* tests, match_failures, size,
                                         card, msec — flat, printable *)

datatype outcome =
    Counterexample of counterexample list
  | NoCounterexample                  (* complete enumeration exhausted *)
  | Unknown of string list

type problem = { goal : term, assumptions : term list, evals : term list }

type backend =
  { name : string, weight : int,
    configured : unit -> bool,
    run : config -> problem -> outcome }
```

Notes:
- `NoCounterexample` is returned **only** when every tested
  monomorphic instance was decided by complete enumeration
  (`check_all` everywhere, no potential-cex skips, no match-failure
  prunes); otherwise exhausting the budget yields
  `Unknown ["search space not exhausted"]`. It is reported as "goal
  holds for all tested finite instantiations", never as a theorem.
- Registry: `register_backend : backend -> unit` in a module-level
  alist ordered by `(weight, name)` (try.ML:31-32 ordering);
  re-registration under the same name replaces
  (Quickcheck.add_tester:230 semantics). `Refute_QC` registers
  `exhaustive` and `random` at load.

### 6.2 Config

Typed record + per-field functional updaters + settable global default
(the in-tree `metisTools.parameters`/`update_*` pattern;
metisTools.sig:28-33):

```sml
datatype expectation = ExpectCex | ExpectNone | ExpectUnknown
                     | NoExpectation
datatype substrate_choice = Auto | Compute | Cv | NativeSML

type qc_config =
  { size : int,                    (* 10  — Isabelle default *)
    iterations : int,              (* 100 *)
    depth : int,                   (* 10; reserved: narrowing (M5) *)
    finite_types : bool,           (* true *)
    finite_type_size : int,        (* 3 = use rf1..rf3; clamped to 1..6 *)
    default_type : hol_type list,  (* [``:num``]  [deviation §3.2] *)
    substrate : substrate_choice,  (* Auto ( = Compute until M2) *)
    allow_function_inversion : bool, (* false *)
    use_subtype : bool,            (* false; consumer lands in M2+ *)
    seed : int option,             (* NONE = session generator *)
    smart_quantifier : bool,       (* true  — naive plan when false *)
    optimise_equality : bool }     (* true  — let/case premise opts *)

type config =
  { timeout : real,                (* 30.0 s, whole-call wall clock *)
    backends : string list option, (* NONE = all configured *)
    sequential : bool,             (* false; selftest sets true *)
    genuine_only : bool,           (* false *)
    abort_potential : bool,        (* false *)
    no_assms : bool,               (* false *)
    evals : term list,             (* [] *)
    expect : expectation,          (* NoExpectation *)
    max_counterexamples : int,     (* 1 *)
    tag : string,                  (* "" *)
    qc : qc_config }
```

`default_config : config`; `the_config : config ref` (global default);
`show_config : unit -> unit` pretty-prints field = value lines.
Updaters `upd_size : int -> config -> config` etc. for every field
(mechanical; qc fields get flattened updaters so users never write
record plumbing). The MF sub-record is added in M3 without disturbing
these. `smart_quantifier`/`optimise_equality` mirror Isabelle's config
flags of the same names (exhaustive_generators.ML:41-47, defaults
true) — kept because they are the debugging escape hatch for the plan
compiler.

### 6.3 ParList (portableML)

```sml
signature ParList = sig
  val get_some  : ('a -> 'b option) -> 'a list -> 'b option
  val get_first : ('a -> 'b option) -> 'a list -> 'b option  (* sequential *)
end
```

- `get_some f xs`: fork one `Standard_Thread` per element
  (`{stack_limit = NONE, interrupts = true}`); each writes its result
  into a `Mutex`/`ConditionVar`-protected cell; the first `SOME`
  signals the waiter, which interrupts the remaining threads with the
  `smlTimeout.interruptkill` discipline (interrupt → poll `isActive` →
  `Thread.kill` as last resort; src/AI/sml_inspection/smlTimeout.sml:
  21-33) and returns. If all return `NONE`/raise, returns `NONE`
  (exceptions in workers are swallowed per Isabelle `Par_List`
  first-success semantics — callers wanting reasons run sequentially).
- Singleton and empty lists never fork. `get_first` is the
  deterministic sequential twin (used by `sequential := true`).
- Lives beside `Timeout`/`Standard_Thread`; no dependence on
  `Multithreading.max_threads` (deliberate — interactive sessions have
  `max_threads = 1`, which silently serializes `Future`).
- Test coverage rides in `src/HolRefute/selftest.sml` (a
  parallel-mode section) rather than a new selftest directory in
  portableML — that directory has none today, and inventing its
  test scaffolding is not M1's job.

### 6.4 Generator specifications (Refute_Gen)

```sml
datatype genspec =
    GenDatatype of
      { constrs : (term * hol_type list) list,  (* constructor, arg types *)
        recursive : bool list list,   (* per constr, per arg: in-SCC? *)
        min_size : int list list,     (* per constr, per arg: shortest path *)
        family : hol_type list }      (* mutual-recursion SCC *)
  | GenEnum of term list              (* complete value list, |·| ≤ enum_cap *)
  | GenNum of numkind                 (* Num | Int | Char | Word of int *)
  | GenFun of hol_type * hol_type
  | GenCustom of custom_gen
```

Derivation (`spec_of : hol_type -> genspec`, cached per §3.11):
1. User registry lookup first (`register_generator`), then TypeBase.
2. `TypeBase.fetch` → tyinfo. Datatypes: `constructors_of`; the
   mutual-recursion family is the set of type operators appearing in
   any constructor argument that also have tyinfos sharing the same
   induction theorem (`TypeBasePure.induction_of0` `ORIG`/`COPY`
   sharing marks the SCC). `recursive` = argument type mentions a
   family member. `min_size` per family member by fixpoint iteration
   (the `Old_Datatype_Aux.find_shortest_path` analog: depth of the
   cheapest constructor, where a recursive argument costs the
   argument type's current value + 1, non-recursive arguments cost
   their own genspec's floor, base 0 for non-recursive constructors).
3. All constructors nullary → `GenEnum` (covers records of enums etc.
   only via cardinality, not this clause; records are ordinary
   single-constructor datatypes and need no special case —
   `TypeBase.fields_of` is not consulted in M1).
4. `num`/`int`/`char`/`:'a word` with concrete `dimindex` → `GenNum`
   (int via `intSyntax`; word width via `fcpLib.index_to_num`).
5. Function types → `GenFun (dom, rng)`.
6. `TypeBase.fetch = NONE` (e.g. `real`) or quotient types (detected
   via `ThmSetData.current_data {settype = "quotient"}` — the
   `|- QUOTIENT R abs rep` theorems; abs range gives the type) →
   raise `NoGenerator (ty, reason)`; the strategy converts this to
   `Unknown ["no generator for :real …"]` (quotients get the refined
   message `"quotient type; register a generator"`).
7. **Rejection** (Isabelle parity, exhaustive_generators.ML:190-192):
   a datatype with a *recursive* occurrence under a function arrow in
   some constructor argument gets no exhaustive/random derivation —
   `NoGenerator` with the Isabelle message text. Non-recursive
   function-typed arguments are fine (handled by `GenFun`).

Services exposed to QC and preprocessing:
- `enumerate : hol_type -> term list option` — complete value list if
  cardinality ≤ `enum_cap` (256): enum constants; nullary+finite-arg
  datatype products recursively; word/char/num ranges; function graphs
  `dom → rng` as `⌜(λx. d) (a =+ b) …⌝` `UPDATE` chains
  (`combinSyntax.mk_update`; |rng|^|dom| graphs) — the
  `check_all`/`enum_term_of` analog (Quickcheck_Exhaustive.thy:299-376).
- `cardinality : hol_type -> int option` (same recursion, `NONE` =
  infinite/unknown/over-cap).
- User registries:
  `register_generator : hol_type -> custom_gen -> unit` where
  `custom_gen` supplies optional overrides
  `{enumerate : (int -> term list) option,  (* size-indexed *)
    random : (int -> rng -> term) option}` interpreted by the
  strategies (both `NONE` is illegal);
  `abstract_generator :
     {ty : hol_type, constructors : term list, pred : term option}
     -> unit` — the `quickcheck_generator` analog
  (abstract_generators.ML:29-58): fabricates a `GenDatatype` over the
  pseudo-constructors (result types checked to be `ty` with `TFree`
  arguments; self-recursion supported, mutual not — parity), and when
  `pred = SOME P`, the plan compiler prepends `Guard ⌜P x⌝` right
  after each `Gen x` at that type (the `register_predicate`
  consumption made explicit).

### 6.5 The test plan IR and its semantics (Refute_QC)

```sml
datatype plan =
    Test of term                       (* conclusion *)
  | Gen   of term * plan               (* generate this free variable *)
  | Bind  of term * term * plan option * plan
      (* Bind (v, e, fallback, k): let v = e; fallback = SOME p when v
         has a generator: on stuck e, run p with genuine := false *)
  | Split of term * (term * term list * plan) list
      (* case scrutinee of (constructor, fresh vars, k) list;
         unlisted constructors prune *)
  | Guard of term * plan
  | Prune                              (* premise refuted: no cex here *)
```

**Plan compilation** = the `mk_smart_test_term'` port
(exhaustive_generators.ML:260-315), operating on the preprocessed goal
split by `strip_imp` into `(assms, concl)`:

```
compile concl bound []          = gen_all (frees concl \ bound) (Test concl)
compile concl bound (a :: rest) =
  if optimise_equality andalso a is (l = r) then
    try_eq (l, r) orelse try_eq (r, l) orelse default
  else default

try_eq (lhs, x)  when x is a free not in frees(lhs) ∪ bound:
    gen_all (frees a \ {x})
      (Bind (x, lhs, fallback,  compile concl (frees a ∪ bound) rest))
    -- fallback = SOME (Gen (x, compile concl (frees a ∪ bound) rest))
    --            if x's type has a genspec, else NONE
try_eq (lhs, C a1 … an)  when C is a TypeBase constructor, fully applied:
    gen_all (frees lhs \ bound)
      (Split (lhs, [(C, [v1…vn],
         compile concl (frees lhs ∪ {vs} ∪ bound)
                 ([v1 = a1, …, vn = an] @ rest))]))
default:
    gen_all (frees a \ bound)
      (Guard (a, compile concl (frees a ∪ bound) rest))
```

`gen_all` wraps `Gen` nodes in `Term.add_free_names`-analog order
(`Term.free_vars_lr`). With `smart_quantifier := false` the naive plan
`gen_all (all frees) (Test goal)` is used, with premises folded into
the tested term (Isabelle's `mk_naive_test_term`, ML:257-258).

**Interpreter semantics** (per candidate path; `env` maps generated
vars to ground terms; `genuine : bool` starts true — the exact
`mk_safe_if`/`mk_safe_let_expr` semantics, quickcheck_common.ML:
314-322, exhaustive_generators.ML:235-243):

| node | EVAL of (under env) | outcome |
|---|---|---|
| `Guard (p, k)` | `p` | `F` → prune path; `T` → `k`; stuck → if `genuine_only` prune, else `k` with `genuine := false` |
| `Bind (v, e, fb, k)` | `e` | value `t` → `k` with `env[v↦t]`; stuck → run `fb` with `genuine := false` (or prune if `genuine_only` / `fb = NONE`) |
| `Split (s, brs)` | `s` | reduces to `C ts` with `(C, vs, k) ∈ brs` → `k`, `env[vs↦ts]`; other constructor → prune; stuck → prune + `match_failures++` [§3.8] |
| `Test c` | `c` | `T` → no cex; `F` → **candidate** `(env, genuine)`; stuck → candidate `(env, false)` (or prune if `genuine_only`) |
| `Gen (v, k)` | — | strategy-controlled (below) |
| `Prune` | — | prune |

"EVAL" here is `computeLib.CBV_CONV (the_compset)` on the
env-instantiated term; "stuck" = the result theorem's RHS is not the
expected shape (`T`/`F` for guards/tests, a constructor application
for splits, any ground value for binds) or the conversion raised.
Every executable-fragment check happens *before* running (§6.6), so
stuck means genuinely partial functions — the `Match` analog.

A candidate `(env, genuine)` goes to certification (§6.9). A certified
candidate is a `Genuine` counterexample. An uncertified one is
`Potential [reason]`. Flow on a potential result (with
`genuine_only = false`, `abort_potential = false` — the defaults):
print it (trace ≥ 1), then **continue the same search with
`genuine_only := true` from the current position** — the exact
`with_size`/`test_term_with_cardinality` retry semantics
(quickcheck_common.ML:117-132, 191-206). `abort_potential` returns it
immediately; `genuine_only` never surfaces potentials at all.

### 6.6 Executability check

Before compiling a plan, collect `Term.all_consts` of goal+evals and
require every constant to be either a TypeBase constructor
(`TypeBase.is_constructor`) or to have a nonempty transform list in
`computeLib.listItems (computeLib.the_compset())` (key `(name, thy)`;
note `computeLib.unmapped` alone is insufficient — constants can be
absent from the dict entirely). Failures produce
`Unknown ["not executable: <consts>"]` without running anything —
Isabelle's "Conjecture is not executable" (quickcheck_common.ML:
101-104), made precise. Constants introduced by preprocessing
(quantifier expansion) are checked after that pass.

### 6.7 Strategies and the substrate seam

The exhaustive and random strategies share the plan; they differ only
in how `Gen` nodes are driven.

**Exhaustive** (backend `"exhaustive"`, the default winner):
- CPS enumeration, the derived-instance scheme
  (exhaustive_generators.ML:111-127) as an ML interpreter of genspec:
  `exh : genspec -> int -> (term -> verdict) -> verdict`
  where for `GenDatatype`, at budget `i = 0` yield nothing; else for
  each constructor (in TypeBase order), recursively enumerate the
  arguments left-to-right, **every argument at budget `i − 1`**
  (§3.3), continuation gets `⌜C a₁ … aₙ⌝`. `GenNum Num` enumerates
  `⌜0⌝ … ⌜size⌝` ascending (Quickcheck_Exhaustive.thy:27-45); `Int`
  `−size … size`; words `0 … min(size, 2ⁿ−1)`.
- **check_all**: a `Gen` at an enumerable type (§6.4 `enumerate`)
  iterates the complete list instead, independent of size — the
  per-variable sort-check parity (exhaustive_generators.ML:389-397).
  If *every* `Gen` in the plan is check_all and no prune came from a
  stuck node, exhausting the search space is decisive (feeds
  `NoCounterexample`, §6.1).
- `GenFun (a,b)`: if `a→b` enumerable → complete graph list; else the
  `exhaustive_fun'` port (Quickcheck_Exhaustive.thy:236-254): constant
  functions `⌜λ_. b⌝` for each `b` in rng enumeration, then up to
  `size` `UPDATE` layers, each point/value pair enumerated at the
  component budgets.
- Size loop: `size = 1 .. qc.size` (framework loop,
  quickcheck_common.ML:100-133); plan interpreted fresh per size.

**Random** (backend `"random"`):
- The two-parameter scheme (random_generators.ML:190-272):
  `rnd : genspec -> {budget : int, size : int} -> rng -> term` —
  weighted constructor choice with weights: non-recursive `1`;
  recursive with zero-min-depth args `budget`; recursive needing depth
  `k > 0`: `beyond k budget` = `if budget > k then budget else 0`
  (Quickcheck_Random.thy:199-200). Recursive arguments recurse at
  `budget − 1`, non-recursive at full `size`. Entry point floors the
  budget at the type's `min_size` (ML:249-272's `max l i`). Weighted
  selection via `Random.range` over the weight sum (Paulson LCG,
  src/portableML/poly/Random.sig).
- `GenNum Num`: uniform `0..size` (Quickcheck_Random.thy:95-97); `Int`
  uniform `−size..size` (thy:113-115); `char` uniform over 256;
  words uniform `0..2ⁿ−1`.
- `GenFun`: the `random_fun_aux` port (random_generators.ML:43-64)
  simplified by M1's term-world: draw a default `d`, memoize an
  association list of point draws as the function is *used* — but the
  interpreter never applies functions itself (EVAL does), so M1
  generates the graph eagerly instead: enumerable domain → total
  `UPDATE` chain over a drawn default; non-enumerable domain → chain
  of `size` random points over a random default **[deviation:
  eager instead of lazy memoization — observationally equivalent for
  EVAL-driven testing; the lazy scheme returns with the native
  substrate in M2]**. `allow_function_inversion = false` in M1 rejects
  goals whose *premises* require inverting a generated function
  (documented; flag reserved).
- Iteration loop: per size `1..qc.size`, `iterations` draws
  (framework parity); each draw = one interpreter run where `Gen`
  nodes draw instead of enumerate. Guards prune draws exactly like
  enumeration (a failed draw costs one iteration — Isabelle
  semantics).

**Substrate seam** (frozen now, implemented once):

```sml
type compiled_test =
  { run : {genuine_only : bool, card : int, size : int} -> run_result }
type run_result =
    CexFound of {env : (term * term) list, genuine : bool}
  | Exhausted of {complete : bool}
  | GaveUp of string

type substrate =
  { name : string,
    applicable : problem * plan list -> bool,
    compile : config -> plan list -> compiled_test }
```

`plan list` = one plan per monomorphic instantiation (`card` indexes
it — the `gen_mk_parametric_generator_expr` analog,
quickcheck_common.ML:440-446). M1 registers the single `compute`
substrate (`applicable` = §6.6 check); `Auto` resolves to it.

### 6.8 Preprocessing and monomorphization (Refute_Core)

Per problem:
1. Build `asms ⇒ goal` (per `no_assms`), strip an outer `∀` prefix to
   frees.
2. Normalization rewrites (the `preprocess` set, quickcheck_common.ML:
   241-252, HOL4 names): `NOT_EXISTS_THM`, `NOT_FORALL_THM`,
   `AND_IMP_INTRO`, `FUN_EQ_THM` (extensionality on equations between
   function-typed terms), quantifier-pulling (reversed miniscoping:
   `∃` out of premises to outer `∀`, `∀` out of conclusions —
   `boolTheory`/`quantHeuristics`-free, a fixed small rewrite list
   applied with `Conv.TOP_DEPTH_CONV`), then re-strip `∀`.
3. **Finite quantifier expansion** (M1-D3): bottom-up conversion
   replacing `∀x:τ. P` / `∃x:τ. P` by iterated `∧`/`∨` over
   `enumerate τ` when defined. Remaining binders (also `SELECT`,
   set comprehensions containing binders over infinite types) mark
   the goal non-executable.
4. **Monomorphization**: if type variables remain — with
   `finite_types`: one instance per `rfᵢ`, `i = 1 .. finite_type_size`,
   *all* tyvars mapped to the same `rfᵢ` (the `monomorphic_term`
   rule, quickcheck_common.ML:218-229); without: one instance per
   member of `default_type`. Card index = position (1-based).
5. If the conclusion is an equation whose sides aren't plain
   variables, both sides are added as eval terms
   (`add_equation_eval_terms`, quickcheck_common.ML:335-338).
6. Plan compilation per instance (§6.5).

**(card, size) schedule** (test_term_with_cardinality parity,
quickcheck_common.ML:149-209): if some free variable's type is not
check_all-enumerable (`size_matters`), enumerate all
`(card ∈ 1..n, size ∈ 1..qc.size)` sorted ascending by `card + size`
(stable, lower card first); else each card once at nominal size. The
sequential `get_first` over this schedule stops at the first hit;
per-schedule-entry results feed `stats`.

### 6.9 Certification (Refute_Cert)

Input: original (pre-transformation, pre-expansion) problem closure
`∀x₁…xₙ. body`, candidate `env`, plus eval terms.
1. `EVAL ⌜body[env]⌝`. RHS `F`: proceed. RHS `T`: the candidate is a
   false positive of the transformed pipeline — discard it (counts in
   stats; this is the certification gate doing its job). Stuck: return
   `Potential ["evaluation stuck on: <subterm's head const>"]`.
2. Forward proof: `th1 = EQF_ELIM (EVAL ⌜body[env]⌝)`
   (`⊢ ¬body[env]`); assume the closure, `SPECL` the witnesses, derive
   `F` by `MP (NOT_ELIM th1)`, discharge:
   `⊢ ¬(∀x₁…xₙ. body)` via `NOT_INTRO o DISCH`.
3. Eval terms: `EVAL ⌜e[env]⌝` each; stuck evals render as `?`
   (the `unknown`-display parity, exhaustive_generators.ML:338-343)
   without affecting certainty.
4. Result: `{certainty = Genuine, cert = SOME thm, …}`. There is no
   oracle path and no `mk_oracle_thm` anywhere (D6).

A candidate carrying `genuine = false` from the interpreter is still
run through step 1 — if certification *succeeds*, it is upgraded to
`Genuine` (strictly better than Isabelle, where a Match-tainted cex
stays "potentially spurious" even when real; the papers' hd-map
example is exactly this case).

### 6.10 Orchestration and public API (Refute_Core, Refute)

`Refute.refute : config -> term -> outcome`:
1. Preprocess + monomorphize + compile plans (§6.8); non-executable ⇒
   `Unknown` immediately (with reasons).
2. Select backends: `cfg.backends` ∩ registry ∩ `configured()`,
   weight order.
3. `sequential` ⇒ `ParList.get_first`, else `ParList.get_some`; each
   backend runs under `Timeout.apply (cfg.timeout)`
   (portableML Timeout.sig — wall-clock, `TIMEOUT` exception); first
   `Counterexample` wins, losers interrupted. No winner: merge
   per-backend `Unknown` reasons; `NoCounterexample` wins over
   `Unknown` (it is a decisive answer).
4. Certify / classify (§6.9), assemble report, check `expect`
   (mismatch raises `HOL_ERR` — the selftest driver), return outcome
   (trace ≥ 1 prints the §6.11 report).

Convenience layer (`Refute.sig`):
```sml
val refute        : config -> term -> outcome
val refute_def    : term -> outcome          (* !the_config *)
val refute_goal   : config -> goal -> outcome
val refute_top    : unit -> outcome          (* proofManagerLib.top_goal *)
val quickcheck    : term -> outcome          (* QC backends, default cfg *)
val REFUTE_TAC    : tactic
val register_backend / register_generator / abstract_generator
val export_refute_simp / _psimp / _unfold : string -> unit
val default_config / the_config / show_config / upd_* …
```
`REFUTE_TAC (asl, w)`: run `refute_goal`; `Counterexample` ⇒ raise
`mk_HOL_ERR "Refute" "REFUTE_TAC" (formatted report)` (tactics fail by
`HOL_ERR`; Abbrev.sig:8-10); otherwise behave as `ALL_TAC`
(`Unknown` prints its reasons at trace ≥ 1 and proceeds — a
conjecture guard must not block on inconclusiveness).

### 6.11 Reporting

PLAN.md §3.6 format. Bindings print in goal-variable order; `stats`
appends `(size 3, card 2, 412 tests, 0.4s)`; potential results print
their reasons plus retry hints (`"…continuing search for a genuine
counterexample"` — the Isabelle message flow); `Unknown` lists
reasons one per line. `tag` is appended verbatim (Isabelle parity).
All printing via `Feedback`-respecting `HOL_MESG`-style output gated
on the trace level, so `trace 0` callers get pure values.

## 7. Build and packaging

1. **Holmakefile** (HolSmt pattern, src/HolSmt/Holmakefile):
   `INCLUDES = $(HOLDIR)/src/portableML/poly/concurrent …` as needed;
   `all: $(DEFAULT_TARGETS) selftest.exe`;
   `selftest.exe: selftest.uo` via `$(HOLMOSMLC)`;
   `ifdef HOLSELFTESTLEVEL` → run `selftest.exe` into
   `holrefute-selftest.log` with `$(tee …)`;
   `ifdef HOLBUILD` → `link-to-sigobj` + `$(HOL_LNSIGOBJ)`;
   `ifdef POLY` → `HOLHEAP` over `bossLib` + `wordsLib` (word
   generators and the selftest need words; heap keeps selftest link
   time sane).
2. **Poly gating + sequence**: the directory is Poly-only (threads,
   `ParList`). Wire via `src/parallel_builds/core/Holmakefile`:
   `ifdef POLY` / `INCLUDES += ../../HolRefute` / `endif` (the
   existing `floating-point/native` pattern at lines 26-28). Not
   added to `tools/sequences/*` — parallel_builds is the PLAN-mandated
   entry point and handles selftest tiering (`HOLSELFTESTLEVEL`
   conditionals already structure that file).
3. **ParList** builds inside the existing
   `[poly]src/portableML/poly/concurrent` sequence entry
   (tools/sequences/kernel) — new files there need no sequence change.
4. `tools/h4pedant` clean (no tabs/trailing WS/≥80 cols) from the
   first commit.

## 8. Selftest plan (`selftest.sml`)

Driver: `diemode := Remember erc`, `exit_count0 erc`; a helper
`tc {name, cfg, tm, expect}` = `tprint` + run with
`upd_expect expect cfg` and catch — `expect` mismatches raise, so each
case is one line. Global test config: `sequential := true`,
`qc.seed := SOME 1`, `timeout := 5.0`. Level gating: the full corpus at
`HOLSELFTESTLEVEL ≥ 2` (env read directly, integer/testing pattern);
level 1 runs a smoke subset.

Corpus (each `ExpectCex` case asserts `cert = SOME _` — certification
is the universal oracle; the acceptance list from PLAN.md M1 is
embedded):
1. **Classics**: `REVERSE xs = xs`, `REVERSE (xs ++ ys) = REVERSE xs
   ++ REVERSE ys`-mutations, `ALL_DISTINCT (xs ++ ys) ⇔ ALL_DISTINCT
   xs ∧ ALL_DISTINCT ys`, `nub`-law mutations, arithmetic non-theorems
   (`x − y + y = x` on num, `x ≤ y ∨ y < x`-mutations on int).
2. **Smart-quantifier effectiveness**: `SORTED $≤ xs ⇒ SORTED $≤
   (insert x xs)`-mutations and the `m1 k = SOME v ⇒ …` fmap shape —
   must refute within the default budget (fails without premise
   pruning) — plus a `let`/`case`-plan unit check on the compiled IR.
3. **Genuine/potential**: `hd (xs ++ ys) = if xs = [] then hd ys else
   hd xs`-analog (`HD`) → potential only; `HD (MAP f xs) = f (HD xs)`
   → genuine (upgraded by certification, §6.9); `abort_potential` and
   `genuine_only` behavioral checks.
4. **Polymorphism**: `xs = ys : 'a list`-style goals refuted at `rf1`;
   an `'a`-goal true at card 1 but false at card 2 (exercises the
   card+size schedule); `finite_types := false` fallback to num.
5. **Functions**: a goal with a function variable (`MAP f xs = MAP g
   xs ⇒ f = g`-mutation) — cex displays an `UPDATE` chain.
6. **Finite quantifier expansion**: goal with `∀x:bool` / `∃y:rf2`
   inside the body; and one with `∀n:num` inside → `ExpectUnknown`.
7. **HOL4-specific**: a record-type goal, an 8-bit word goal
   (`w2n (a + b) = w2n a + w2n b`), a quotient-type goal →
   `ExpectUnknown` with the quotient message.
8. **Soundness corpus**: true theorems (`REVERSE (REVERSE xs) = xs`,
   commutativity of `+`, `check_all`-decidable bool/rf goals →
   `NoCounterexample`) — all `ExpectNone`; any cex here fails the
   build.
9. **Registries**: `abstract_generator` over a sorted-list "abstract
   type" stand-in with a characteristic predicate; a
   `register_generator` custom instance.
10. **ParList**: parallel-mode rerun of a corpus slice
    (`sequential := false`) asserting outcome equality with the
    sequential run.

## 9. Implementation order

Dependency-ordered; each step compiles and is exercised before the
next (single PR at the end, but bisectable commits):

1. `ParList` (+ ad-hoc doubles in a scratch selftest until step 10).
2. `src/HolRefute` skeleton: Holmakefile, README, parallel_builds
   wiring, empty-but-building modules.
3. `refuteScript.sml` (rf types, registries).
4. `Refute_Core` types + config + registry + reporting (no
   orchestration yet).
5. `Refute_Gen`: genspec derivation, enumerate/cardinality, floors,
   registries, rejection rules.
6. Preprocessing: normalization, quantifier expansion,
   monomorphization, executability check.
7. Plan compiler (smart-quantifier port) — unit-testable pure
   function: term → plan.
8. Compute-substrate interpreter + exhaustive strategy + schedule
   loop; then random strategy over the same interpreter.
9. `Refute_Cert`; wire the genuine/potential/retry flow.
10. Orchestration (`ParList` + `Timeout` racing), `Refute.sig` facade,
    `REFUTE_TAC`/`refute_goal`, `expect` checking.
11. `selftest.sml` corpus; `bin/build -t --seq=tools/sequences/upto-parallel`;
    h4pedant; fix-ups.

## 10. Acceptance criteria (M1 exit)

- Default-config `Refute.quickcheck` refutes every §8.1–8.2 case with
  `Genuine` + attached `cert`.
- All selftest sections green at `HOLSELFTESTLEVEL=2`; soundness
  corpus produces zero counterexamples.
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  `tools/h4pedant` clean; non-Poly builds unaffected (directory not
  entered).
- No oracle tags anywhere (`Tag`-clean certification theorems).
- The substrate record type (§6.7) compiles with exactly one
  registered instance — the M2 insertion point.

## 11. Risks

- **EVAL throughput** bounds M1 to ~10³–10⁴ candidate steps/sec;
  default budgets (size 10 / 100 iterations / card ≤ 3) keep the
  corpus inside seconds, and M2 exists precisely for the rest. If a
  corpus case is too slow, shrink its per-case config, not the
  defaults.
- **Interrupt safety of racing**: mitigated by confining all forking
  to `ParList` (one audited module, `interruptkill` discipline),
  `sequential` as the selftest default, and the parallel selftest
  section asserting agreement.
- **TypeBase SCC/floor derivation** on exotic datatypes (nested,
  mutual, records-in-records): unit-tested directly in the selftest
  against the zoo (`rose tree`, mutually recursive pair, nested
  `list` recursion) before strategies consume it.
- **Plan-compiler fidelity** to `mk_smart_test_term'`: the pseudocode
  in §6.5 was extracted from source lines 260-315 and is kept
  comment-adjacent in the implementation; the LPAR-18 examples (fmap
  lookup, distinct/zip) are selftest cases with asserted plan shapes.
