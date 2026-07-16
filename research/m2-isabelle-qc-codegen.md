# M2 research: Isabelle Quickcheck's compilation-to-ML / execution path

Subagent research report, 2026-07-16, supporting HolRefute milestone M2
(compiled native-SML testing substrate).
All line references resolve against the Isabelle2025-2 snapshots in
`../source/` (`quickcheck.ML`, `quickcheck_common.ML`,
`random_generators.ML`, `exhaustive_generators.ML`,
`abstract_generators.ML`, `narrowing_generators.ML`,
`Quickcheck_Random.thy`, `Quickcheck_Exhaustive.thy`, `try.ML`).
Notation: `exh:N` = exhaustive_generators.ML line N, `rand:N` =
random_generators.ML, `common:N` = quickcheck_common.ML, `qc:N` =
quickcheck.ML, `narr:N` = narrowing_generators.ML, `QR.thy:N` =
Quickcheck_Random.thy, `QE.thy:N` = Quickcheck_Exhaustive.thy.

Semantics-side material (generator classes, datatype derivation, size
policy, smart-quantifier test-term algorithm, driver option surface) is
covered by the M1 reports in this directory and is only repeated here
where the compilation story needs it.

**Snapshot gaps, stated up front.** The following are *not* in the
snapshots, and nothing below about them goes beyond what the snapshotted
call sites prove: `Code_Runtime` (so `dynamic_value_strict`'s
implementation, its postprocessor `proc`, and the meaning of its trailing
`[]` argument), `Code_Evaluation.thy` (the reflected `term` datatype and
the `term_of` class), `Random.thy` (the concrete `Random.seed` type,
`Random.range/select/select_weight/split_seed`), the `Random_Engine` ML
structure (initial seed, `run`), `HOLogic`'s `mk_ST`/`mk_valtermify_app`
bodies, and the code-target serializers. Where these matter I say what
the call sites let us conclude and what they do not.

---

## 1. End-to-end compiled-execution path

### 1.1 Layering

Per goal, the driver (`Quickcheck_Common.test_term`, common:88–147, or
`test_term_with_cardinality`, common:149–209) calls the tester's
`compile` function **once**:

- `compile ctxt [(t, eval_terms)]` — common:98
  (`cpu_time "quickcheck compilation" (fn () => act (compile ctxt) [(t, eval_terms)])`);
- polymorphic case: `compile ctxt ts` over *all* monomorphic
  instantiations at once — common:176.

The returned `test_fun : bool -> int list -> result` is then invoked
repeatedly, once per size step (`test_fun genuine_only [1, k - 1]`,
common:109) or per (card, size) pair (`test_fun genuine_only
[card, size + 1]`, common:167). **Compilation happens exactly once per
goal-set; nothing is recompiled per size, per cardinality, or per random
iteration.**

### 1.2 Building the test expression (exhaustive tester)

`compile_generator_expr_raw` (exh:469–488):

1. Select the expression builder by config (exh:471–474): `fast` →
   `mk_fast_generator_expr`, `bounded_forall` →
   `mk_bounded_forall_generator_expr`, `full_support` (default true) →
   `mk_full_generator_expr`, else `mk_generator_expr`.
2. `val t' = mk_parametric_generator_expr mk_generator_expr ctxt ts`
   (exh:475) — one closed HOL term covering all instantiations (§5).
   For the default full path each branch has HOL type
   `bool ⇒ natural ⇒ (bool × term list) option`
   (genuine_only, depth; exh:405, 410–411), so `t'` has type
   `natural ⇒ bool ⇒ natural ⇒ (bool × term list) option`.
3. Compile:
   ```
   Code_Runtime.dynamic_value_strict
     (get_counterexample, put_counterexample,
      "Exhaustive_Generators.put_counterexample")
     ctxt (SOME target)
     (fn proc => fn g => fn card => fn genuine_only => fn size =>
       g card genuine_only size |> (Option.map o apsnd o map) proc)
     t' []
   ```
   (exh:477–482), with `target = "Quickcheck"` (exh:467). The result
   `compile` is an ML closure
   `natural -> bool -> natural -> (bool * term list) option`.
4. Wrap (exh:484–487): apply `Quickcheck_Common.post_process_term` to
   each counterexample term when `quickcheck_pretty` (exh:486–487),
   pair with `NONE` (no report — the exhaustive tester produces none),
   and convert the driver's `int list` protocol `[card, size]` to
   `Code_Numeral.natural` (exh:490–495).

### 1.3 Building the test expression (random tester)

`compile_generator_expr_raw` (rand:412–461) has two variants selected by
`Quickcheck.report` (rand:416): reporting (rand:417–440) and plain
(rand:441–460). The plain variant:

- `t' = mk_parametric_generator_expr ctxt ts` (rand:443), branch type
  `bool ⇒ natural ⇒ Random.seed ⇒ (bool × term list) option × Random.seed`
  (rand:377–381) — i.e. the compiled ML value additionally *threads a
  seed* (Data slot type, rand:280–283).
- `Code_Runtime.dynamic_value_strict (get_counterexample,
  put_counterexample, "Random_Generators.put_counterexample") ctxt
  (SOME target) (fn proc => fn g => fn c => fn b => fn s =>
  g c b s #>> (Option.map o apsnd o map) proc) t' []` (rand:444–450),
  `target = "Quickcheck"` (rand:296).
- `fun single_tester c b s = compile c b s |> Random_Engine.run`
  (rand:451) — one *random test* per call; the iteration loop is in the
  driver-side ML: `iterate genuine_only (card, size) j` counts down from
  `iterations = Config.get ctxt Quickcheck.iterations` (rand:414,
  452–459), stopping early on `SOME q`. The reporting variant is the
  same with `iterate_and_collect` folding per-run reports
  (rand:427–439, report datatype rand:393, collection rand:395–407).

### 1.4 The cookie / `put_counterexample` mechanism

Each generator module owns a `Proof_Data` slot holding thunks that
default to `raise Fail ...`:

- exhaustive: 3-tuple slot — counterexample function, batch generator
  list, batch validator list (exh:446–457); getters exh:459–461, setters
  `put_counterexample`/`put_counterexample_batch`/`put_validator_batch`
  = `Data.map o @{apply 3(i)} o K` (exh:463–465).
- random: 2-tuple slot (plain/report) (rand:277–294).
- narrowing: 2-tuple slot (rand-alike) (narr:335–350).

`dynamic_value_strict` receives the triple
`(get, put, "Fully.Qualified.put_name")` (exh:478, rand:446,
narr:472–474/502–504). Code_Runtime's own use of the triple is not
snapshotted, but narrowing_generators contains a *parallel
implementation* of the same cookie protocol for its GHC target which
shows the intended mechanics exactly (narr:290–299): the runtime-built
code is finished off with an ML fragment

```
val _ = Context.put_generic_context (SOME (Context.map_proof (
  <put_ml_name> (fn () => <compiled value expression>))
  (Context.the_generic_context ())))
```

which is executed by the ML compiler (`exec` via `ML_Compiler0.ML`,
narr:206–209); afterwards the caller reads the value back with
`get ctxt' ()` (narr:297–299). I.e.: **the generated ML program's last
act is to call the registered `put` function (by its string name) with a
thunk of the compiled test function, storing it in the context; the
ML-side `get` then extracts it.** That is why the `put_...` functions
must be exported and why their fully qualified names are passed as
strings. The `unit ->` in every slot type (exh:449–451, rand:280–283)
exists because the value is stored as a thunk by that mechanism. (How
`Code_Runtime.dynamic_value_strict` composes code-generator output with
this ML fragment, and what its `proc` postprocessor does, is outside the
snapshots; the wrapper positions at exh:480–482 / rand:448–449 show only
that `proc : term -> term` is mapped over the counterexample terms.)

### 1.5 What the runtime-compiled ML looks like (conceptually)

Combining the term built by `mk_full_generator_expr` (exh:372–405),
`mk_safe_if` (common:314–322), `gen_mk_parametric_generator_expr`
(common:440–446) and the code_printing of `catch_match`
(QR.thy:17–18), the compiled ML for a two-variable goal `P x y` is,
schematically:

```
fn card => fn genuine_only => fn depth =>
  if card = (1 : natural) then
    full_exhaustive_T1 (fn (x, t_x) =>
      full_exhaustive_T2 (fn (y, t_y) =>
        ((if P x y then NONE
          else SOME (true, [t_x (), t_y ()]))
         handle Match =>
           if genuine_only then NONE
           else SOME (false, [t_x (), t_y ()])))
        depth) depth
  else if card = 2 then (* T1', T2' instantiation *) ...
  else NONE
```

where `full_exhaustive_Ti` are the code-generated class instances (CPS
enumerators, QE.thy:23–25 and the derived per-datatype equations,
exh:138–185). The random analog replaces the CPS closures by
state-monad binds `scomp (random T size) (case_prod (fn x => fn t_x =>
...))` ending in `Pair (check, seed)` (rand:311–328, `mk_scomp_split`
rand:321–323, `mk_bindclause` rand:324–325).

### 1.6 Once vs. per-step summary

| artifact | frequency |
|---|---|
| generator instances per datatype (`exhaustive_T`, `random_T`, ...) | once per datatype, at datatype-declaration time (exh:194–211, rand:249–272); persistent code equations |
| test expression + `dynamic_value_strict` (runtime ML compilation) | once per goal-set, covering all cardinalities (common:98, 176) |
| compiled-closure call | once per size step (exhaustive — one call enumerates the whole depth-bounded space, common:109) / once per random iteration (rand:451–456) |
| term reconstruction (`t_x ()` forcing) | only on counterexample return (§2) |

## 2. Term reconstruction: the `(unit -> term)` thunk convention

### 2.1 Values carry their own reconstruction

Both compiled testers use `termifyT T = T × (unit ⇒ Code_Evaluation.term)`
(exh:52, rand:30). The `full_exhaustive` class continuation receives the
pair (QE.thy:23–25); the `random` class returns it (QR.thy:25–26). The
`unit ⇒ term` component is a *lazy reflected-syntax builder* for the
value it accompanies.

In the *generated generator code* for a datatype constructor
`C : T1 ⇒ ... ⇒ Tn ⇒ T`, `mk_full_equations` (exh:138–185) builds, per
candidate, the pair

- value: `C x1 ... xn` (bounds at `2k+1`, exh:168, 181);
- thunk: `λ_:unit. fold App (t_xi ()) (Const (STR ''C'') TYPEREP(T1 ⇒ ... ⇒ T))`
  — literally `Code_Evaluation.App`/`Code_Evaluation.Const` constants
  applied to the constructor's literal name and typerep (exh:169–177),
  wrapped in `absdummy unit` (exh:181), so **the `App` spine is built
  only when the thunk is forced**, and forcing recursively forces the
  argument thunks (`u $ ()` inside the fold, exh:176).

The random side does the same via `HOLogic.mk_valtermify_app c vs
simpleT` inside the state-monad return (rand:222–224; helper body not
snapshotted, but the class type QR.thy:26 and hand-written instances
QR.thy:39–40, 95–97 fix the convention). For function values,
`random_fun` builds the term thunk *imperatively and incrementally*: each
memoized sample point wraps one more `fun_upd $ f_t () $ t1 $ t2 ()`
layer around the constant-function term (rand:43–64, esp. 59, 63).

### 2.2 Where the `term list` in `(bool * term list) option` comes from

The `return` expression of the compiled test term:

- full exhaustive: per free variable of the goal a fresh
  `t_<name> : unit ⇒ term` lambda-bound variable is introduced
  (exh:380–384, bound by the `case_prod` closures at exh:389–397); the
  returned list is
  `[t_x1 (), ..., t_xn ()] @ map mk_safe_term eval_terms`
  (exh:385–388) wrapped as `Some (reflect_bool genuine, list)`
  (exh:345–348);
- plain exhaustive: `map term_of frees @ map mk_safe_term eval_terms`
  (exh:360–362) — eager `term_of` on the value instead of a thunk;
- random: `[Bound i_1 $ (), ...]` forcing the thunk bound by each
  `case_prod` (rand:307, 311–313; eval_terms ignored — `(t, _)`
  rand:298).

Order: frees in `Term.add_frees` order, then eval terms. The driver
reconstructs name bindings by zipping: `chop (length names) ts`, then
`names ~~ ts1` and `eval_terms' ~~ ts2` (common:124–126, 197–199); the
result is stored via `Quickcheck.add_response` (common:144, 189–194).

`mk_safe_term t = catch_match (term_of t) (reflected "unknown")`
(exh:341–343, `mk_unknown_term` exh:338–339); `unknown :: 'a` is
axiomatized and printed as `?` (QE.thy:739–741), so an eval term whose
evaluation raises Match displays as `?`.

### 2.3 Getting back into Isabelle terms

The compiled ML's `term list` is a value of the code-generated
counterpart of the HOL `Code_Evaluation.term` datatype. Two
postprocessing layers are applied on the way back:

1. Code_Runtime's `proc : term -> term` mapped over the list inside the
   wrapper passed to `dynamic_value_strict` (exh:480–482, rand:448–449).
   Its definition is not snapshotted; from the type discipline it is the
   code-runtime term postprocessor and cannot be characterized further
   from these files.
2. `Quickcheck_Common.post_process_term` (common:489–519), pure term
   surgery: `fun_upd` chains are rewritten to `Set.empty`/`insert`/
   `UNIV - _`, `Map.empty`/updates, or re-folded `fun_upd`s for display
   (common:451–487, 499–518). Applied when `quickcheck_pretty`
   (exh:486–487) resp. unconditionally in the batch generator path
   (exh:507–508).

### 2.4 `partial_term_of` (narrowing) — same convention, third variant

Only read for the reconstruction convention (narrowing itself is M5).
The class op maps a *symbolic* `narrowing_term` skeleton plus a type tag
to a reflected term:
`partial_term_of : 'a itself ⇒ narrowing_term ⇒ Code_Evaluation.term`
(narr:35–37). Per datatype, code equations are manufactured as
instantiations of the free theorem `partial_term_of_anything`
(narr:73–91, 106–110):

- constructor case: `Narrowing_constructor i [a1,...,an]` ↦
  `fold App (partial_term_of ai) (Const (STR ''C'') TYPEREP(...))`
  (narr:76–82) — the same `Code_Evaluation.Const`/`App`/literal/typerep
  spine as exh:169–177;
- variable case: `Narrowing_variable p tt` ↦
  `Code_Evaluation.Free (STR ''_'') TYPEREP('a)` (narr:102–105) — an
  *unfilled hole* rendered as `_`.

Registered as default code equations via
`Code.declare_default_eqns_global` (narr:110–113) and hooked on
`Code.datatype_interpretation` (narr:543–544). Takeaway for M2: Isabelle
has three reconstruction modes — eager (`term_of` class), lazy paired
thunk (`unit ⇒ term`), and post-hoc on a symbolic skeleton
(`partial_term_of`) — all funneling into the same reflected-term
datatype identified by constructor-name literal + typerep.

## 3. `catch_match`

**Definition.** An axiomatized identity-shaped constant
`catch_match :: 'a => 'a => 'a` (QR.thy:15) with a code_printing rule
*only for the Quickcheck target*:
`constant catch_match ⇀ (Quickcheck) "((_) handle Match => _)"`
(QR.thy:17–18); `Match` is code_reserved for that target (QR.thy:20–21).
So `catch_match a b` compiles to `(a handle Match => b)` — it exists
solely in generated ML, is logically unsound as an axiom, and is
quarantined in the derived target (§7).

**Placements** (all in the *generated test expression*, none in driver
ML):

1. Around every property test: `mk_safe_if genuine_only none
   (cond, then_t, else_t) genuine =`
   ```
   catch_match (if cond then then_t else else_t genuine)
               (if genuine_only then none else else_t false)
   ```
   (common:314–322). Used for the conclusion check (exh:366, 399;
   rand:311–313) and, in the reporting random variant, per premise
   (rand:358–360). A `Match` raised while evaluating the condition or
   the chosen branch — the signature failure mode of underspecified
   (partially defined) functions in the conjecture — lands in the
   handler.
2. Around equality-premise `let`s: `mk_safe_let_expr` wraps
   `Let t (λx. e genuine)` in `catch_match ... (if genuine_only then
   None else safe false)` (exh:235–243), where `safe false` regenerates
   `x` exhaustively instead of computing it (exh:269–276).
3. Around eval-term reflection: `mk_safe_term` (exh:341–343), fallback
   `unknown` (§2.2).

**The genuine flag.** `mk_return` produces
`Some (reflect_bool genuine, terms)` (exh:345–348); the initial call has
`genuine = true` (exh:314 via `mk_smart_test_term`), and the only
`false` producers are the `else_t false` / `safe false` recovery
branches above. So in `(bool * term list) option`, `SOME (true, ts)` =
counterexample found on a Match-free path; `SOME (false, ts)` =
counterexample found after swallowing a Match — *potentially spurious*.

**Interaction with `genuine_only`.** `genuine_only` is a *runtime
argument of the compiled closure* (lambda at exh:370/405, rand:327–328;
first bool argument in the Data slot types exh:449, rand:280). When
true, every recovery branch collapses to `None`, i.e. Match-tainted
candidates are silently skipped. The driver starts with the configured
value (common:90) and, upon receiving a `SOME (false, ts)` with
`abort_potential` unset, prints the potential counterexample and
*re-enters the same size with `genuine_only := true`* (common:117–132,
esp. 131; cardinality variant restarts from the same enum position,
common:191–206, esp. 205). No recompilation — only the boolean argument
changes.

## 4. Random seeds in generated code

- **Seed type.** Class signature: `random :: natural ⇒ Random.seed ⇒
  ('a × (unit ⇒ term)) × Random.seed` (QR.thy:25–26); ML alias
  `type seed = Random_Engine.seed` (rand:9, 41). The concrete definition
  of `Random.seed` is in `Random.thy` / `Random_Engine`, neither
  snapshotted — the widely stated `natural × natural` **cannot be
  verified from these files** and is deliberately not asserted here.
- **Threading inside generated code** is purely functional state-monad
  plumbing: each variable bind is
  `scomp (random_T size) (case_prod (λx t_x. ...))` (rand:317–325), the
  expression ends in `Pair check seed` (`return`, rand:314, 328), and
  the whole compiled closure has shape `... ⇒ Random.seed ⇒ result ×
  Random.seed` (rand:280–283, 381). Generator instances use the same
  combinators (`∘→` = scomp; QR.thy:38–40, 95–97, 226–231).
- **Exception: function generation.** `random_fun` splits the incoming
  seed (`random_split seed'`, rand:47), returns one half purely, and
  hides the other half in an `Unsynchronized.ref` for by-need sampling
  of the function graph (rand:49–62). Deterministic given the input
  seed, but stateful within one candidate.
- **Initial seed / reproducibility.** The driver never touches a seed:
  `single_tester c b s = compile c b s |> Random_Engine.run` (rand:427,
  451), and the iteration loop passes no seed (rand:452–456). Hence
  `Random_Engine.run` owns the seed across iterations — necessarily
  mutable global state inside `Random_Engine` — but where the initial
  seed comes from, whether it is fixed per session, and whether runs are
  reproducible **cannot be determined from the snapshots**
  (`Random_Engine` is absent). For M2 this is a free design point; the
  only structural commitment Isabelle makes is: compiled code pure in
  the seed, seed continuity across iterations owned by the runtime
  harness.

## 5. The parametric / cardinality mechanism

`gen_mk_parametric_generator_expr` (common:440–446):

```
fun gen_mk_parametric_generator_expr ((mk_generator_expr, out_of_bounds), T) ctxt ts =
  let
    val if_t = Const (If, bool --> T --> T --> T)
    fun mk_if (index, (t, eval_terms)) else_t =
      if_t $ (eq_const natural $ Bound 0 $ mk_number natural index) $
        (mk_generator_expr ctxt (t, eval_terms)) $ else_t
  in absdummy natural (fold_rev mk_if (1 upto (length ts) ~~ ts) out_of_bounds) end
```

i.e. `λcard::natural. if card = 1 then gen₁ else if card = 2 then gen₂
... else out_of_bounds`. Indices are 1-based (common:446). Each
`genᵢ` is the fully monomorphic test expression for the i-th type
instantiation (produced by `instantiate_goals`, common:285–309 — one
variant per default finite type, M1 §5); `out_of_bounds` is a diverging
default of the right type: `λ_ _. None` for exhaustive (exh:410–411),
`λ_ _. Pair None` (seed-passing) for random (rand:379–380, 386–387).

Consequences:

- **One `dynamic_value_strict` call — one runtime ML compilation — per
  goal, regardless of how many type instantiations are enumerated**
  (compile at common:176 vs. per-(card,size) closure calls at
  common:167). The cost of monomorphic multiplication is a chain of
  `natural` equality tests, executed once per closure call.
- The driver's `int list` protocol `[card, size]` (common:109, 167;
  decoded exh:484, 492; rand:438, 458, 466) exists precisely to index
  this dispatch. In the single-goal monomorphic path card is fixed at 1
  (common:109).
- Enumeration order over (card, size) is driver policy, not compiled
  code: all pairs sorted by ascending `card + size`, or size pinned to 0
  when no instantiated type's size matters (common:170–174;
  `size_matters_for`: exh:526 — some type not in sort `check_all`;
  rand:470–474 — some type not among `Enum.finite_1..5`).

## 6. Batch generators / validators

Separate bulk API, registered by the exhaustive module only
(exh:553–554), consumed via `Quickcheck.mk_batch_tester` /
`mk_batch_validator` (qc:253–274; alist slots qc:212–213, 231–232;
`batch_tester` config default set to `exhaustive` at QE.thy:745).
Nothing in the interactive `test_terms` path calls them (qc:295–307).

- `compile_generator_exprs_raw` (exh:497–509): builds
  `mk_generator_expr ctxt (t, [])` per term (plain exhaustive, no
  thunks), packs them into **one HOL list**
  `HOLogic.mk_list \<natural ⇒ term list option\> ts'` (exh:505), and
  compiles the whole list with a single `dynamic_value_strict` call
  (cookie `put_counterexample_batch`, exh:502–503), returning one
  ML function per input term. Note the element type here is
  `natural ⇒ term list option` — no genuine flag and no genuine_only
  argument; the batch API keeps the older, simpler shape (signature
  exh:11, 16–17).
- `compile_validator_exprs_raw` (exh:515–520): same trick with
  `mk_validator_expr` per term — `λdepth. bounded_forall_T1 (λx1. ...
  <if-test> ...) depth` with `none_t = True`, `return = K False`
  (exh:413–428), list type `natural ⇒ bool` (exh:519), cookie
  `put_validator_batch`, postprocessor `K I` (exh:519) since no terms
  come back.
- `bounded_forall` class: `('a ⇒ bool) ⇒ natural ⇒ bool`
  (QE.thy:633–634), datatype equations = conjunction over constructors
  under a size guard (exh:129–136).

Relevance to M2: this is the pattern for **amortizing compilation over N
goals** — one code-generation run for a list of test functions. The
validator variant is also the cheapest possible compiled shape (bool
out, no reconstruction), useful as a fast pre-filter. The
`mk_bounded_forall_generator_expr` wrapper (exh:430–441) shows the cost:
a validator cannot report witnesses, so it fakes the term list with
`Pure.dummy_pattern` reflected constants (exh:433–437).

## 7. Code-generator-proper dependencies vs. quickcheck-specific machinery

### 7.1 Depends on Isabelle's code generator (a HOL4 port must replace or bypass)

1. **Runtime evaluation**: `Code_Runtime.dynamic_value_strict` — turns a
   closed HOL term into a compiled in-process ML value via code
   equations + dictionary translation + ML compilation + the cookie
   protocol (exh:477–482, 501–505, 517–519; rand:420–426, 445–450). Not
   snapshotted; wholly Isabelle.
2. **Code equations as the executability substrate**: generator
   instances are HOL constants whose defining equations are registered
   with `Code.declare_default_eqns` (common:388, rand:182;
   narr:113 `..._global`); executability of the *conjecture itself* also
   rides on its constants' code equations ("Conjecture is not
   executable" when compilation fails, common:137, 181).
3. **Type classes + dictionary translation**: `exhaustive`/
   `full_exhaustive`/`check_all`/`bounded_forall`/`random` are axclasses
   (QE.thy:20–25, 299–301, 633–634; QR.thy:25–26); the compiled
   expression mentions only class constants at concrete types
   (exh:363–364, 389–397; rand:325) and the code generator resolves the
   instances. Instantiation itself needs `Class.instantiation` +
   `prove_instantiation_exit` (exh:202–206, rand:264–271).
4. **Reflected-term infrastructure**: `Code_Evaluation.term/Const/App/
   Free/term_of/valtermify`, `typerep` (used throughout §2). Lives in
   Code_Evaluation.thy / Typerep.thy, not snapshotted.
5. **Unsound-by-design target quarantine**: `Code_Target.add_derived_target
   ("Quickcheck", [(Code_Runtime.target, I)])` (QR.thy:11) — a derived
   target so the unsound printings (`catch_match` QR.thy:17–18;
   `random_fun_aux ⇀ Random_Generators.random_fun` QR.thy:269–276 with
   the explicit "criminal energy … derive False" comment QR.thy:271–273;
   `throw_/catch_Counterexample ⇀` ML exception QE.thy:645–649) never
   contaminate trusted code generation.
6. **`Code_Numeral.natural`** as the executable size/card/index type
   (class signatures above; boundary conversions exh:492–494, rand:467).

### 7.2 Quickcheck-specific and portable (algorithms a HOL4 port keeps)

- The **test-expression construction logic**: smart-quantifier
  premise-by-premise generation, equality let-binding and constructor
  case-splitting (`mk_test_term`, exh:245–315), the `mk_safe_if` /
  `mk_safe_let_expr` guard shapes (common:314–322, exh:231–243), free
  variable ordering and return-list conventions (§2.2).
- The **datatype generator schemata**: per-constructor CPS enumerators
  with uniform depth decrement (exh:91–185), weighted random choice with
  `beyond`-gated recursive constructors and shortest-path size floors
  (rand:190–272; M1 random report §3).
- The **driver policy**: size loop, (card,size) enumeration order,
  genuine-only restart, potential-counterexample messaging
  (common:88–209).
- **`post_process_term`** display cleanup (common:449–519) — pure term
  algorithm, directly portable.
- The **parametric dispatch idea** (§5) and the **batch packing idea**
  (§6).

### 7.3 What M2 must reimplement from scratch — and the shortcut Isabelle itself licenses

The single genuinely missing piece in HOL4 is HOL→SML extraction. But
note what Isabelle's own implementation reveals about how little *logic*
is load-bearing here:

- `define_foundationally = false` is hard-coded (common:54), so
  generator functions are defined as `undefined` constants whose
  "defining" equations are proved by `Skip_Proof.cheat_tac`
  (common:373–389, esp. 381–382) and only *declared as code equations*
  (common:388). The `Function`-package path exists but is dead code
  (common:359–372).
- `catch_match`, `random_fun_aux`, `throw_/catch_Counterexample`,
  `unknown` are all axiomatized constants that exist only to be
  code-printed to ML (QR.thy:15–18, 166–169, 269–276; QE.thy:642–649,
  739).

So the "generators as HOL constants + code equations" layer is already,
in Isabelle, an unverified staging area for ML code. A HOL4 port loses
nothing semantic by **generating SML directly** (as text or via Poly/ML
`PolyML.compiler`-style in-process compilation, or by building the test
function compositionally from SML generator combinators without any
compilation step at all): per-datatype generator structures generated
once from TypeBase, per-goal test functions composed from them. The
pieces that then vanish entirely: class/sort machinery, instantiation
proofs, code equations, dictionary translation, the derived-target
quarantine, the Proof_Data cookie (an ordinary ref or direct value
return suffices), and the `random_aux_primrec` proof scaffolding
(rand:71–183). The pieces that must be re-created: a value↔HOL-term
reflection convention (§2 — the thunk-pairing design is directly
reusable), an executability check with a graceful "not executable"
failure (common:135–137), and the Match-catching discipline (§3) adapted
to however HOL4 specifications map partiality to SML
(e.g. `Empty`/`Match`/custom exceptions from TFL case expansions).

## 8. Throughput-relevant design points

1. **No per-candidate symbolic work.** Candidates are native ML values;
   the property is a compiled ML boolean expression; class dispatch is
   resolved at compile time (dictionaries), not per candidate. The only
   term-level objects touched per candidate are unforced closures: the
   `unit ⇒ term` thunks are built as `absdummy unit <spine>`
   (exh:181), so reflected-term construction cost is paid **only when a
   counterexample is returned** (forcing at exh:388 / rand:307 sits
   inside the `Some`-returning branch of the test).
2. **Enumeration lives inside the compiled code (exhaustive).** One
   closure call per size explores the entire depth-bounded space via the
   CPS `orelse` chain (QE.thy:14–15, exh:126) — no driver round-trips
   per candidate. Per-premise pruning is compiled in: guards are hoisted
   before later variables are generated, and equality premises become
   `let`s or case-splits (exh:260–312), shrinking the enumerated space
   structurally rather than by filtering.
3. **Random: driver-side iteration, compiled-side test.** One compiled
   call per random test (rand:451), looped `iterations` times in ML
   (rand:452–456). Cross-candidate overhead is one closure call +
   `Random_Engine.run` per test.
4. **Compilation amortization**: once per goal-set across all sizes and
   cardinalities (§1.6, §5); batch API amortizes across goals (§6).
   Compilation time is measured and reported separately
   (`"quickcheck compilation"`, common:98, 176) precisely because it is
   the dominant fixed cost.
5. **No timeouts inside generated code.** The only timeout anywhere is
   the driver-level physical wall-clock `Timeout.apply_physical` around
   the whole tester run (qc:282–287, 300) and try.ML's auto wrapper.
   A diverging conjecture inside the compiled closure is only stopped by
   that outer timeout/interrupt — M2 must decide whether to accept the
   same (Poly/ML thread interrupts) or compile in a fuel check.
6. **Cheap degenerate modes**: `fast` swaps option-plumbing for an ML
   exception throw (`Counterexample of term list`, exh:73, thrown/caught
   via code_printing QE.thy:645–649, expression exh:317–336);
   `bounded_forall` validators return bare bools (§6); `check_all` types
   skip the size loop entirely (driver `map (rpair 0)`, common:174).
7. **`genuine_only` as a runtime bool** (§3) means the
   potential→genuine escalation costs zero recompilation.

## 9. Absent-from-snapshots checklist (for M2 planning)

| absent artifact | what we rely on it for | safe conclusion from call sites |
|---|---|---|
| `Code_Runtime` structure | `dynamic_value_strict`, `proc`, `Code_Runtime.target` | cookie triple protocol (§1.4, corroborated by narr:290–319); result is an ML closure of the Data-slot type; nothing about its internals |
| `Code_Evaluation.thy` | `term` datatype, `term_of`/`typerep` classes, `valtermify` | reconstruction convention: `Const literal typerep` + `App` spine + `Free` (§2.1, §2.4) |
| `Random.thy` | seed type, `range/select/select_weight/split_seed` | seed is abstract state threaded functionally; split exists (QR.thy:175) |
| `Random_Engine` ML | `run`, initial seed, reproducibility | seed continuity across iterations is runtime-global (§4); no more |
| `HOLogic` helpers | `mk_ST`, `mk_valtermify_app`, `mk_random` | shapes inferable from class types and hand-written instances only |
| Code target serializers | actual ML text emission | conceptual sketch in §1.5 only |
