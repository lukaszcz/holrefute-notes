# M1 research: random_generators.ML + Quickcheck_Random.thy + abstract_generators.ML

Subagent research report, 2026-07-15, supporting `../PLAN_M1.md`.
Line references resolve against `../source/`.
Saved verbatim from the research session.

---

## 1. The `random` class and instances (Quickcheck_Random.thy)

**Class** (lines 25–26):
```
class random = typerep +
  fixes random :: "natural ⇒ Random.seed ⇒ ('a × (unit ⇒ term)) × Random.seed"
```
So: size parameter is `natural` (Code_Numeral natural), state is `Random.seed`, and the result pairs the *value* with a *term thunk* `unit ⇒ term` (lazy reconstruction of the value as a HOL term). The class requires `typerep` as superclass.

**Instances present in this file** (all use the state-combinator `∘→` = scomp):

- **bool** (39–40): `random i = Random.range 2 ∘→ (λk. Pair (if k = 0 then valtermify False else valtermify True))`. Size ignored; uniform over 2 values.
- **itself** (52–53): `random_itself _ = Pair (valtermify TYPE('a))` — constant, no randomness.
- **char** (67): `random _ = Random.select (Enum.enum :: char list) ∘→ (λc. Pair (c, λu. term_of c))`. Size ignored; uniform over the full `Enum.enum` char list.
- **String.literal** (79): `random _ = Pair (STR '''', λu. term_of (STR ''''))` — always the empty string, no randomness.
- **nat** (95–97): `random_nat i = Random.range (i + 1) ∘→ (λk. Pair (let n = nat_of_natural k in (n, λ_. term_of n)))`. **Distribution: uniform over {0, …, i}** where `i` is the size.
- **int** (113–115): `random i = Random.range (2 * i + 1) ∘→ (λk. Pair (let j = (if k ≥ i then int (nat_of_natural (k - i)) else - (int (nat_of_natural (i - k)))) in (j, λ_. term_of j)))`. **Distribution: uniform over {−i, …, +i}** (2i+1 values; k in [0,2i], mapped k−i with sign split at k ≥ i).
- **natural** (130–133): uniform over {0,…,i}, like nat but staying in `natural`.
- **integer** (148–153): same symmetric scheme as int, over `integer`.
- **fun** (177–186): see §2.
- **set** (217–252): manually written recursive generator, mirroring the datatype scheme:
  ```
  random_aux_set 0 j = collapse (Random.select_weight [(1, Pair valterm_emptyset)])
  random_aux_set (Code_Numeral.Suc i) j =
    collapse (Random.select_weight
      [(1, Pair valterm_emptyset),
       (Code_Numeral.Suc i, random j ∘→ (%x. random_aux_set i j ∘→ (%s. Pair (valtermify_insert x s))))])
  ```
  (lines 224–231), with a `[code]` lemma (233–244) collapsing both cases into one equation using `i - 1` (this is exactly the shape the ML derivation produces for datatypes), and `random_set i = random_aux_set i i` (246). Empty-set/insert term builders: `valterm_emptyset` and `valtermify_insert` defined at 209–213 with `[code_unfold]`.

**NOT in these files:** instances for `prod`, `sum`, `list`. They do not appear anywhere in Quickcheck_Random.thy — they are produced by the datatype instantiation machinery (`instantiate_random_datatype` registered as a datatype-plugin interpretation, random_generators.ML lines 484–488) or live in other theory files not provided. I cannot report their exact definitions from these files.

Support definitions: `collapse f = (f ∘→ id)` :: `('a ⇒ ('a ⇒ 'b × 'a) × 'a) ⇒ 'a ⇒ 'b × 'a` (194–195) — flattens a random-random into random. `beyond k l = (if l > k then l else 0)` (199–200) with lemma `beyond_zero: beyond k 0 = 0` (202–203). Induction rule `random_aux_rec` (254–259) used by the ML derivation. At the end, `hide_const (open) catch_match random collapse beyond random_fun_aux random_fun_lift` (278).

## 2. Function-type instance

**Thy side** (Quickcheck_Random.thy):
- `random_fun_aux` is *axiomatized* (166–169) with type
  `typerep ⇒ typerep ⇒ ('a ⇒ 'a ⇒ bool) ⇒ ('a ⇒ term) ⇒ (seed ⇒ ('b × (unit ⇒ term)) × seed) ⇒ (seed ⇒ seed × seed) ⇒ seed ⇒ (('a ⇒ 'b) × (unit ⇒ term)) × seed`
  and mapped by `code_printing` to the ML function `Random_Generators.random_fun` **only in the derived code target "Quickcheck"** (lines 269–276; the comment at 271–273 explicitly notes this could derive False and is therefore confined to the `Quickcheck` target, set up at line 11 via `Code_Target.add_derived_target ("Quickcheck", [(Code_Runtime.target, I)])`).
- `random_fun_lift f = random_fun_aux TYPEREP('a) TYPEREP('b) (=) Code_Evaluation.term_of f Random.split_seed` (171–175); requires `'a::term_of`, `'b::typerep`.
- Instance: `fun :: ("{equal, term_of}", random) random`, `random i = random_fun_lift (random i)` (177–183). So the domain needs decidable equality and term_of; the codomain needs a random generator.

**ML side** — `random_fun` (random_generators.ML lines 43–64), exact semantics:
1. Draws a default result `(_, t2)` from `random seed` (line 46) — its term thunk `t2` becomes the default body.
2. Splits the remaining seed: `(seed'', seed''') = random_split seed'` (47); `seed'''` is returned to the caller, `seed''` is captured privately.
3. Mutable state (line 49): `Unsynchronized.ref (seed'', [], fn () => Abs ("x", T1, t2 ()))` — a triple of (private seed, memo association list, term thunk; initial term is the constant function `λx. t2 ()`).
4. The returned function `random_fun' x` (50–62): looks up `x` in the memo alist using the supplied `eq` (`AList.lookup (uncurry eq) fun_map x`, line 53). On miss: computes `t1 = term_of x`, draws a fresh `(y, t2)` from the private seed, prepends `(x, y)` to the alist, and **wraps the term thunk**: `f_t' = fn () => fun_upd $ f_t () $ t1 $ t2 ()` (line 59) — i.e. each new sampled point adds one `fun_upd` layer. Updates the ref; returns `y`.
5. `term_fun' () = #3 (! state) ()` (63) — forcing the term thunk *after* the function has been applied during testing yields the **fun_upd chain over the constant default**: `(…((λx. d) (a1 := b1)) … (an := bn))`. `fun_upd` constant built at line 45. So the display term is built incrementally *inside random_fun itself*, in the closure — not by any separate post-processing step.

Return value: `((random_fun', term_fun'), seed''')` (64) — the *outer* seed threading is pure (via seed'''), while the by-need sampling uses the hidden split-off seed and mutable state (deterministic given the initial seed, but stateful).

## 3. Datatype derivation (random_generators.ML)

**Type scheme.** For each (mutually recursive) datatype `T`, an auxiliary `random_aux_T :: natural ⇒ natural ⇒ Random.seed ⇒ (T × (unit ⇒ term)) × Random.seed` — see `random_resultT`/`sizeT`/`random_auxT` (195–198). **Two natural parameters**: `i` (the recursion budget, term `size` = `i::natural`, line 31) and `j` (the fixed size passed to non-recursive/atomic subgenerators, term `size'` = `j::natural`, line 33). `size_pred = i - 1` (32).

**`mk_random_aux_eqs`** (190–247) builds, per type, a right-hand side
`collapse (Random.select_weight [(w1, gen1), …, (wn, genn)]) s` (`mk_select`, 240–244; note recursive constructors sorted before non-recursive by `sort_rec`, 234–236), where each `gen_c` for constructor `c` (`mk_consexpr`, 215–233) is a state-monad chain (`HOLogic.mk_ST`, 225–227): draw each argument, then `Pair (valtermify_app c xs)` (`mk_return`/`mk_valtermify_app`, 223–224) — i.e. **term thunks are built alongside values** by applying `valtermify` app to the (value, thunk) pairs of the arguments; the concrete thunk plumbing is in HOLogic's valtermify combinators, not spelled out here.

**Argument calls** (201–212):
- Atomic (non-recursive-occurrence) type `T`: `random T j` — uses the second parameter `j`, full size (`mk_random_call`, 201), weight contribution `NONE`.
- Recursive occurrence of datatype k, possibly under function types `fTs`: `mk_random_fun_lift fTs (random_aux_k (i - 1) j)` — recursion budget decremented (`size_pred`), wrapped in one `random_fun_lift` per function-argument layer (202–212). Its weight annotation is `SOME size` where `size = Option.map snd (Old_Datatype_Aux.find_shortest_path descr k) |> the_default 0` (210–211) — **the shortest constructor path (minimal depth to a finite value) is computed by `Old_Datatype_Aux.find_shortest_path`**, which is Isabelle datatype-package infrastructure, not defined in these files.

**Weights** (`tk`, lines 228–232):
- Non-recursive constructor: weight `1`.
- Recursive constructor with `k = 0` (max shortest-path over its recursive args = 0, via `fold Integer.max ks 0`, line 221): weight `i` (the current budget).
- Recursive constructor with `k > 0`: weight `Quickcheck_Random.beyond k i`, i.e. **`i` if `i > k`, else `0`** — the constructor is completely disabled (weight 0) until the budget exceeds the minimal depth its recursive arguments need. That is `beyond`'s exact role; definition `beyond k l = (if l > k then l else 0)` (thy 199–200). `select_weight` with weight 0 never picks that entry (rewrite `select_weight_cons_zero` used in the primrec massaging, ML line 82). Since when `i = 0` all recursive weights are 0 (also `beyond_zero`), only non-recursive constructors (weight 1 each, uniform) remain — guaranteeing termination.

**Size floor at the instance level** (`instantiate_random_datatype`, 249–272): the class operation is defined as
`random i = random_aux_T (mk_size_arg k) i` (260–261) where `mk_size_arg k` = `size` if shortest path `l = 0`, else `max l i` (253–257) — i.e. **the recursion budget is floored at the shortest constructor path** so even at tiny sizes a value exists. Note both parameters at top level start from the same `i` (budget possibly maxed-up; `j = i`), matching `random_set i = random_aux_set i i`.

**Definition mechanics** (needed for the port plan only as context): the recursive `random_aux` equations are not definable directly (the `i - 1` form isn't primrec), so `random_aux_specification`/`random_aux_primrec_multi`/`random_aux_primrec` (88–183): define a genuine primrec by cases on `0`/`Code_Numeral.Suc k` (98–99), rewrite with `natural_zero_minus_one`, `Suc_natural_minus_one`, `select_weight_cons_zero`, `beyond_zero` (81–82), then re-derive the single `i - 1` equation via rule `random_aux_rec` (thy 254–259, ML 106–115) and register it as code equation (182). Mutual recursion is handled by tupling into one function `mutual_<name>` plus fst/snd projections (120–158). Weighted choice ML-side constant names: `Random.select_weight`, `Quickcheck_Random.collapse` (240–243).

## 4. compile_generator_expr / testing loop

**Generator expression** (`mk_generator_expr`, 298–329): for goal `t`, abstracts its frees, then builds a term of type `bool ⇒ natural ⇒ Random.seed ⇒ (bool × term list) option × Random.seed` (cf. 381): a `genuine_only :: bool` lambda, a size lambda `n :: natural`, then one `scomp`/`case_prod` bind per variable calling `Quickcheck_Random.random` at that type (317–325), ending in `return check`. `check` is `Quickcheck_Common.mk_safe_if genuine_only none_t (result, none_t, fn genuine => Some (genuine, terms))` (311–313): if the property holds → `None`; if it fails → `Some (genuine_flag, [term thunks forced via Bound i $ ()])` (307). The **genuine flag** is threaded through `mk_safe_if`: the third argument is a function of `genuine`, so potential (non-genuine, i.e. exception-tainted) counterexamples are marked `False`. `mk_safe_if` itself lives in quickcheck_common.ML (not provided), but it is where `catch_match` is inserted: `catch_match` is the axiomatized constant (thy 15) code-printed as `((_) handle Match => _)` (thy 17–18) — **it catches ML `Match` exceptions** (from underspecified functions in the conjecture) **and converts them to the fallback branch** (`none_t`, or a non-genuine counterexample when `genuine_only` is false; exact branch logic is in the unprovided quickcheck_common.ML). Reporting variant `mk_reporting_generator_expr` (331–375) additionally strips premises (`strip_imp`, 342) and returns per-assumption satisfaction lists `(bool list × bool)` (344–360).

**Parametric wrapper**: `mk_parametric_generator_expr` (377–381) folds multiple goals (per cardinality) into one expression taking a `card` index — final compiled type `natural(card) ⇒ bool(genuine_only) ⇒ natural(size) ⇒ seed ⇒ result × seed` matching the Data slots (280–283).

**Compilation & loop** (`compile_generator_expr_raw`, 412–461):
- `iterations = Config.get ctxt Quickcheck.iterations` (414).
- Compiled via `Code_Runtime.dynamic_value_strict (get_counterexample, put_counterexample, "Random_Generators.put_counterexample") ctxt (SOME target) … t' []` (444–450) with `target = "Quickcheck"` (296) — the code generator compiles the expression to ML and stows the closure in the `Data` Proof_Data slot (277–294); the postprocessor `proc` re-certifies the returned counterexample terms (448–449).
- `single_tester c b s = compile c b s |> Random_Engine.run` (451, and 427 for reporting): the compiled value is a **state function `seed ⇒ result × seed`**, and **`Random_Engine.run` supplies the seed and threads it — this implies a global seed inside Random_Engine** (Random_Engine itself is not among the provided files; see §5).
- Plain loop `iterate` (452–456): run up to `j = iterations` times, decrementing; stop early on `SOME q` (counterexample found); return `NONE` after exhausting iterations. **Seed threading between tests is entirely via `Random_Engine.run` per call** — no seed appears in the loop itself. Reporting loop `iterate_and_collect` (428–436) same but folds `collect_single_report` (395–407) into a `Quickcheck.Report` (iterations, raised_match_errors, satisfied_assms, positive_concl_tests; `MatchExc` counted at 399–401, though in this file only `Run` is ever produced — `apsnd Run` at 431).
- Public `compile_generator_expr` (463–468): converts the incoming `[card, size] : int list` to `Code_Numeral.natural` before calling the compiled closure.
- Registration: tester name `"random"` with `size_matters_for` (473–474: size is irrelevant only if all types are among `Enum.finite_1..finite_5`, 470–471), guarded by config flag `quickcheck_random_active` (default false, 482), wired through `Quickcheck_Common.generator_test_goal_terms` (476–477) and `datatype_interpretation` under plugin `quickcheck_random` (484–488).

## 5. Seed management

**What these files establish:** `type seed = Random_Engine.seed` (ML lines 9, 41). Class-level seed type is `Random.seed` (thy 26). Splitting via `Random.split_seed` (thy 175). Execution supplies the seed through `Random_Engine.run` (ML 427, 451). `random_fun` uses `Unsynchronized.ref` for its private memo/seed state (ML 49).

**Not in these files:** the concrete definition of `Random.seed` (it is `natural × natural` in Isabelle's HOL/Random.thy, but that file was not provided — flagging as unverified here), the definition of `Random_Engine.run`, where the initial seed comes from, and whether it is reset per quickcheck invocation (determinism across runs). None of that is determinable from the three provided files; the port plan needs HOL/Random.thy and the ML `Random_Engine` structure (Isabelle Pure/General or HOL/Tools — location not shown here). What *is* clear: the testing loop keeps no seed of its own, so all cross-test seed state is global inside `Random_Engine`.

## 6. abstract_generators.ML — `quickcheck_generator`

- **Syntax** (67–74): `quickcheck_generator <type_const> [predicate: <term>] constructors: <term1>, …, <termn>` — a type constructor, an *optional* predicate (keyword `predicate:`), and a nonempty list of pseudo-constructor terms.
- **Checks** (`check_constrs`, 15–27): each pseudo-constructor's result type must be `Type (tyco, vs)` for the given tyco with all args `TFree`s; also each constructor must literally be a `Const` (`mk_dconstrs`, 38–42, error otherwise). Type variables `vs` taken from the head of the first constructor (36). **No check that the constructors are exhaustive, distinct, or actually generate only valid abstract values — that is the user's obligation.**
- **What it does** (`gen_quickcheck_generator`, 29–58): fabricates a fake single-datatype descriptor `descr = [(0, (tyco, DtTFree vs, constructor dtyps))]` (43–45) — i.e. it *pretends* the abstract type is a datatype freely generated by the given pseudo-constructors — and then runs the standard derivations via `Quickcheck_Common.ensure_sort` with prerequisite sorts `(typerep, term_of)`:
  1. `full_exhaustive` via `Exhaustive_Generators.instantiate_full_exhaustive_datatype` (52–53),
  2. `exhaustive` via `instantiate_exhaustive_datatype` (54),
  3. `random` via `Random_Generators.instantiate_random_datatype` (55).
- **Predicate use** (56–57): if given, the predicate is merely `Quickcheck_Common.register_predicate (t, tyco)` — registered in a table keyed by tyco. **How registered predicates are consumed (filtering generated values or counterexamples) is in quickcheck_common.ML, which was not provided** — these files do not show the consumption site.
- No narrowing instance is derived, only exhaustive/full_exhaustive/random. Restrictions beyond the above: single type constructor per command; recursion is supported only insofar as the fabricated descriptor encodes it (dtyp_of_typ against `[(tyco, vs)]`, line 39, so self-recursive pseudo-constructors map to DtRec correctly; mutual recursion across several abstract types is not expressible).

## 7. Isabelle-only infrastructure dependencies (port-plan flags)

1. **Code generator, load-bearing**: the whole random tester works by *compiling the conjecture to ML* via `Code_Runtime.dynamic_value_strict` (ML 420, 445) with a **derived code target "Quickcheck"** (thy 11) so that the unsound `random_fun_aux ↦ Random_Generators.random_fun` and `catch_match ↦ handle Match` printings (thy 17–18, 269–276) don't contaminate trusted code generation. A HOL4 port has no code generator in this sense; the entire compile path must be replaced (e.g. direct SML-level generators).
2. **`Code_Numeral.natural`**: size/card parameters and the class operation's size argument are `natural` (thy 26; ML 15–18, 467); primrec definitions go through `Code_Numeral.Suc` case-split (ML 98–99) with rewrites `natural_zero_minus_one`, `Suc_natural_minus_one` (81).
3. **term_of / typerep / valtermify machinery**: every generator returns `(value, unit ⇒ term)`; term thunks use `Code_Evaluation.term_of`, `Code_Evaluation.valtermify`, `HOLogic.mk_valtermify_app` (thy 40, 67, 97; ML 224), and `random_fun_lift` demands `'a::term_of` (thy 172). This exists so that *compiled* ML values can be reflected back into logical terms; a HOL4 port that generates terms directly may not need the thunk pairing at all (worth an explicit design decision).
4. **Proof_Data slot + magic string** (`Data`, ML 277–294; `"Random_Generators.put_counterexample"` at 421/446): Code_Runtime's mechanism for retrieving compiled values — Isabelle-specific.
5. **Old_Datatype_Aux**: descriptor format, `interpret_construction` (213), `find_shortest_path` (210, 253), `dtyp_of_typ` (abstract_generators 39) — needs a HOL4 analogue over TypeBase.
6. **Definitional plumbing**: `BNF_LFP_Compat.primrec_simple`, `Class.instantiation`, `Specification.definition`, `Goal.prove_sorry`, simpset machinery (ML 88–183, 262–272) — all Isabelle local-theory infrastructure; in HOL4 the generators would more plausibly be built as SML values, making the entire "prove the recursion equation" layer (random_aux_primrec etc.) unnecessary.
7. **`Unsynchronized.ref`** in `random_fun` (49) and the implicit global seed in `Random_Engine.run` — plain SML refs, portable, but note the determinism question in §5 is unresolved from these files.
8. Missing-from-provided-files list (do not assume): `Random.thy` (seed type, `Random.range`, `Random.select`, `Random.select_weight`, `split_seed` definitions), `Random_Engine` ML structure, `quickcheck_common.ML` (`mk_safe_if`, `ensure_sort`, `register_predicate`, `generator_test_goal_terms`), prod/sum/list random instances, `Quickcheck.iterations`/`Quickcheck.Report` definitions.
