# Quickcheck in Isabelle2025-2 — Complete Implementation Report

*Provenance: source-investigation agent report, 2026-07-14, produced by
reading the Isabelle2025-2 distribution at
`/home/lukasz/.local/opt/Isabelle2025-2`. Stable copies of the cited
sources: `.agent-files/source/`.*

All paths absolute. Source root: `/home/lukasz/.local/opt/Isabelle2025-2`.

## 0. File inventory and load order

Generic engine (logic-independent), loaded very early by `src/HOL/HOL.thy` line 18:
- `src/Tools/quickcheck.ML` — the `Quickcheck` structure (framework, registry, commands, `try` setup).

HOL theory-side support, loaded in this dependency order (`Main.thy` imports `Quickcheck_Narrowing`):
- `src/HOL/Quickcheck_Random.thy` → loads `quickcheck_common.ML`, then `random_generators.ML`.
- `src/HOL/Quickcheck_Exhaustive.thy` (imports `Quickcheck_Random`) → loads `exhaustive_generators.ML`, then `abstract_generators.ML`.
- `src/HOL/Quickcheck_Narrowing.thy` (imports `Quickcheck_Random`) → loads `narrowing_generators.ML`, then `find_unused_assms.ML`.
- Smart generators: `src/HOL/Predicate_Compile.thy` (imports `Random_Sequence` + `Quickcheck_Exhaustive`) loads `src/HOL/Tools/Predicate_Compile/predicate_compile_quickcheck.ML` (among the whole Predicate_Compile suite).

HOL tools directory `src/HOL/Tools/Quickcheck/`:
- `quickcheck_common.ML`, `random_generators.ML`, `exhaustive_generators.ML`, `narrowing_generators.ML`, `abstract_generators.ML`, `find_unused_assms.ML`, `Narrowing_Engine.hs`, `PNF_Narrowing_Engine.hs`.

Documentation: `src/Doc/Isar_Ref/HOL_Specific.thy` lines ~1749–1888 (command + option reference). No dedicated quickcheck manual.

`src/HOL/Library/Code_Test.thy` is a **separate** facility (`test_code` command, code-generator test harness by Andreas Lochbihler). It is not part of quickcheck; its only relation is `datatype (plugins del: code size "quickcheck") yxml_of_term`, illustrating that datatypes carry a `"quickcheck"` plugin family that can be turned off.

---

## 1. File-by-file map

### `src/Tools/quickcheck.ML` — generic framework (`structure Quickcheck : QUICKCHECK`)
Central data structure is a `Generic_Data` 4-tuple `Data` (lines 208–223):
1. testers: `(string * (bool Config.T * tester)) list`
2. batch generators: `(string * (Proof.context -> term list -> (int -> term list option) list)) list`
3. batch validators: `(string * (Proof.context -> term list -> (int -> bool) list)) list`
4. `test_params` (default_type + expect).

Registration functions: `add_tester`, `add_batch_generator`, `add_batch_validator` (lines 230–232, each `Data.map o @{apply 4(n)} o AList.update (op =)`). `active_testers` (234) filters testers whose `bool Config.T` flag is set. `set_active_testers` (241) flips those config flags. All config options are declared lines 163–186. Commands: `quickcheck`, `quickcheck_params` (529–537); `try`/auto integration via `Try.tool_setup` (542–566).

### `quickcheck_common.ML` (`structure Quickcheck_Common`)
Shared machinery used by random + exhaustive (not narrowing's core loop). Key pieces:
- `test_term` (88) — size-increasing loop for a single term; `test_term_with_cardinality` (149) — combined cardinality×size enumeration for finite-type instantiations.
- `mk_safe_if` (314) — the `catch_match` wrapper (central non-termination/exception guard, §2).
- `instantiate_goals` (285), `monomorphic_term` (218), `get_finite_types` (211), `preprocess` (241), subtype lifting (`subtype_preprocess` 264, `register_predicate` 262).
- Datatype-plugin plumbing: `ensure_sort` (407), `ensure_common_sort_datatype` (430), `datatype_interpretation` (434).
- `gen_mk_parametric_generator_expr` (440) — builds the size-indexed dispatch over multiple goals.
- `post_process_term` (489) — reconstructs `fun_upd` chains into sets/cosets/maps/functions.
- `generator_test_goal_terms` (331) — the `tester` implementation shared by random/exhaustive.
- `define_functions` (359) — defines generator constants (currently non-foundationally: `define_foundationally = false`, line 54; uses `Skip_Proof.cheat_tac` + `Code.declare_default_eqns`).

### `random_generators.ML` (`structure Random_Generators`)
`random_fun` (43, function-value generation with memoisation), `instantiate_random_datatype` (249, derives `random` instance via `random_aux`/`select_weight`/`beyond`), `mk_generator_expr` (298) and `mk_reporting_generator_expr` (331), compilation via `Code_Runtime.dynamic_value_strict` + `Random_Engine.run` (412–461). Registers tester `"random"` (config `quickcheck_random_active`, default **false**) and datatype plugin `quickcheck_random` (484–488).

### `exhaustive_generators.ML` (`structure Exhaustive_Generators`)
CPS generator-expression builders: `mk_generator_expr` (350), `mk_full_generator_expr` (372), `mk_fast_generator_expr` (317), `mk_bounded_forall_generator_expr` (430), `mk_validator_expr` (413). Smart-quantifier premise exploitation in `mk_test_term` (245). Instantiators `instantiate_exhaustive_datatype`, `instantiate_full_exhaustive_datatype`, `instantiate_bounded_forall_datatype` (218–226). Registers tester `"exhaustive"` (`quickcheck_exhaustive_active`, default **true**), batch generator + validator, and plugins `quickcheck_full_exhaustive`, `quickcheck_exhaustive`, `quickcheck_bounded_forall` (535–554).

### `narrowing_generators.ML` (`structure Narrowing_Generators`)
`partial_term_of` instance derivation (35–118), narrowing-instance derivation `instantiate_narrowing_datatype` (177), GHC invocation `value`/`run` (216–312), `dynamic_value_strict` (314) via `Code_Thingol.dynamic_value` + `Code_Target.compilation_text` to Haskell, PNF/existential handling, `finitize_functions` (352). Registers tester `"narrowing"` (`quickcheck_narrowing_active`, default **false**) and plugin `quickcheck_narrowing` (541–547).

### `abstract_generators.ML` (`structure Abstract_Generators`)
`quickcheck_generator` command: given a type and a list of constructor constants (and optional predicate), derives `full_exhaustive`, `exhaustive`, `random` instances treating the operations as constructors (29–74). Uses `Quickcheck_Common.ensure_sort` per class.

### `find_unused_assms.ML` (`structure Find_Unused_Assms`)
`find_unused_assms` command: for each theorem drops subsets of premises and re-runs quickcheck (with `abort_potential=true`, `quiet=true`) to detect assumptions whose removal still yields no counterexample; reports maximal superfluous subsets (`check_unused_assms` 37, `find_max_subsets` 30).

### `predicate_compile_quickcheck.ML` (`structure Predicate_Compile_Quickcheck`) — smart generators
Registers testers `"smart_exhaustive"` (`quickcheck_smart_exhaustive_active`, default **true**, compilation `Pos_Generator_CPS`) and `"smart_slow_exhaustive"` (`quickcheck_slow_smart_exhaustive_active`, default false, `Pos_Generator_DSeq`) — lines 415–426. Builds a predicate from the goal (`define_quickcheck_predicate`), runs the predicate compiler in a chosen mode, then enumerates via `Code_Runtime.dynamic_value_strict` on the `"Quickcheck"` target.

---

## 2. The generic framework (`quickcheck.ML`)

### Tester type and registration
```
type tester =
  Proof.context -> bool -> (string * typ) list -> (term * term list) list -> result list
```
Args: context; a `catch_code_errors` bool (true when >1 testers run, so a failing tester is skipped rather than aborting); type instantiations `insts`; and goals as `(term * term list) list` (proposition + `eval` terms). Testers are added with `Quickcheck.add_tester (name, (active_config, tester))`. `active_testers ctxt` returns those whose `active_config` is presently true.

### Result and report types (lines 39–108)
```
datatype report = Report of
 { iterations : int, raised_match_errors : int,
   satisfied_assms : int list, positive_concl_tests : int }

datatype result = Result of
 { counterexample : (bool * (string * term) list) option,   (* bool = genuine? *)
   evaluation_terms : (term * term) list option,
   timings : (string * int) list,
   reports : (int * report) list }
```
`empty_result` (110); accessors `counterexample_of`, `found_counterexample`, `response_of`, `timings_of`; mutable accumulation via `Unsynchronized.ref` and `add_timing`/`add_report`/`add_response`. The **`bool` inside the counterexample is the genuine/potentially-spurious flag**.

### test_params and options
`datatype test_params = Test_Params of {default_type: typ list, expect: expectation}` (188), with `datatype expectation = No_Expectation | No_Counterexample | Counterexample` (157). All other tuning is `Config.T` options (attributes), declared lines 163–186:
`quickcheck_batch_tester` (""), `quickcheck_size` (10), `quickcheck_iterations` (100), `quickcheck_depth` (10), `quickcheck_no_assms` (false), `quickcheck_locale` ("interpret expand"), `quickcheck_report` (true), `quickcheck_timing` (false), `quickcheck_timeout` (30.0), `quickcheck_genuine_only` (false), `quickcheck_abort_potential` (false), `quickcheck_quiet` (false), `quickcheck_verbose` (false), `quickcheck_tag` (""), `quickcheck_use_subtype` (false), `quickcheck_allow_function_inversion` (false), `quickcheck_finite_types` (true), `quickcheck_finite_type_size` (3). Parsing of command args: `parse_test_param` (440), `parse_test_param_inst` (474, handles type instantiations and the `eval` key).

### Test-driving flow
`gen_quickcheck` (500) → `test_goal` (340) → `test_terms` (295). `test_goal` collects locale axioms (`all_axioms_of` 309, `axioms_of`) and Isar assumptions (`Assumption.all_assms_of`, unless `no_assms`), building `proto_goal = Logic.list_implies (assms, raw_goal)`; for locales it either `expand`s (adds axioms as premises) or `interpret`s (applies registration morphisms) per `quickcheck_locale`. `test_terms` (295) disables simplifier tracing, then `Par_List.get_some` runs **all active testers in parallel**, taking the first that yields a counterexample, under an overall `Timeout.apply_physical` of `quickcheck_timeout` seconds (`limit`, 282; on interactive timeout returns NONE with "Quickcheck ran out of time").

### Compilation / evaluation mechanism
Random and exhaustive testers compile generator expressions with **`Code_Runtime.dynamic_value_strict`** targeting the derived code target **`"Quickcheck"`** (registered in `Quickcheck_Random.thy` line 11: `Code_Target.add_derived_target ("Quickcheck", [(Code_Runtime.target, I)])`). The generated ML is executed in-process; results are marshalled back through per-structure `Proof_Data` cookies (`get/put_counterexample`, etc.). Narrowing instead uses `Code_Thingol.dynamic_value` + `Code_Target.compilation_text` to emit Haskell (target `"Haskell_Quickcheck"`) and shells out to GHC (§5).

### Non-termination / exception protection (the `catch_match` mechanism)
`quickcheck_common.ML: mk_safe_if` (314) wraps every conditional test in the axiomatized constant `Quickcheck_Random.catch_match`:
```
Const (catch_match, T→T→T) $ (if cond then then_t else (else_t genuine)) $
                             (if genuine_only then none else else_t false)
```
`catch_match` is code-printed in `Quickcheck_Random.thy` (17–18) to SML `((_) handle Match => _)`. So when evaluating a partial/underspecified function raises the ML `Match` exception, the tester **treats it as a potentially-spurious counterexample** (the second argument, with `genuine=false`), rather than crashing. When `genuine_only` is set the exception branch yields `none` (skip); otherwise it reports a non-genuine counterexample. The reporting generator (`mk_reporting_generator_expr`) counts these as `raised_match_errors`. The exhaustive `fast` tester uses distinct exceptions `throw_Counterexample`/`catch_Counterexample` (Isabelle/HOL axioms code-printed to `raise/handle Exhaustive_Generators.Counterexample`, `Quickcheck_Exhaustive.thy` 642–649).

---

## 3. Random testing (`random_generators.ML`, `Quickcheck_Random.thy`)

### The `random` class
`Quickcheck_Random.thy` line 25:
```
class random = typerep +
  fixes random :: "natural ⇒ Random.seed ⇒ ('a × (unit ⇒ term)) × Random.seed"
```
Each generated value comes paired with a **lazy term reconstruction** `unit ⇒ term` (`Code_Evaluation.term`), so counterexamples can be displayed. Base instances hand-written in the theory: `bool`, `itself`, `char`, `String.literal`, `nat`, `int`, `natural`, `integer` (all via `Random.range`/`Random.select` in the state-combinator monad `∘→`), `set` (`random_aux_set`), and `fun` (§below). `Random.seed` and the PRNG live in `HOL.Random`.

### Deriving generators per datatype
`instantiate_random_datatype` (249). Machinery: `mk_random_aux_eqs` (190) builds auxiliary `random_aux_τ :: natural ⇒ natural ⇒ seed ⇒ ...` recursive equations; constructors are selected with weights via `Random.select_weight` wrapped in `Quickcheck_Random.collapse`; recursion depth uses the size parameter and `Quickcheck_Random.beyond k l = (if l>k then l else 0)` (theory 199) to zero out recursive constructors once the size budget is exhausted, guaranteeing termination. Non-recursive constructors get weight 1; recursive ones weight `beyond k size`. `find_shortest_path` chooses a size floor so a value always exists (`mk_size_arg`, `max l size`). Definitional lifting is done through the `random_aux_rec` induction rule and `random_aux_specification` (160), declaring code equations `[simp, nitpick_simp]`.

### Function values and inversion
`random_fun` (43) plus the axiomatized `random_fun_aux` (theory 166) code-printed to `Random_Generators.random_fun` (a distinguished, *untrusted* target print — comment lines 271–273 note it "with enough criminal energy can be abused to derive False"). It builds a function by lazily extending an association list keyed by argument equality (`AList.lookup (uncurry eq)`), generating fresh random results per new argument, and simultaneously building a `fun_upd`-term for display. `random_fun_lift` (theory 171) lifts a value generator to a function generator; the `fun` instance requires `'a :: {equal, term_of}`.

### Sized generation, premises, iterations, shrinking
Size grows 1..`quickcheck_size` (`with_size` in `quickcheck_common.test_term`, passing `[1, k-1]` as `[card, size]`). For each size, `quickcheck_iterations` random assignments are drawn (`iterate`/`iterate_and_collect`, 452/428). Conditional properties (premises) are handled **only by filtering**: `mk_reporting_generator_expr` (331) nests `mk_safe_if` per premise; assignments failing a premise return `None` (counted in `satisfied_assms`/`positive_concl_tests` in the report). **There is no shrinking** in the random tester. The only "minimisation-like" behaviour is the shared `test_term` loop: on finding a *potentially spurious* counterexample it prints it and continues searching for a *genuine* one (`with_size ... true k`, quickcheck_common lines 120–132) unless `abort_potential`.

---

## 4. Exhaustive testing (`exhaustive_generators.ML`, `Quickcheck_Exhaustive.thy`)

### Type classes (theory 20–25, 299, 633, 639)
```
class exhaustive = term_of +
  fixes exhaustive :: "('a ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list) option"
class full_exhaustive = term_of +
  fixes full_exhaustive :: "('a × (unit ⇒ term) ⇒ (bool × term list) option) ⇒ natural ⇒ ..."
class check_all = enum + term_of + fixes check_all ... and enum_term_of ...
class bounded_forall = fixes bounded_forall :: "('a ⇒ bool) ⇒ natural ⇒ bool"
class fast_exhaustive = term_of + fixes fast_exhaustive :: "('a ⇒ unit) ⇒ natural ⇒ unit"
```
`exhaustive` is CPS: it applies its callback to each value up to the size; the callback returns `Some (genuine, terms)` to signal a counterexample and `None` to continue; results are chained by `orelse` (theory 14). `full_exhaustive` additionally threads the lazy `unit ⇒ term`. `check_all` is the "smart" enumeration for finite `enum` types (no size parameter — enumerates the whole finite domain), used for function domains. `bounded_forall` (returns plain `bool`) backs the batch validator. `fast_exhaustive` is the exception-based fast path.

### Generator-expression builders and fast/full modes
`compile_generator_expr_raw` (469) selects the builder by config precedence:
`quickcheck_fast` → `mk_fast_generator_expr` (317, uses `fast_exhaustive` + `throw_Counterexample`/`catch_Counterexample`, no term reconstruction until a counterexample is thrown — fastest, least info); else `quickcheck_bounded_forall` → `mk_bounded_forall_generator_expr`; else `quickcheck_full_support` (default true) → `mk_full_generator_expr` (372, full term reconstruction, uses `check_all` when the type is in sort `check_all`, else `full_exhaustive`); else `mk_generator_expr` (350, plain `exhaustive`). Post-processing of results by `post_process_term` is controlled by `quickcheck_pretty` (default true). Size interleaving is done by the shared `test_term`/`test_term_with_cardinality` loops (§2), sorting `(card,size)` pairs by `card+size`.

### bounded_forall / batch validators
`mk_validator_expr` (413) produces a `natural ⇒ bool` decision procedure via `bounded_forall`; `compile_validator_exprs` (522) compiles a whole list (batch). Registered as batch generator `"exhaustive"` (`compile_generator_exprs`) and batch validator `"exhaustive"` — these back `find_unused_assms` and other bulk uses.

### Premise exploitation — smart quantifiers (`mk_test_term`, 245)
When `quickcheck_smart_quantifier` (default true), instead of generating all values then filtering, the generator is restructured so premises **prune** the search. `mk_smart_test_term'` (260):
- If a premise is an equality `lhs = Free x` with `x` not yet bound, it binds `x` directly to `lhs` via `mk_let` (avoids enumerating `x`) — `mk_equality_term` (263), gated by `quickcheck_optimise_equality` (default true).
- If a premise is an equality with a **constructor** pattern `x = C args`, it emits a `case` (via `Case_Translation.make_case`) that only continues in the matching branch, generating fresh vars for `args` — (277–295).
- Otherwise `default` (297) enumerates the premise's free vars, then guards `mk_if (¬assm, none, continue)`.
This is *not* the same as the Predicate-Compile smart generators; the truly premise-driven "smart_exhaustive"/`smart_slow_exhaustive` testers come from `predicate_compile_quickcheck.ML` (§below, and enabled by default). The exhaustive tester over functions uses `exhaustive_fun'`/`full_exhaustive_fun'` (theory 239–295) building `fun_upd` chains, and the smarter `check_all`-based scheme for finite domains (`check_all` for `fun`, `mk_map_term`, theory 343–376).

---

## 5. Narrowing (`narrowing_generators.ML`, `Quickcheck_Narrowing.thy`, `*.hs`)

### What is emitted and how
Narrowing compiles the goal to **Haskell** via target `"Haskell_Quickcheck"` (`add_derived_target` of `Code_Haskell.target`, `Quickcheck_Narrowing.thy` 14). `narrowing_generators.ML: dynamic_value_strict` (314) uses `Code_Thingol.dynamic_value` + `Code_Target.compilation_text ctxt "Haskell_Quickcheck" ...`, then `value` (216) writes the generated module (`Code_Target.generatedN`), a hand-written engine module, and a `Main` module invoking `Narrowing_Engine.depthCheck (read potential) (read size) (Generated_Code.value ())`. GHC is invoked via `Isabelle_System.bash_process` with `Code_Haskell.language_params ++ quickcheck_narrowing_ghc_options`; the executable is re-run for each depth 0..size, passing `genuine_only` and depth as argv. **Requires `$ISABELLE_GHC`** to be set (`test_goals` 520 checks `getenv "ISABELLE_GHC"`; otherwise prints a message and returns empty result).

### Engine files
`src/HOL/Tools/Quickcheck/Narrowing_Engine.hs` — the plain (universally quantified) engine, LazySmallCheck-style: `refute`/`ref`/`eval`/`answer` refine `Narrowing_term`s on demand; the `answeri` function catches `ErrorCall ('\0':p)` (a sentinel `marker` string, `Quickcheck_Narrowing.thy` 88–90) meaning "an unrefined symbolic variable was forced" and returns its position for refinement; `PatternMatchFail` is caught and reported as a non-genuine (`known False genuine_only`) counterexample (lines 41–45). `PNF_Narrowing_Engine.hs` — the **Prefix-Normal-Form** engine used when existentials are present; it builds a `Tree` of `Universal`/`Existential` quantifier nodes with cached three-valued truth (`Eval Bool | Unevaluated | Unknown`), supports `∃` (`ExExample`, `alltermlist_of`), and reconstructs a `Counterexample` datatype matching the ML `datatype counterexample` (325).

### partial_term_of and laziness
`class partial_term_of = typerep + fixes partial_term_of :: "'a itself ⇒ narrowing_term ⇒ term"` (theory 68). Instances/code-eqs are auto-derived by `add_partial_term_of` (42) and `add_partial_term_of_code` (93) via `partial_term_of_anything` (theory 71); the `i`-th `Narrowing_constructor` maps to the `i`-th constructor, `Narrowing_variable` maps to `Code_Evaluation.Free "_"`. The `narrowing` class (theory 147) and combinators `cons`/`apply`/`sum` (theory 96–125) express each type as a lazy sum-of-products; `Quickcheck_Narrowing.apply` decrements depth and only expands when `d>0`. Laziness is what gives conditional-premise efficiency: a symbolic variable is only refined when the property actually forces it, so infeasible branches are never enumerated.

### Existentials and functions
`test_term` (451): converts the goal to PNF (`make_pnf_term`, `strip_quantifiers`, `mk_property` wrapping `Ex`→`Quickcheck_Narrowing.exists`, `All`→`all`, theory 156–162). If `quickcheck_allow_existentials` (default true) and existentials present, uses the PNF engine and reconstructs via `mk_terms`/`mk_case_term` (434–449). Function values are handled by `finitize_functions` (352) when `quickcheck_finite_functions` (default true), representing functions with the datatypes `Quickcheck_Narrowing.ffun` (`Constant`/`Update`) and `cfun` (theory 181–200), evaluated by `eval_ffun`/`eval_cfun` and reconstructed by `eval_finite_functions` (392). `overlord` config keeps the temp dir for debugging.

---

## 6. Generator derivation for user datatypes

### Plugin architecture
Derivation hangs off the (old-datatype-compat) BNF/datatype **plugin** hooks. `Quickcheck_Common.datatype_interpretation name (sort, instantiate)` = `BNF_LFP_Compat.interpretation name compat_prefs (ensure_common_sort_datatype ...)` (quickcheck_common 434). `compat_prefs = [BNF_LFP_Compat.Include_GFPs]`. Registered plugin names (via `\<^plugin>\<open>...\<close>`):
- `quickcheck_random` → `instantiate_random_datatype` (random_generators 486).
- `quickcheck_full_exhaustive` → `instantiate_full_exhaustive_datatype`; `quickcheck_exhaustive` → `instantiate_exhaustive_datatype`; `quickcheck_bounded_forall` → `instantiate_bounded_forall_datatype` (exhaustive_generators 536, 550, 539).
- `quickcheck_narrowing` → `instantiate_narrowing_datatype`, plus `Code.datatype_interpretation` for `ensure_partial_term_of`/`_code` (narrowing_generators 541–547).

So every freshly-defined datatype automatically gets `random`, `exhaustive`, `full_exhaustive`, and (if GHC target reachable) `narrowing` + `partial_term_of` instances. `ensure_sort` (quickcheck_common 407) also requires `typerep` and `term_of`, and uses `perhaps_constrain` (398) to compute the needed sort constraints on type arguments; if constraints can't be met the instance is silently skipped.

### Restrictions
`contains_recursive_type_under_function_types` (exhaustive 190, narrowing 173) — datatypes recursive under a function type are **not** given exhaustive/narrowing instances (message printed, thy returned unchanged). `FUNCTION_TYPE` exception guards `mk_aux_call`.

### Abstract / quotient types
`abstract_generators.ML` + `quickcheck_generator` command: user supplies the type constructor, an optional characteristic `predicate:`, and `constructors:` (a list of constants whose result type is the abstract type). `gen_quickcheck_generator` (29) builds a synthetic `Old_Datatype_Aux.descr` treating those constants as constructors, then `ensure_sort` derives `full_exhaustive`, `exhaustive`, `random` (52–55). If a predicate is given it's registered via `Quickcheck_Common.register_predicate` so `use_subtype`/subtype preprocessing can lift conjectures (`subtype_preprocess`, quickcheck_common 264, using `Typedef.get_info` and `Rep_name`).

### Function and finite types
Function types: random via `random_fun`; exhaustive via `exhaustive_fun'`/`full_exhaustive_fun'` or, for finite `enum` domains, the `check_all` scheme (`fun :: (equal,check_all), check_all` instance, theory 343). Finite types for polymorphic goals: `get_finite_types` (quickcheck_common 211) instantiates type vars with `Enum.finite_1..finite_5` (up to `quickcheck_finite_type_size`, default 3) when `quickcheck_finite_types` (default true); these have `check_all` instances (theory 568–629). `instantiate_goals` (285) generates one monomorphised goal per finite type.

---

## 7. Counterexample presentation

- **Value → term reconstruction**: every generator carries a term-builder (`unit ⇒ term` for random/full_exhaustive; `partial_term_of` for narrowing). Counterexample terms are collected into a `term list` and re-associated with the original free-variable names in `Quickcheck.set_response` (quickcheck.ML 124) which `chop`s the list into variable bindings and `eval` results.
- **`eval` terms**: extra terms requested with `eval = [...]` (and the auto-added lhs/rhs of an equational goal, `add_equation_eval_terms`, quickcheck_common 335) are evaluated under the found assignment and shown under "Evaluated terms:" (`pretty_counterex`, quickcheck.ML 385). `mk_safe_term` (exhaustive 341) wraps eval terms in `catch_match` so an undefined eval term shows as `?` (`unknown`) instead of failing.
- **Genuine vs potentially-spurious**: the leading `bool` in the counterexample. `false` means the property's premises/conclusion could not be *decided* (a `Match`/underspecified-function exception was caught), so the counterexample may be spurious. `pretty_counterex` prints "found a counterexample" vs "found a **potentially spurious** counterexample due to underspecified functions" (quickcheck.ML 390–394).
- **abort_potential / genuine_only flow**: In `test_term` (quickcheck_common 100): on `SOME (false, ts)`, if `abort_potential` → return it immediately; else print it and recurse with `genuine_only := true` to keep looking for a genuine one. `genuine_only` (threaded into `mk_safe_if`) makes the generator return `none` on the exception branch, so only genuine counterexamples are ever produced. Narrowing mirrors this in `with_size`/`is_genuine` (narrowing_generators 301–308).

---

## 8. Integration

- **`quickcheck` command** (quickcheck.ML 533): `quickcheck [options] [i]` on a proof state → `gen_quickcheck` → `test_goal (true,true)` → prints via `pretty_counterex`. Programmatic entry `Quickcheck.quickcheck` (510) returns `(bool * (string*term) list) option`.
- **`quickcheck_params`** (529): theory-level persistent option setting (`quickcheck_params_cmd`).
- **auto / Try**: `Try.tool_setup {name="quickcheck", weight=20, auto_option = auto_quickcheck, body=...}` (542) runs with `report:=false, quiet:=true` and `test_goal (false,false)` (non-interactive, no timeout-abort). Returns outcome codes `genuineN`/`noneN`/`unknownN` (`"genuine"`/`"none"`/`"unknown"`, lines 88–90). This is what fires inside the `try` panel and the jEdit auto-quickcheck.
- **`find_unused_assms`** (find_unused_assms.ML 121): diagnostic command; uses `Quickcheck.test_terms` directly with `abort_potential`+`quiet`, parallelised with `Par_List.map`.
- **`quickcheck_generator`** (abstract_generators.ML 67): theory command for abstract types.
- **Mirabelle**: `src/HOL/Tools/Mirabelle/mirabelle_quickcheck.ML` provides a batch-benchmarking action (not read in detail, but it drives `Quickcheck.test_goal`).

---

## 9. Known limitations (from comments and docs)

- **Underspecified / partial functions** (e.g. `undefined`, non-exhaustive pattern matches, `hd []`): produce `Match` exceptions caught by `catch_match`, yielding only *potentially spurious* counterexamples (docs 1770–1772; quickcheck.ML 390). This is the central caveat throughout.
- **Non-executable constants**: if the goal cannot be compiled to code, the tester prints "Conjecture is not executable with Quickcheck-<name>" and returns `empty_result` (quickcheck_common 137, 181; narrowing 483, 515). Smart/predicate-compile tester errors if no suitable mode: "Predicate Compile Quickcheck failed" (predicate_compile_quickcheck 260).
- **Recursion under function types**: no exhaustive/narrowing instance derived (exhaustive 208–211; narrowing 189).
- **`eval` only fully supported by the exhaustive tester** (docs 1779–1781).
- **Narrowing needs GHC** (`$ISABELLE_GHC`); otherwise deactivated with a warning (narrowing 529–534). `exists` hard-wires maximal depth 100 (theory 155–158, FIXME).
- **Trust caveat**: the `Quickcheck` code target and `random_fun_aux` printing are deliberately kept off the trusted code path — "With enough criminal energy this can be abused to derive False" (Quickcheck_Random.thy 271–273).
- **Type-class instances**: a type only gets tested if it (and its arguments) are in the required sorts (`random`/`exhaustive`/`full_exhaustive`/`narrowing`, plus `typerep`, `term_of`); `perhaps_constrain` silently drops derivations when sort constraints are unsatisfiable (quickcheck_common 398–405).
- Several `FIXME` markers: `gen_mk_tester` exception handling (quickcheck.ML 264), decrement-size-by-one in `test_card_size` (quickcheck_common 159), `Long_Name.count name = 2` filter in `find_unused_assms` (77), locale `registrations_of` on `Context.Theory` (quickcheck.ML 370), and `ghc_options` "prefer settings" (narrowing 12).

---

## Key type signatures for a HOL4 reimplementation

- Tester: `Proof.context -> bool -> (string*typ) list -> (term*term list) list -> result list`.
- Random value generator: `natural -> seed -> ('a * (unit -> term)) * seed`.
- Exhaustive: `('a -> (bool*term list) option) -> natural -> (bool*term list) option` (CPS, `orelse`-chained).
- Full exhaustive: `('a*(unit->term) -> (bool*term list) option) -> natural -> (bool*term list) option`.
- Narrowing: `integer -> 'a narrowing_cons` with `Narrowing_cons narrowing_type "(narrowing_term list -> 'a) list"`; combinators `cons`/`apply`/`sum`; `partial_term_of :: 'a itself -> narrowing_term -> term`.
- The exception-guard idiom (`catch_match`) and the `(genuine:bool, terms)` counterexample encoding are the two design decisions most worth replicating.
