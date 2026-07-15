# Nitpick in Isabelle2025-2 — Complete Implementation Report

*Provenance: source-investigation agent report, 2026-07-14, produced by
reading the Isabelle2025-2 distribution at
`/home/lukasz/.local/opt/Isabelle2025-2` (all files listed below).
Stable copies of the cited sources: `.agent-files/source/`.*

All paths are under `/home/lukasz/.local/opt/Isabelle2025-2/`. Sources: `src/HOL/Tools/Nitpick/*.ML` (+ `kodkod.scala`), `src/HOL/Nitpick.thy`, the Kodkodi component `contrib/kodkodi-1.5.7/`, and options in `src/HOL/Tools/etc/options`. Note: `src/Doc/Nitpick/` contains only an (empty) `document/` subdir in this install — there is no `.tex` source; the manual is not shipped here.

Author of essentially all modules: Jasmin Blanchette. The `kodkod.scala` Scala bridge is by Makarius.

Load order (from `Nitpick.thy`, lines 204–218): `kodkod.ML`, `kodkod_sat.ML`, `nitpick_util.ML`, `nitpick_hol.ML`, `nitpick_mono.ML`, `nitpick_preproc.ML`, `nitpick_scope.ML`, `nitpick_peephole.ML`, `nitpick_rep.ML`, `nitpick_nut.ML`, `nitpick_kodkod.ML`, `nitpick_model.ML`, `nitpick.ML`, `nitpick_commands.ML`, `nitpick_tests.ML`. This order reflects the dependency DAG (structures `open` their predecessors).

---

## 1. File-by-file map

**`kodkod.ML`** (structure `Kodkod`, sig `KODKOD`). A complete ML model of the Kodkod/Kodkodi relational logic (FORL): datatypes `formula`, `rel_expr`, `int_expr`, `decl`, `expr_assign`, `tuple`, `tuple_set`, `tuple_assign`, plus `type problem` (`{comment, settings, univ_card, tuple_assigns, bounds, int_bounds, expr_assigns, formula}`). Serializes problems to Kodkodi `.kki` text (`write_problem`, `out_problem`, the `out_f`/`out_r`/`out_i` pretty-printers with a precedence table). Parses Kodkodi solver output (`read_next_problems`, `read_next_outcomes`, `read_next_instance`, `extract_instance`, markers `"*** PROBLEM "`, `"---OUTCOME---"`, `"---INSTANCE---"`). Entry point `solve_any_problem` / `uncached_solve_any_problem` launches the solver (external process or Scala). `datatype outcome = Normal of (int * raw_bound list) list * int list * string | TimedOut of int list | Error of string * int list`. Provides `kodkod_scala : bool Config.T`, `max_arity`, `arity_of_rel_expr`, `problems_equivalent`, `is_problem_trivially_false`. Result caching via `cached_outcome`.

**`kodkod_sat.ML`** (structure `Kodkod_SAT`, sig `KODKOD_SAT`). Table `static_list` of supported SAT backends with their availability kind (`Internal of availability * mode * string list`, `External`, `ExternalV2`). `configured_sat_solvers`, `smart_sat_solver_name`, `sat_solver_spec`. Determines which solvers are actually present (env vars, `KODKODI_JAVA_LIBRARY_PATH` for JNI) and whether incremental mode is required.

**`nitpick_util.ML`** (structure `Nitpick_Util`). General helpers: exceptions `ARG, BAD, TOO_SMALL, TOO_LARGE, NOT_SUPPORTED, SAME`; `datatype polarity = Pos | Neg | Neut`; combinatorics (`n_fold_cartesian_product`, `all_combinations`, `nth_combination`, `all_permutations`, `chunk_list`); `reasonable_power`, `exact_log`, `exact_root` (with `max_exponent = 16384`); `double_lookup`/`triple_lookup` (used everywhere for per-type/per-const option lookup with a default); type helpers; `nat_subscript`; `spying` (writes `$ISABELLE_HOME_USER/spy_nitpick`).

**`nitpick_hol.ML`** (structure `Nitpick_HOL`, ~2440 lines — the largest). All HOL-specific knowledge: the central `type hol_context`; recognizers for every HOL feature (datatypes, codatatypes, quotient types, typedefs, records, rep/abs funcs, constructors/selectors); `box_type`, boxing/uncurrying support; definitional/axiom tables (`const_def_tables`, `const_simp_table`, `const_psimp_table`, `inductive_intro_table`, etc.); `unfold_defs_in_term`; datatype constructor/selector machinery (`data_type_constrs`, `select_nth_constr_arg`, `construct_value`, `discriminate_value`, `coerce_term`); cardinality computation (`card_of_type`, `bounded_card_of_type`, `bounded_exact_card_of_type`); inductive-predicate handling (well-foundedness test, unrolling, "star" trick); axiom generation for typedefs / quotients / codatatype bisimulation. Also the built-in constant tables and the `Data` (Generic_Data) store for registered frac types / codatatypes / ersatz table.

**`nitpick_mono.ML`** (structure `Nitpick_Mono`, sig `NITPICK_MONO`). Monotonicity inference. Single exported function `formulas_monotonic : hol_context -> bool -> typ -> term list * term list -> bool`. Uses an annotated "mtype" calculus (`datatype mtyp = MAlpha | MFun | MPair | MType | MRec`, annotations `Gen|New|Fls|Tru`, annotation atoms, sign variables) reduced to a SAT/constraint problem over `assign_literal`s. Determines whether a given type's cardinality can be treated monotonically (so smaller scopes suffice).

**`nitpick_preproc.ML`** (structure `Nitpick_Preproc`, sig `NITPICK_PREPROC`). The HOL→HOL preprocessor. Single export `preprocess_formulas`. Pipeline (see §2): definitional-axiom collection (`axioms_for_term`), skolemization (`skolemize_term_and_more`), specialization (`specialize_consts_in_term`), boxing (`box_fun_and_pair_in_term`), uncurrying (`uncurry_term`), binary-int conversion, constructor destruction (`pull_out_universal_constrs`, `pull_out_existential_constrs`, `destroy_pulled_out_constrs`), set/`Collect` destruction, equality destruction, quantifier distribution/pushing.

**`nitpick_scope.ML`** (structure `Nitpick_Scope`, sig `NITPICK_SCOPE`). Scope enumeration. `type scope`, `type data_type_spec`, `type constr_spec`. `all_scopes` turns card/max/iter/bits/bisim assignments into an ordered list of concrete `scope`s (`blocks_for_types`, `all_combinations_ordered_smartly`, `scope_from_descriptor`, `repair_card_assigns`). Computes constructor deltas/epsilons, completeness/concreteness/exactness flags, atom-offset table (`offset_table_for_card_assigns`).

**`nitpick_peephole.ML`** (structure `Nitpick_Peephole`, sig `NITPICK_PEEPHOLE`). The `kodkod_constrs` record — ~40 smart constructors (`kk_all`, `kk_and`, `kk_join`, `kk_comprehension`, `kk_n_ary_function`, `kk_nat_less`, …) that build Kodkod AST while doing peephole simplification (`s_and`, `inline_rel_expr`). Also the fixed relation indices for built-ins (`suc_rel`, `nat_add_rel`, `int_less_rel`, `gcd_rel`, `norm_frac_rel`, …), the name pool (`initial_pool`), and the nat/int atom encodings (`atom_for_nat`, `atom_for_int`, `int_for_atom`, `is_twos_complement_representable`).

**`nitpick_rep.ML`** (structure `Nitpick_Rep`, sig `NITPICK_REP`). The representation type `datatype rep = Any | Formula of polarity | Atom of int*int | Struct of rep list | Vect of int*rep | Func of rep*rep | Opt of rep`. Functions to compute cardinalities/arities (`card_of_rep`, `arity_of_rep`, `min_univ_card_of_rep`), choose the "best" rep per HOL type (`best_one_rep_for_type`, `best_opt_set_rep_for_type`, `best_non_opt_set_rep_for_type`, `best_set_rep_for_type`), and `min_rep`/`min_reps` (rep unification), `atom_schema_of_rep`, `type_schema_of_rep`.

**`nitpick_nut.ML`** (structure `Nitpick_Nut`, sig `NITPICK_NUT`). "Nuts" = Nitpick underlying terms — an intermediate language between HOL terms and Kodkod. `datatype nut = Cst | Op1 | Op2 | Op3 | Tuple | Construct | BoundName | FreeName | ConstName | BoundRel | FreeRel | RelReg | FormulaReg`, with op datatypes `cst`, `op1`, `op2`, `op3`. `nut_from_term` (HOL→nut), the representation-assignment pass `choose_reps_for_free_vars` / `choose_reps_for_consts` / `choose_reps_for_all_sels` / `choose_reps_in_nut`, and `rename_free_vars`/`rename_vars_in_nut` (assigns concrete Kodkod relation indices). `structure NameTable`.

**`nitpick_kodkod.ML`** (structure `Nitpick_Kodkod`, ~1900 lines). nut→Kodkod translation. `kodkod_formula_from_nut` (the big recursive translator), bounds construction (`bound_for_plain_rel`, `bound_for_sel_rel`), built-in relation tabulation (`tabulate_built_in_rel`, `bounds_and_axioms_for_built_in_rels_in_formulas`), universe sizing (`univ_card`, `check_arity`, `check_bits`), int bounds (`sequential_int_bounds`, `pow_of_two_int_bounds`), and all declarative datatype axioms: `declarative_axioms_for_data_types` = acyclicity (NFA-based), needed-value, symmetry-breaking, selector/uniqueness/partition axioms.

**`nitpick_model.ML`** (structure `Nitpick_Model`, sig `NITPICK_MODEL`). Model reconstruction: `reconstruct_hol_model` turns Kodkod's `raw_bound list` back into HOL terms (`term_for_rep`, `tuple_list_for_name`, `dest_plain_fun`), postprocessing hooks (`term_postprocessor`, `register_term_postprocessor`), codatatype bisimilarity check (`bisimilar_values`) that yields the `codatatypes_ok` boolean, and pretty-printing of "unrepresentative" (`unrep`/`\<dots>`), unknown (`?`), irrelevant (`_`) values.

**`nitpick.ML`** (structure `Nitpick`, sig `NITPICK`). The orchestrator. `type params`, `datatype mode = Auto_Try | Try | Normal | TPTP`, outcome names `genuineN`, `quasi_genuineN`, `potentialN`, `noneN`, `unknownN`. Main driver `pick_them_nits_in_term` (builds `hol_ctxt`, runs preprocessing, monotonicity, scope enumeration, per-scope Kodkod problem construction `problem_for_scope`, solving loop `solve_any_problem`/`run_batch`/`run_batches`, and model checking `print_and_check_model` with the genuineness computation). `pick_nits_in_subgoal`/`pick_nits_in_term`.

**`nitpick_commands.ML`** (structure `Nitpick_Commands`, sig `NITPICK_COMMANDS`). Isar integration: the `nitpick` and `nitpick_params` outer-syntax commands, the option-defaults table `default_default_params`, `negated_params`, parameter parsing/`extract_params`, and `Try.tool_setup` (auto-Nitpick / `try` integration).

**`nitpick_tests.ML`** (structure `Nitpick_Tests`, `run_all_tests`). Internal unit tests for the rep/nut/kodkod encodings (not part of normal operation).

**`kodkod.scala`** (`object isabelle.nitpick.Kodkod`). In-process Scala driver: runs Kodkodi via its embedded `KodkodiLexer`/`KodkodiParser` (`isabelle.kodkodi.*`), exposed as Scala function `\<^scala>\<open>kodkod\<close>` (`object Fun extends Scala.Fun_String("kodkod")`), plus a `warmup` on `$KODKODI/examples/weber3.kki`.

---

## 2. End-to-end pipeline

Entry: `Nitpick_Commands.pick_nits` → `Nitpick.pick_nits_in_subgoal` (`nitpick.ML:984`) extracts subgoal `i`, its assumptions, and any fixed-free equations (`extract_fixed_frees`, treating `Free = Const` assumptions as a substitution `subst`). → `pick_nits_in_term` wraps everything in `Timeout.apply (timeout + timeout_bonus)` (bonus = 1 s) and catches `TOO_LARGE/TOO_SMALL/Kodkod.SYNTAX/Timeout`. → `pick_them_nits_in_term` (the ~740-line core, `nitpick.ML:199`).

**a. Goal setup.** If `falsify` (default true), `neg_t = orig_t ⟹ False`; else `neg_t = orig_t`. Assumptions used iff `assms`/mode. `merge_type_vars` optionally merges TFrees. Schematic *type* variables are rejected: "Nitpick cannot handle goals with schematic type variables" (`nitpick.ML:299`). Builds all the constant tables (`const_def_tables`, `const_simp_table`, `const_psimp_table`, `const_choice_spec_table`, `inductive_intro_table`, `ground_theorem_table`, `ersatz_table`) and the `hol_ctxt`.

**b. Preprocessing** (`Nitpick_Preproc.preprocess_formulas`, returns `(nondef_ts, def_ts, need_ts, got_all_mono_user_axioms, no_poly_user_axioms, binarize)`). The head chain (`nitpick_preproc.ML:1244`):
`unfold_defs_in_term` → `close_form` → `skolemize_term_and_more hol_ctxt max_skolem_depth` (`max_skolem_depth = 3`) → `specialize_consts_in_term hol_ctxt false 0` → `axioms_for_term hol_ctxt assm_ts`.
`axioms_for_term` is the definitional-axiom collector (recursion depth capped at `axioms_max_depth = 255`): for each constant it decides def vs nondef axioms — class axioms (`is_of_class_const`), constructors (skipped), descriptions `The/Eps/safe_The`, equational funs (simp/psimp), choice-spec funs, abs/rep funcs (with typedef inverse axioms), fixpoint/inductive preds, and user nondef axioms (gated by `user_axioms`). It partitions user nondefs into `mono_nondefs`/`poly_nondefs` (via `Term.hidden_polymorphism`), and returns `got_all_mono_user_axioms` and `no_poly_user_axioms` (these two feed the genuineness test). Adds `special_congruence_axioms` for specialized funcs and `eval_axiom_for_term` for `eval` terms.
Then a per-formula "middle" and "tail":
- `do_middle def`: `binarize? binarize_nat_and_int_in_term` → `box? uncurry_term` → `box? box_fun_and_pair_in_term`.
- `do_tail def`: `destroy_set_Collect` → `destroy_constrs? (pull_out_universal_constrs #> pull_out_existential_constrs)` → `destroy_pulled_out_constrs` → `curry_assms` → `destroy_universal_equalities` → `destroy_existential_equalities` → `simplify_constrs_and_sels` → `distribute_quantifiers` → `push_quantifiers_inward` → `close_form` → `Term.map_abs_vars shortest_name`.
Binary vs unary ints: `binarize` chosen by `may_use_binary_ints`/`should_use_binary_ints` (`binary_int_threshold = 3`); forced by `binary_ints` option. Boxing enabled iff some `box` entry ≠ `SOME false`.
Skolemization (`skolemize_term_and_more`): only positive existentials (`is_positive_existential`), depth-limited, introduces `skolem_prefix`ed constants; also unrolls raw inductive preds encountered (`unrolled_inductive_pred_const`) choosing lfp/gfp (`ubfp_prefix`/`lbfp_prefix`) by polarity.

**c. Monotonicity analysis** (`nitpick.ML:356–424`). For each ground type it computes `is_type_monotonic`: `unique_scope` (all cards fixed to 1) short-circuits; otherwise per-type `mono` override, else `is_type_fundamentally_monotonic` (datatype-not-quotient / number / bit type) OR `is_type_actually_monotonic` = `Nitpick_Mono.formulas_monotonic` run under `tac_timeout`. Result partitions `all_Ts` into `(mono_Ts, nonmono_Ts)`. **Purpose:** monotonic types need only be tried at their maximum cardinality, so Nitpick can *skip* scopes where only a monotonic type's size varies — dramatically fewer scopes. Also computes `finitizable_dataTs` (deep/shallow datatypes that can get a precise finite encoding).

**d. Scope enumeration** (`Nitpick_Scope.all_scopes`, called at `nitpick.ML:886`). A "block" per type holds candidate cardinality rows (`Card T`) and constructor `Max` rows. `card` default `1-10`, `iter` `0,1,2,4,8,12,16,20,24,28`, `bits` `1-10`, `bisim_depth` `9`. Ranges parsed by `int_seq_from_string` ("1-10", "0,1,2"). Monotonic types contribute one shared block (`mono_block = maps block_for mono_Ts`); each nonmonotonic type is its own block. `all_combinations_ordered_smartly` orders scope tuples by a heuristic `cost` (favoring synchronized small equal cards, `sync_threshold = 5`, `linearity = 5`). `max_scopes = 5000`, `distinct_threshold = 1000`. `repair_card_assigns` prunes surely-inconsistent card assignments (a datatype whose constructors can't supply `k` elements — `is_surely_inconsistent_card_assign`), decreasing cards until consistent. `scope_from_descriptor` builds the final `scope = {hol_ctxt, binarize, card_assigns, bits, bisim_depth, data_types, ofs}`; `bits` from `signed_bit`/`unsigned_bit` card; `bisim_depth` from `bisim_iterator` card − 1. No bisection; it's a smart-ordered enumeration truncated at `max_scopes` (overflow reported as `skipped`). Auto-Try caps card ranges to `auto_try_max_scopes = 6`.

**e. FORL/Kodkod translation** (`problem_for_scope`, `nitpick.ML:451`). Per scope: `kodkod_constrs` built (peephole on/off per `peephole_optim`). Representation selection in nut-land: `choose_reps_for_free_vars`, `choose_reps_for_all_sels`, `choose_reps_for_consts` (assigns `rep`s from `nitpick_rep.ML`), then `rename_free_vars` assigns concrete relation indices. `kodkod_formula_from_nut` turns each nut into a `KK.formula`. Bounds: `bound_for_plain_rel`, `bound_for_sel_rel` (uses `need_vals`), plus datatype declarative axioms `declarative_axioms_for_data_types` and built-in-relation bounds/axioms. `univ_card` computed; `check_arity`/`check_bits` guard against too-large universes (`max_arity` from `kodkod.ML`). Int bounds: `sequential_int_bounds` (unary) or `pow_of_two_int_bounds bits main_j0` (binary). Settings per problem: `solver`, `bit_width` (`bits+1`, or 16), `symmetry_breaking` = `kodkod_sym_break` (default 15), `sharing=3`, `flatten=false`, `delay` (unsound problems delayed up to `max_unsound_delay_ms=200` / 2%). Each scope yields up to two problems: a **sound** one (for genuine models) and an **unsound** one (for potential models), tagged by `unsound`.

**f. SAT solving** (`Kodkod.solve_any_problem`, `nitpick.ML:704`). Problems batched (`chunk_list batch_size (!scopes)`, `batch_size` default 50, 1 in debug). `incremental` iff `max(max_potential,max_genuine) ≥ 2`. `max_solutions = max_potential + max_genuine` (clamped to 1 if not incremental). Solver chosen by `Kodkod_SAT.smart_sat_solver_name incremental` when `sat_solver = "smart"`; if a non-incremental solver is requested but incrementality is needed, falls back to `SAT4J`. The Kodkodi process is launched (see §5). Results: sound-sat ⇒ candidate genuine (`con_ps`), unsound-sat ⇒ potential (`lib_ps`); `co_js` optimization drops sound problems whose unsound pendant was UNSAT.

**g. Model reconstruction & genuineness** (`print_and_check_model`, `nitpick.ML:610`). `reconstruct_hol_model` → `(reconstructed_model, codatatypes_ok)`. Then:
```
genuine_means_genuine =
   got_all_user_axioms andalso none_true wfs andalso
   sound_finitizes andalso total_consts <> SOME true andalso codatatypes_ok
```
(`got_all_user_axioms = got_all_mono_user_axioms andalso no_poly_user_axioms`). Output message:
- unsound-SAT model → "**potentially spurious**" (`potentialN`).
- sound-SAT model with `genuine_means_genuine` → "**genuine**" (`genuineN`).
- sound-SAT model without it → "**quasi genuine**" (`quasi_genuineN`), with a "Try again with …" hint listing which options (`user_axioms`, `wf`, `finitize`, `total_consts`, `bisim_depth`) to change; if `poly_nondefs` present, says it cannot guarantee authenticity under polymorphic axioms.
Also hints "forgot a colon"/"forgot a type constraint" (`has_lonely_bool_var`, `has_syntactic_sorts`). Terminal outcomes chosen in `run_batches` (`nitpick.ML:899`): `unknownN` (donno/timeouts), `noneN`, `potentialN`, `genuineN`, `quasi_genuineN`. `expect` param asserts the outcome.

---

## 3. Handling of each HOL feature

**Datatypes.** Recognized via `Ctr_Sugar` (`is_raw_free_datatype`) and typedef info; `data_type_constrs` gives constructors. Encoded with per-constructor discriminant/selector Kodkod relations. Constructor "spec" (`constr_spec` in `nitpick_scope.ML`): `delta`/`epsilon` are the atom range `[delta+j0, epsilon+j0)`, `exclusive`, `total`, `explicit_max`. **Acyclicity constraint: yes** — `nitpick_kodkod.ML` builds a non-deterministic finite automaton over selector edges between mutually-recursive datatypes (`nfa_entry_for_data_type`, `nfa_transitions_for_sel`), computes strongly-connected sub-NFAs (`strongly_connected_sub_nfas` over `Typ_Graph`), and asserts `kk_no (kk_intersect (loop_path_rel_expr …) KK.Iden)` (`acyclicity_axioms_for_data_type`, line 1540). Singly-recursive types are instead handled by cycle-breaking in the *bounds* (`is_data_type_acyclic = {co=false, deep=true}`). Selector/uniqueness/partition axioms: `sel_axioms_for_constr`, `uniqueness_axioms_for_constr`, `partition_axioms_for_data_type` (constructors cover the type and are disjoint). `destroy_constrs` (default true) rewrites `C x = t` into discriminator+selector equations during preprocessing (`pull_out_*_constrs`, `destroy_pulled_out_constrs`).

**Codatatypes.** `is_codatatype` (registered via `register_codatatype`, or raw). Equality is *bisimilarity* up to `bisim_depth`. `codatatype_bisim_axioms` (`nitpick_hol.ML:2027`) uses the special constant `Nitpick.bisim :: bisim_iterator ⇒ 'a ⇒ 'a ⇒ bool` and `bisim_iterator_max`: it asserts `bisim n x y` step relation via constructors/selectors and `bisim bisim_iterator_max x y ⟶ x = y`. Codatatype axioms only added when `max_bisim_depth ≥ 0`. At model time `bisimilar_values` (`nitpick_model.ML`) recomputes bisimilarity to set `codatatypes_ok`; if the depth was too small this becomes false and the model is only "quasi genuine".

**(Co)inductive predicates** (`nitpick_hol.ML`, `fixpoint_kind_of_const`, `is_raw_inductive_pred`). Three strategies:
1. **Well-founded ⇒ fixed-point equation.** `is_well_founded_inductive_pred` runs a termination prover (`Lexicographic_Order.lex_order_tac`, `ScnpReconstruct.sizechange_tac`) under `tac_timeout` on a wf goal built from the intro rules (`wf_constraint_for_triple`, using `Nitpick.wf'`), cached (`wf_cache`, `max_cached_wfs=50`). If proved wf, the predicate is used via its recursion equation (`inductive_pred_axiom` / `raw_inductive_pred_axiom`) — efficient.
2. **Not wf ⇒ unrolling.** `unrolled_inductive_pred_const` introduces an iterator type (`lfp_iterator_prefix`/`gfp_iterator_prefix`) and an `unroll$`-prefixed constant unrolled `iter` times (scope's `iter` cardinality). lfp uses `ubfp` (`conj`), gfp uses `lbfp` (`disj`) approximation, chosen by polarity in skolemization.
3. **The "star" trick** (`star_linear_preds`, default true). For *linear* lfp predicates (`is_linear_inductive_pred_def`) of good type (`is_good_starred_linear_pred_type`), `starred_linear_pred_const` (`nitpick_hol.ML:2243`) rewrites the predicate to `base ∪ step*·base` using reflexive-transitive closure `rtrancl` (`Image` of `rtrancl step_set` over `base_set`) — exact and cheap, avoiding unrolling. Base/step split by `linear_pred_base_and_step_rhss`.

**Recursive functions.** Treated as equational (`is_equational_fun`, `equational_fun_axioms` pulls `simp`/`psimp`/`nitpick_simp` rules or the raw definition, `equationalize_term`). Selectors/`case` handled by `optimized_case_def`. `is_equational_fun_surely_complete` distinguishes total from partial.

**typedefs.** `typedef_info`, `is_pure_typedef`, `is_univ_typedef`, `is_funky_typedef`. `optimized_typedef_axioms` (`nitpick_hol.ML:1974`) asserts `∀a. Rep a ∈ set` (the representing set); `is_abs_fun`/`is_rep_fun` add `Abs_inverse`/`Rep_inverse` (`inverse_axioms_for_rep_fun`). `is_univ_typedef` needs no axiom.

**Quotient types.** `is_quot_type`, `rep_type_for_quot_type`, `equiv_relation_for_quot_type`. `optimized_quot_type_axioms` (`nitpick_hol.ML:1998`) uses the special `Nitpick.Quot` constant and a per-type normalization function (`quot_normal_prefix`): normalization is idempotent, respects the equivalence relation, and `normal x` is related to `x`; `partial` quotients add reflexivity of the relation on selected reps.

**Records.** `is_record_get`/`is_record_update` via `Record` package; `optimized_record_get`/`optimized_record_update` (`nitpick_hol.ML:1617`) rewrite field access/update directly (records are product-like datatypes).

**Type classes / axclasses.** `is_of_class_const` recognizes `OFCLASS`; `axioms_for_term` adds the class definition (`get_class_def`) and, per sort, the `Axclass.get_info` class axioms monomorphized to the ground type (`add_axioms_for_sort`, `nitpick_hol` machinery).

**Schematic type variables.** Rejected outright (goal-level, `nitpick.ML:299`). Schematic *term* variables become Kodkod free relations.

**Integers/nats — binary or Peano?** Both. Default is a **unary/atom (Peano-ish) encoding**: `nat` and `int` are atom sequences with offset; `Suc`/`+`/`<` etc. tabulated as fixed relations (`suc_rel`, `nat_add_rel`, `int_less_rel`, …) via `tabulate_built_in_rel`. When `binarize` is chosen, `binarize_nat_and_int_in_type` maps `nat ↦ unsigned_bit word`, `int ↦ signed_bit word` (the `word` datatype and `unsigned_bit`/`signed_bit` typedecls from `Nitpick.thy`), giving a **two's-complement binary** representation with `bit_width = bits+1` and `pow_of_two_int_bounds`. `bits` default `1-10`, Kodkod `max_bits = 31`. Nat/int are `is_asymmetric_non_data_type` (never boxed, offset shared at `main_j0`).

**Sets / functions (function graphs).** `set` treated as `⇒ bool` throughout (`is_set_like_type`, reps route `set T ↦ T ⇒ bool`). Functions represented as `Vect` (vector, when domain small/complete) or `Func of rep*rep` (function graph as a Kodkod relation) or `Opt` (partial). `best_*_rep_for_type` chooses; `Func (_, Formula Neut)` is the relational/set encoding for `⇒ bool`. `kk_n_ary_function`/`FUNCTION` Kodkod predicate enforces functionality.

**Lambdas (specialization/defunctionalization).** Higher-order arguments are handled by **function specialization** (`specialize_consts_in_term`, default `specialize = true`): a constant applied to static higher-order/ground args gets a fresh `sp$`-prefixed specialized constant with specialized axioms (`specialize_fun_axiom`), plus congruence axioms (`special_congruence_axioms`). This is a form of defunctionalization limited to eligible args (`is_special_eligible_arg`, depth `special_max_depth=20`). Boxing (`box_fun_and_pair_in_term`) additionally wraps functions/pairs in `FunBox`/`PairBox` to control cardinality.

**`bisim_depth` option.** Default 9; sets the `bisim_iterator` cardinality; `−1` disables codatatype support (then codatatype goals can't be genuine).

**`wf` option.** Per-const/global override of the well-foundedness verdict (`SOME true`/`false`/smart). `none_true wfs` is part of the genuineness test — forcing `wf=true` risks unsound results, hence a non-`none_true wfs` gives only "quasi genuine".

---

## 4. Scope / cardinality data model

`type scope = {hol_ctxt, binarize:bool, card_assigns:(typ*int) list, bits:int, bisim_depth:int, data_types:data_type_spec list, ofs:int Typtab.table}` (`nitpick_scope.ML:83`). `card_assigns` gives every ground type a concrete cardinality; `ofs` is the atom-offset table mapping each type to its first atom index in the shared Kodkod universe (`offset_table_for_card_assigns` — types of card 1 and asymmetric types get no distinct atoms; equal-card non-datatypes can share offsets). `data_type_spec = {typ, card, co, self_rec, complete:(bool*bool), concrete:(bool*bool), deep, constrs}`; `constr_spec = {const, delta, epsilon, exclusive, explicit_max, total}`.

- **`mono` types sharing cardinality:** all monotonic types are lumped into one shared "block" (`mono_block`), so they don't multiply the scope count; only their max card is used.
- **`box` types:** function/pair types can be boxed (`box_type`, `should_box_type`) into `fun_box`/`pair_box` datatypes so they get their own controllable cardinality; `repair_cards_assigns_wrt_boxing_etc` propagates `card` assignments to matching boxed types.
- **How many scopes by default:** the Cartesian product of all per-type card/iter/bits/bisim ranges, smart-ordered and truncated to `max_scopes = 5000`; `distinct` applied when ≤ `distinct_threshold = 1000`. Auto-Nitpick caps to `auto_try_max_scopes = 6` per range and `auto_try_max_scopes = 6` overall block cap.
- **Timeouts:** one global `timeout` (default 30 s) via `Timeout.apply (timeout + 1 s)`; a per-tactic `tac_timeout` (default 0.5 s) for monotonicity and wf checks; Kodkod gets the *remaining* time (`deadline − now`, minus `fudge_ms=250` for the external process). There is no separate per-scope timeout — scopes share the global deadline, checked via `check_deadline`.

---

## 5. Kodkod interface

**Emitted format:** Kodkodi's textual `.kki` problem language (NOT a binary format), produced by `Kodkod.write_problem` in `kodkod.ML` (header comment + `settings`, `univ: u<n>`, `bounds …`, `int_bounds: …`, `solve <formula>;`). Relations named `s<j>`/`r<j>`/`m<n>_<j>`, atoms `A<j>`, atom sequences `u<k>@<j0>`.

**Two launch paths** (`uncached_solve_any_problem`, `kodkod.ML:962`), selected by the system option **`kodkod_scala`** (default **false**) exposed as `KK.kodkod_scala : bool Config.T`:
1. **External process (default, or when `overlord`):** writes `$ISABELLE_TMP/kodkodi<serial>.kki` and runs
   `cd <tmp>; "$KODKODI/bin/kodkodi" -max-msecs <t> [-solve-all] -max-solutions <n> [-max-threads <k>] < …kki > …out 2> …err`
   via `Isabelle_System.bash`, then parses stdout. Temp files removed unless `overlord`.
2. **Isabelle/Scala integration (`kodkod_scala = true`):** encodes `(timeout,(solve_all,(max_solutions,(max_threads,kki))))` as YXML and calls the Scala function `\<^scala>\<open>kodkod\<close>` (`kodkod.scala`, `object Kodkod.Fun`), which runs Kodkodi *in-process* through its embedded ANTLR `KodkodiLexer`/`KodkodiParser` from package `isabelle.kodkodi` (no subprocess), returning `(rc, out, err)`. A `warmup()` runs `weber3.kki` at session init (`Kodkod.Handler`).

`max_threads` defaults from system option **`kodkod_max_threads`** (0 ⇒ platform max). Return codes: `rc=0`/instances ⇒ `Normal`; `rc=2` ⇒ `TimedOut`; `rc=130` ⇒ interrupt; else `Error`. Results cached in `cached_outcome`.

**Kodkodi component:** `contrib/kodkodi-1.5.7/`, with `etc/settings` defining `KODKODI`, `KODKODI_VERSION=1.5.7`, `KODKODI_JAR`, `KODKODI_JNI`, `KODKODI_CLASSPATH` (`antlr-runtime-3.1.1.jar`, `kodkod-1.5.jar`, `kodkodi-1.5.7.jar`, `sat4j-2.3.jar`), and `KODKODI_JAVA_LIBRARY_PATH` (JNI native libs per platform, added to `LD_LIBRARY_PATH`/`JAVA_LIBRARY_PATH`/`PATH`).

**Bundled SAT backends** (`kodkod_sat.ML` `static_list`): pure-Java `SAT4J` (`DefaultSAT4J`) and `SAT4J_Light` (`LightSAT4J`) — always available, incremental; JNI-native `Lingeling_JNI`, `CryptoMiniSat_JNI` (batch), `MiniSat_JNI` (incremental) — available iff the JNI lib dir exists. Also configurable external executables via env homes: `CryptoMiniSat`, `MiniSat`, `zChaff`, `RSat`, `Riss3g`, `BerkMin`, `BerkMin_Alloy` (`CRYPTOMINISAT_HOME`, `MINISAT_HOME`, `ZCHAFF_HOME`, `RSAT_HOME`, `RISS3G_HOME`, `BERKMIN_HOME`, `BERKMINALLOY_HOME`, `BERKMIN_EXE`). `smart` picks the first available (incremental if needed). In practice the shipped default is **SAT4J** (only it and SAT4J_Light are guaranteed present).

---

## 6. All user options (defaults from `nitpick_commands.ML` `default_default_params`, lines 36–71)

| Option | Default | Meaning |
|---|---|---|
| `card` | `1-10` | cardinality range per type (per-type: `card <type> = …`) |
| `iter` | `0,1,2,4,8,12,16,20,24,28` | unrolling depths for (non-wf) inductive predicates (per-const) |
| `bits` | `1-10` | bit width for binary int/nat encoding |
| `bisim_depth` | `9` | coinductive bisimilarity depth (−1 disables) |
| `box` | `smart` | box function/pair types (per-type; `dont_box` negates) |
| `finitize` | `smart` | use precise finite encoding for (co)datatypes (`dont_finitize`) |
| `mono` | `smart` | treat type as monotonic (per-type; `non_mono`) |
| `wf` | `smart` | treat inductive pred as well-founded (per-const; `non_wf`) |
| `sat_solver` | `smart` | which SAT backend |
| `batch_size` | `smart` | scopes per Kodkod batch (smart ⇒ 50, or 1 in debug) |
| `falsify` | `true` | look for counterexample (`satisfy` ⇒ look for model of the formula) |
| `user_axioms` | `smart` | include user (nondef) axioms (`no_user_axioms`) |
| `assms` | `true` | use local assumptions (`no_assms`) |
| `merge_type_vars` | `false` | identify all type variables (`dont_merge_type_vars`) |
| `binary_ints` | `smart` | binary vs unary integers (`unary_ints`) |
| `destroy_constrs` | `true` | eliminate constructors in preprocessing (`dont_destroy_constrs`) |
| `specialize` | `true` | specialize functions on static args (`dont_specialize`) |
| `star_linear_preds` | `true` | use `rtrancl` "star" trick for linear preds (`dont_star_linear_preds`) |
| `total_consts` | `smart` | assume constants total (`partial_consts`) |
| `peephole_optim` | `true` | Kodkod peephole optimizations (`no_peephole_optim`) |
| `datatype_sym_break` | `5` | # datatypes to apply symmetry breaking to |
| `kodkod_sym_break` | `15` | Kodkod's `symmetry_breaking` setting |
| `timeout` | `30` | overall timeout (seconds) |
| `tac_timeout` | `0.5` | per-tactic timeout (mono/wf), seconds |
| `max_threads` | `0` | Kodkod worker threads (0 ⇒ max) |
| `debug` | `false` | debugging output (`no_debug`) |
| `verbose` | `false` | verbose output (`quiet`) |
| `overlord` | `false` | keep temp files / force external process (`no_overlord`) |
| `spy` | `false` | log invocations (`dont_spy`; also `NITPICK_SPY=yes`) |
| `show_types` | `false` | show type interpretations (`hide_types`) |
| `show_skolems` | `true` | show Skolem constants (`hide_skolems`) |
| `show_consts` | `false` | show constant interpretations (`hide_consts`) |
| `format` | `1` | term-formatting depth (per-term) |
| `max_potential` | `1` | max # potentially-spurious models to report |
| `max_genuine` | `1` | max # genuine models to report |

Plus options not in the defaults table but accepted (`is_known_raw_param`, line 99): `max` (per-constructor cardinality cap), `show_all` (expands to show_types/skolems/consts), `whack` (terms to treat as `unknown`), `eval` (terms to evaluate/print), `need` (needed values), `atoms` (per-type atom names), `expect` (assert outcome). Negations table `negated_params` (lines 73–94). Defaults are set globally via the `nitpick_params` command (`Data` Theory_Data).

---

## 7. Model output / reconstruction (`nitpick_model.ML`)

`reconstruct_hol_model params scope formats atomss real_frees pseudo_frees free_names sel_names nonsel_names rel_table bounds : Pretty.T * bool`. Given Kodkod's `raw_bound list` (relation → tuples), `tuple_list_for_name` extracts each named relation's tuples; `term_for_rep` (`nitpick_model.ML:623`) recursively rebuilds a HOL term from a `rep` and its atom-index lists — `Atom` → the atom's term (via an `atom_pool` of generated names), `Struct`/`Vect`/`Func` → tuples/functions (functions printed via `dest_plain_fun` as `(λ… )` update chains / graphs), `Opt` → partial. `Func (R1, Formula Neut)` reconstructs sets.

**Unrepresentative / special values:** `unrep = "?"` region printed as `unrep_mixfix` (`…`/`...`) for values outside the finite universe; `unknown = "?"`; `irrelevant = "_"` for don't-cares; `opt_flag`/`non_opt_flag`; cyclic co-values printed with `cyclic_co_val_name` (`ω`/`w`) and `cyclic_const_prefix`; "maybe" values with `maybe_mixfix` (`_?`). Datatype atoms get pretty names; abstract typedef values shown with `abs_mixfix` (`«_»`).

`atoms` option → `atomss` supplies user atom names per type. `eval` terms are reconstructed and shown as `Nitpick.eval…` bindings. `show_consts` includes constant interpretations (`nonsel_names`); `show_skolems` includes Skolem constants; `show_types` adds the "Types:" section. `format` (`formats`) controls how deeply function values are unfolded. Registered `term_postprocessor`s (per type) rewrite reconstructed terms (e.g. for `frac`/`real`). The second return value `codatatypes_ok` is computed by re-checking codatatype equalities with `bisimilar_values` at the model level; if the depth was too small this becomes false and the model is only "quasi genuine".

---

## 8. Integration

**`nitpick` command** (`nitpick_commands.ML:364`): `Outer_Syntax.command \<^command_keyword>\<open>nitpick\<close>` with optional `[params]` and subgoal number; `Toplevel.keep_proof` → `pick_nits params Normal i …`. **`nitpick_params`** (line 372): `thy_decl` that folds `set_default_raw_param` and prints the defaults.

**Auto-Nitpick / `try` integration** (`nitpick_commands.ML:377`):
```
Try.tool_setup
  {name = nitpickN, weight = 50, auto_option = \<^system_option>\<open>auto_nitpick\<close>,
   body = fn auto => pick_nits [] (if auto then Auto_Try else Try) 1 0}
```
So `Nitpick` registers itself with the `Try` framework (`src/Tools/try.ML` / the `try` command and the "Auto" background panel) with weight 50 and auto-enabled by the system option **`auto_nitpick`** (default false, `src/HOL/Tools/etc/options:11`). When run by the `try` command it uses mode `Try`; when run automatically in the background (the editor "Auto Nitpick") it uses mode `Auto_Try` (which forces `mono=SOME true`, caps scopes to 6, suppresses verbose/debug, and enqueues output rather than printing). **Note:** `try0` (`src/HOL/Tools/try0*`) is a *different* tool that only tries proof methods and does **not** invoke Nitpick; Nitpick is wired into `try`/auto-tools via `Try.tool_setup`, alongside Sledgehammer/Quickcheck. Auto-tool timing is governed by `auto_time_start` (1.0 s) and `auto_time_limit` (2.0 s).

**`Nitpick_Params`** is realized as the `Theory_Data` structure `Data` in `nitpick_commands.ML` holding `raw_param list`, mutated by `set_default_raw_param` and read by `default_raw_params`/`default_params`.

Modes (`datatype mode = Auto_Try | Try | Normal | TPTP`): `TPTP` emits SZS status lines (`% SZS status CounterSatisfiable/Satisfiable/GaveUp/TimedOut`, `% SZS output start/end FiniteModel`) for the TPTP harness.

---

## 9. Pieces of `Nitpick.thy` the ML relies on

`Nitpick.thy` (imports `Record` and `GCD`) defines constants/types the ML code references by exact `\<^const_name>`/`\<^type_name>`:

- **Boxing datatypes:** `datatype ('a,'b) fun_box = FunBox "'a ⇒ 'b"`, `('a,'b) pair_box = PairBox 'a 'b`, `'a word = Word "'a set"` (for boxing and binary ints). `typedecl unsigned_bit`, `signed_bit` (binary int bit types), `typedecl bisim_iterator`.
- **Special consts:** `unknown :: 'a` (for `whack`/undefined), `is_unknown :: 'a ⇒ bool`, `bisim :: bisim_iterator ⇒ 'a ⇒ 'a ⇒ bool` and `bisim_iterator_max` (coinductive equality — used by `codatatype_bisim_axioms`), `Quot :: 'a ⇒ 'b` (quotient constructor — used by `optimized_quot_type_axioms`), `safe_The :: ('a⇒bool) ⇒ 'a` (a safe `The` fallback used in bisim/preproc; in `built_in_consts` and `is_descr`).
- **Alternative unfoldings** tagged `[nitpick_unfold]`: `Ex1_unfold`, `rtrancl_unfold`, `rtranclp_unfold`, `tranclp_unfold`, `case_unit_unfold`, `case_nat_unfold`, `gcd_eq_nitpick_gcd`, `lcm_eq_nitpick_lcm`, and `[nitpick_simp]` `size_list_simp`, `of_nat` simp. `nat.case`/`unit.case` removed from `nitpick_simp`.
- **Ersatz constants** (`register_ersatz_global`, lines 220–228): `card ↦ card'`, `sum ↦ sum'`, `fold_graph ↦ fold_graph'`, `wf ↦ wf'`, `wf_wfrec ↦ wf_wfrec'`, `wfrec ↦ wfrec'`. Definitions: `wf' r ≡ acyclic r ∧ (finite r ∨ unknown)` (the wf/acyclicity connection), `card'`, `sum'`, `refl'`, `fold_graph'`, `wf_wfrec'`, `wfrec'` — replacements that Nitpick can encode finitely.
- **`[nitpick_psimp]`** lemmas `The_psimp` (`P = (=) x ⟹ The P = x`) and `Eps_psimp` — the description/`Eps` fallbacks used by the `specialize` optimization for `The`/`Eps`.
- **Fraction/real support:** `Frac`, `Abs_Frac`/`Rep_Frac`, `norm_frac`, `frac`, `num`/`denom`, `plus_frac`/`times_frac`/`less_frac` etc. (`[nitpick_simp]`), `nat_gcd`/`nat_lcm` — the alternative representation for `rat`/`real` (registered as frac types via `register_frac_type`).

The theory ends with `ML_file` loads (order in §intro), the `register_ersatz_global` setup, and `hide_const`/`hide_type`/`hide_fact` to keep these helpers out of the user namespace.

---

### Key identifiers to reuse for a HOL4 reimplementation
- Pipeline driver: `Nitpick.pick_them_nits_in_term`, `problem_for_scope`, `solve_any_problem`, `run_batch`/`run_batches`.
- Preprocessing: `preprocess_formulas`, `axioms_for_term`, `skolemize_term_and_more`, `specialize_consts_in_term`, `box_fun_and_pair_in_term`, `destroy_pulled_out_constrs`.
- Monotonicity: `formulas_monotonic` (mtype calculus).
- Scopes: `all_scopes`, `scope`/`data_type_spec`/`constr_spec`, `all_combinations_ordered_smartly`, `offset_table_for_card_assigns`.
- Reps: `rep` datatype, `best_*_rep_for_type`, `min_rep`.
- Nuts: `nut` datatype, `nut_from_term`, `choose_reps_*`, `rename_free_vars`.
- Kodkod: `Kodkod.problem`/`formula`/serialization, `kodkod_constrs`, `kodkod_formula_from_nut`, `declarative_axioms_for_data_types` (acyclicity NFA, sym-break, selector/uniqueness/partition), `Kodkod_SAT`.
- Model: `reconstruct_hol_model`, `term_for_rep`, `bisimilar_values`; genuineness = `got_all_user_axioms ∧ none_true wfs ∧ sound_finitizes ∧ total_consts≠SOME true ∧ codatatypes_ok`.
