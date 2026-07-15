# M1 research: quickcheck.ML, quickcheck_common.ML, try.ML

Subagent research report, 2026-07-15, supporting `../PLAN_M1.md`.
All line references are to the copies under `../source/`.
Saved verbatim from the research session.

---

## 1. Option/config surface (quickcheck.ML)

All declared via `Attrib.setup_config_*` with binding `quickcheck_<name>`, lines 163–186:

| Option | Type | Default | Line |
|---|---|---|---|
| `batch_tester` | string | `""` | 163 |
| `size` | int | `10` | 164 |
| `iterations` | int | `100` | 165 |
| `depth` | int | `10` | 166 |
| `no_assms` | bool | `false` | 168 |
| `locale` | string | `"interpret expand"` | 169 |
| `report` | bool | `true` | 170 |
| `timing` | bool | `false` | 171 |
| `timeout` | real | `30.0` (seconds) | 172 |
| `genuine_only` | bool | `false` | 174 |
| `abort_potential` | bool | `false` | 175 |
| `quiet` | bool | `false` | 177 |
| `verbose` | bool | `false` | 178 |
| `tag` | string | `""` (appended verbatim to result messages, lines 386, 395) | 179 |
| `use_subtype` | bool | `false` | 181 |
| `allow_function_inversion` | bool | `false` | 183–184 |
| `finite_types` | bool | `true` | 185 |
| `finite_type_size` | int | `3` | 186 |

**Not Config.T** — stored in `Test_Params` record inside `Generic_Data` (lines 188–189): `default_type : typ list` (default `[]`, line 215) and `expect : expectation` (default `No_Expectation`). `expectation` = `No_Expectation | No_Counterexample | Counterexample` (line 157); merge of unequal expectations gives `No_Expectation` (159–160).

**default_type semantics**: `default_type : Proof.context -> typ list` (line 226) reads the `Test_Params` list. Set by the `default_type` parameter of `quickcheck_params`/`quickcheck`, parsed by `Proof_Context.read_typ` on each list element (lines 444–447). It is *used only* in `quickcheck_common.ML::instantiate_goals` (lines 288–290): when `finite_types = false`, `default_insts = Quickcheck.default_type`, i.e. each type variable in a polymorphic goal is instantiated by each type in this list (per-variable overrides via `insts` take precedence — see §5). If `finite_types = true`, `default_type` is ignored and `get_finite_types` is used instead. Note the empty default: with `finite_types=false` and no `default_type` set, a polymorphic goal produces zero instantiations per goal → `[[]]` → `error error_msg` (lines 304–307).

**Parameter parsing** (lines 440–472): `parse_test_param` recognizes exactly: `tester` (list of tester names), `size`, `iterations`, `depth`, `default_type` (list), `no_assms`, `expect`, `report`, `genuine_only`, `abort_potential`, `quiet`, `verbose`, `tag`, `use_subtype`, `timeout` (real), `finite_types`, `allow_function_inversion`, `finite_type_size`; any other name is treated as a tester name if registered, else error "Unknown tester or test parameter" (468–472). `parse_test_param_inst` (474–487) additionally accepts: a name parsing as a `TFree` type variable → per-tyvar instantiation `insts : (string * typ) list`; `"eval"` → eval terms read by `Syntax.read_term`. Argument syntax: `name [= value-or-list]`, default value `["true"]` (520–524). Note `iterations` and `depth` are parsed here but never read in these three files — they are consumed by generator modules (not in scope).

## 2. Tester registry

`type tester = Proof.context -> bool -> (string * typ) list -> (term * term list) list -> result list` (205–206). The `bool` argument is "external timeout exists / multiple testers" — passed as `length testers > 1` in `test_terms` (line 303), and received as `catch_code_errors` by `generator_test_goal_terms` (quickcheck_common line 331).

`Generic_Data` `Data` (208–223) is a 4-tuple:
1. `(string * (bool Config.T * tester)) list` — testers; each tester carries its own bool Config.T "active" flag;
2. batch generators `(string * (Proof.context -> term list -> (int -> term list option) list)) list`;
3. batch validators `(string * (Proof.context -> term list -> (int -> bool) list)) list`;
4. `test_params`.

Merge: `AList.merge (op =) (K true)` on each alist (219–221). `add_tester = Data.map o @{apply 4(1)} o AList.update (op =)` (line 230) — so re-registering under the same name replaces.

`active_testers ctxt` (234–239): take all registered testers, keep those whose `bool Config.T` is true in ctxt, return `tester` values (registration order preserved). `set_active_testers` (241–248): no-op on `[]`; otherwise sets *every* registered tester's config flag to `member testers name` — i.e., activating a list deactivates all others.

**Running** — `test_terms` (295–307):
```
ctxt = Simplifier_Trace.disable ctxt0
case active_testers ctxt of
  [] => error "No active testers for quickcheck"
| testers =>
    limit (seconds (Config.get ctxt timeout)) (limit_time, is_interactive)
      (fn () => Par_List.get_some
         (fn tester => tester ctxt (length testers > 1) insts goals
                       |> (fn result => if exists found_counterexample result
                                        then SOME result else NONE))
         testers)
      (fn () => (message ctxt "Quickcheck ran out of time"; NONE)) ()
```
`Par_List.get_some` runs testers in parallel, returns first `SOME` (canceling the rest). Timeout wrapper `limit` (282–287):
```
fun limit timeout (limit_time, is_interactive) f exc () =
  if limit_time then
    Timeout.apply_physical timeout f ()
      handle Timeout.TIMEOUT _ => if is_interactive then exc () else Exn.reraise
  else f ()
```
**Physical** (wall-clock) timeout — `Timeout.apply_physical`, not the virtual `Timeout.apply`. When not `limit_time`, no timeout at all. On timeout: interactive → run `exc` (prints "Quickcheck ran out of time", returns NONE); non-interactive → re-raise. The `try.ML` print_function also applies `Timeout.apply_physical (seconds auto_time_limit)` around the whole auto body (try.ML line 89).

## 3. Result types

`report` (quickcheck.ML 95–99): `Report of {iterations : int, raised_match_errors : int, satisfied_assms : int list, positive_concl_tests : int}`. Constructed by generator code, not in these files; this layer only stores it.

`result` (104–108):
```
Result of
 {counterexample : (bool * (string * term) list) option,   (* bool = genuine *)
  evaluation_terms : (term * term) list option,            (* (term, its value) *)
  timings : (string * int) list,                           (* (label, ms) *)
  reports : (int * report) list}                           (* (size, report) *)
```
`empty_result` = all NONE/[] (110–111). Helpers: `counterexample_of`, `found_counterexample = is_some counterexample`, `response_of` = SOME (cex, evals) iff both set (117–120), `timings_of`. Mutation via `Unsynchronized.ref` + `add_timing`/`add_report`/`add_response` (145–152). `set_response names eval_terms (SOME (genuine, ts))` (124–133): the raw tester value list `ts` is split by `chop (length names)` into variable values `ts1` (zipped with `names`) and eval-term values `ts2` (zipped with a prefix of `eval_terms`). `counterexample` shape: `(genuine : bool, bindings : (name * value_term) list)`.

## 4. Goal → test terms flow

`gen_quickcheck args i state` (500–508): parse args → `(insts : (tyvar_name * typ) list, eval_terms : term list)` plus tester activation → `test_goal (true, true) (insts, eval_terms) i state'` → `check_expectation` (493–498: errors if result contradicts `expect`).

`test_goal (time_limit, is_interactive) (insts, eval_terms) i state` (340–378):
1. `assms` = `[]` if `no_assms`, else `Assumption.all_assms_of ctxt` (or, inside a locale, `Assumption.local_assms_of ctxt (Locale.init locale thy)`) (350–355).
2. Get raw goal thm `st` from `Proof.raw_goal state`; `(gi, _) = Logic.goal_params (Thm.prop_of st) i` — subgoal i with its parameters (356–357).
3. `Variable.focus NONE gi ctxt` → fixes the subgoal's bound parameters as Frees, giving `raw_goal` and enriched `ctxt'` (358). **So free variables come from focusing the subgoal; there is no explicit universal closure at this layer** (the later `preprocess` in quickcheck_common strips outer `All` binders back to Frees).
4. `proto_goal = Logic.list_implies (map Thm.term_of assms, raw_goal)` (359) — assumptions become implication premises.
5. Locale handling (361–371): if in a locale, per the `locale` config words: `"expand"` → prepend the locale's axioms (computed by `all_axioms_of`, 309–328, via `Locale.get_intros`/`get_unfolds` and pattern matching) as extra premises; `"interpret"` → additionally add one goal per locale registration, with the registration morphism applied to goal and eval terms. Otherwise `goals = [(proto_goal, eval_terms)]`.
6. `verbose_message` prints "Checking goals: ..." (372–375).
7. `test_terms ctxt' (time_limit, is_interactive) insts goals` (377).

Then each tester (e.g. `generator_test_goal_terms`) receives `insts` and `goals`. Per-term flow in quickcheck_common:

- `check_test_term` (74–82): errors if the term still contains tvars/tfrees ("Term to be tested contains type variables") or schematic Vars.
- `preprocess ctxt t` (241–252): `Object_Logic.atomize_term`, then `Pattern.rewrite_term` with rules: reversed `all_simps`, plus `not_ex`, `not_all`, `imp_conjL`, `fun_eq_iff`, `bot_fun_def`, `less_bool_def`; then `strip_all` (236–239) strips outermost HOL `All` binders and substitutes fresh Frees (`Variable.variant_names`). So universally quantified variables become free variables to be generated over. Applied inside `instantiate_goals` (line 295/298), i.e. after monomorphization.
- `test_term (name, (_, compile)) ctxt catch_code_errors (t, eval_terms)` (88–147):
  - reads `genuine_only`, `abort_potential`; `names = Term.add_free_names t []`;
  - `act = if catch_code_errors then try else SOME o f` — compile failures are swallowed only when multiple testers run (96);
  - compiles: `test_fun = act (compile ctxt) [(t, eval_terms)]`, timing recorded as "quickcheck compilation";
  - `NONE` → message "Conjecture is not executable with Quickcheck-<name>", return result so far;
  - else `with_size test_fun genuine_only 1` (100–133): loop k = 1.. while `k <= size` config; each iteration calls `test_fun genuine_only [1, k - 1]` (note the `[card=1, size=k-1]` int-list protocol), records per-size timing and report; result `NONE` → recurse k+1; `SOME (true, ts)` → genuine cex, stop; `SOME (false, ts)` → see §6.

## 5. Polymorphic goal handling

`get_finite_types ctxt` (211–214): `fst (chop finite_type_size [finite_1, finite_2, finite_3, finite_4, finite_5])` — the Isabelle `Enum.finite_N` types of cardinalities 1..5; `finite_type_size` (default 3) is a *count/prefix length*: it takes the first N of these five types (so default = finite_1, finite_2, finite_3; max meaningful value 5). It is not "the size of one finite type".

`monomorphic_term ctxt insts default_T` (218–229): maps every `TFree (v, S)`: use `AList.lookup insts v` if present else `default_T`; checks `Sign.of_sort thy (T', S)`, else raises `WELLSORTED msg`. So per-tyvar `insts` from the command line override the enumerated default type.

`instantiate_goals ctxt insts goals : (typ option * (term * term list)) list list` (285–309):
- `default_insts = if finite_types then get_finite_types else Quickcheck.default_type` (288–290).
- For each goal: if it has tfrees, produce one candidate per `T in default_insts ctxt`, tagged `(SOME T, Term (preprocess-ed monomorphized goal, monomorphized evals))`, catching `WELLSORTED s` as `(SOME T, Wellsorted_Error s)`. If no tfrees: single `[(NONE, Term (preprocess t, evals))]` (291–298).
- Filter out ill-sorted candidates; if the whole result is `[[]]` (single goal, all instantiations ill-sorted or list empty) → `error` with the collected messages; otherwise the error messages are emitted as a `warning` unless `quiet` (299–308).
- Ordering: candidates are in the order of `default_insts` — i.e. finite_1, finite_2, finite_3 (increasing cardinality), or the user's `default_type` list order.

`generator_test_goal_terms generator ctxt catch_code_errors insts goals` (331–351):
- `goals' = instantiate_goals ctxt insts goals |> (subtype_preprocess if use_subtype) |> map (map (apsnd add_equation_eval_terms))`. `add_equation_eval_terms` (335–338): if the conclusion (after `strip_imp`) is an equation, add non-Free lhs/rhs as extra eval terms.
- If `finite_types`: `collect_results test_term' goals' []` where `test_term'` (339–342): a singleton `[(NONE, t)]` (monomorphic goal) → plain `test_term`; otherwise (list of instantiated variants) → `test_term_with_cardinality` on the list.
- If `finite_types = false`: each instantiated variant is tested *separately* with plain `test_term` (`maps (map snd) goals'`, line 350) — no combined cardinality/size enumeration.
- `collect_results` (324–329): tests goals in order, accumulating results, **stopping at the first goal whose result has a counterexample** (result list is accumulated in reverse-ish order: found result is consed on front).

`test_term_with_cardinality (name, (size_matters_for, compile)) ctxt catch_code_errors ts` (149–209):
- `ts` = the list of instantiated variants (index = "cardinality" 1-based, matching finite_1..finite_N or generally position in the list); `compile ctxt ts` builds one parametric test function selected by the card index (cf. `gen_mk_parametric_generator_expr`, 440–446, which builds `λn. if n = 1 then gen₁ else if n = 2 then gen₂ ... else out_of_bounds`).
- `names`/`Ts` are taken from `hd ts'` — free names assumed identical across variants (156–157).
- Enumeration (170–174):
```
enumeration_card_size =
  if size_matters_for thy Ts then
    map_product pair (1 upto length ts) (1 upto size_config)
    |> sort by (c1 + s1) vs (c2 + s2)          (* int_ord on card+size sum *)
  else map (rpair 0) (1 upto length ts)        (* size irrelevant: each card once, size 0 *)
```
**Exact ordering rule**: all (card, size) pairs with card ∈ 1..#variants, size ∈ 1..size-config, sorted by ascending card+size (ties in original map_product order, i.e. lower card first for equal sums given a stable sort). `size_matters_for : theory -> typ list -> bool` is supplied by the generator (part of the `generator` type, lines 70–72).
- `test_card_size` (159–169) calls `test_fun genuine_only [card, size + 1]` — comment in source: "FIXME: why decrement size by one?" (the `with_size` path uses `k - 1`, this path uses `size + 1`; the offset conventions differ and are flagged as a known wart in the source itself).
- `get_first (test_card_size ...) enum` — sequential first-hit over the enumeration.

## 6. genuine_only / abort_potential flow

Both read fresh at the top of `test_term` / `test_term_with_cardinality` (90–91, 151–152). The `genuine_only` flag is threaded *into the compiled test function* as its first argument.

In `with_size` (117–132), on `SOME (false, ts)` (potential cex):
- if `abort_potential`: return it immediately as the (non-genuine) result;
- else: reconstruct the cex display pair, `Quickcheck.message` the pretty-printed potential counterexample ("potentially spurious counterexample due to underspecified functions" header comes from `pretty_counterex`, quickcheck.ML 387–395), then message `"Quickcheck continues to find a genuine counterexample..."`, and **recurse at the same size k with genuine_only := true** (`with_size test_fun true k`, line 131).

In `test_term_with_cardinality` (191–206): same, except the retry is `test true (drop_prefix (fn x => not (x = (card, size))) enum)` — restart genuine-only **from the same (card, size) position onward** (dropping earlier enumeration entries).

Note: when the initial `genuine_only` config is false, the compiled function is asked for potential cexes too; only after one is found does the loop switch to genuine-only mode. The final result's `genuine` flag records which kind was ultimately returned.

`mk_safe_if genuine_only none (cond, then_t, else_t) genuine` (314–322) shows the generated-code side: wraps in `Quickcheck_Random.catch_match (if cond then then_t else else_t genuine) (if genuine_only then none else else_t false)` — i.e., a Match exception at test-evaluation time yields either "no cex" (genuine-only mode) or a *potential* cex (else_t false).

## 7. Match-catching location

Not at the driver layer. In these files the only Match-related machinery is:
- `mk_safe_if` (quickcheck_common 314–322) which *emits code* using the constant `Quickcheck_Random.catch_match` — the catching happens in the generated/compiled test code, not in ML here.
- `report.raised_match_errors` field (quickcheck.ML 97) — a counter filled by generator code.
- Driver-level exception handling is generic: `try`/`Exn.result` around compilation (`act`, common 96/175; `gen_mk_tester`, quickcheck.ML 253–271) and around whole tool bodies (`try (body false) state` in try.ML 59; `try (test_goal ...)` in quickcheck.ML 552), plus `Timeout.TIMEOUT` in `limit`. No `handle Match` appears in any of the three files.

## 8. Batch validator / mk_batch_tester

quickcheck.ML 253–274. `gen_mk_tester lookup ctxt v`: looks up name = `batch_tester` config in the batch-generator (slot 2) or batch-validator (slot 3) alist; errors "No such quickcheck batch-tester: <name>" if absent; applies `tester ctxt` to the term list; wraps in `try` when quiet, else an odd `Exn.result`-based equivalent (marked `(* FIXME !?!? *)`, 264). Types: `mk_batch_tester : ctxt -> term list -> (int -> term list option) list option`; `mk_batch_validator : ctxt -> term list -> (int -> bool) list option` (one function per input term, argument = size).

**Not relevant to a single-tester interactive run**: nothing in `test_terms`/`test_goal`/`test_term` calls them; they are a separate bulk API (used elsewhere by Mirabelle/mutabelle-style callers, not in these files). A port can defer them entirely.

## 9. Reporting and message formatting

- Statistics collected per size: the `report` record (§3) — iterations run, Match errors raised, per-assumption satisfaction counts (`satisfied_assms : int list`, one count per premise), and count of positive conclusion tests. Stored as `(size, report)` pairs via `add_report k report` (quickcheck_common 115). All *contents* are produced by generator code; this layer only accumulates. The `report` bool config gates whether generators produce them (quickcheck.ML sets `Config.put report false` in the try/auto path, line 551).
- Timings: `(label, milliseconds-of-CPU-time)` via `cpu_time` (common 84–86, uses `Timing.timing`, `#cpu`); labels: `"quickcheck compilation"`, `"quickcheck execution"`, `"size <k>"`, `"size <s> and card <c>"`. Printed per-size only when `timing` config and `verbose` (common 110–113).
- `pretty_counterex ctxt auto opt` (quickcheck.ML 385–406):
  - NONE → "<Tool> found no counterexample." ^ tag.
  - SOME ((genuine, cex), eval_terms) → header "<Tool> found a counterexample:" or "...potentially spurious counterexample due to underspecified functions:" (`.` if cex empty) ^ tag; then each binding as `x = <term>` (`Pretty.block [str (x ^ " ="), brk 1, Syntax.pretty_term ctxt t]`), **in `rev cex` order**; then, if eval_terms nonempty, a big list "Evaluated terms:" of `t = u` lines, also reversed.
  - `tool_name auto` = "Auto Quickcheck" / "Quickcheck" (383).

## 10. try.ML

- `type body = bool -> Proof.state -> bool * (string * string list)` — bool arg = `auto` mode; returns `(succeeded, (outcome_code, messages))` (line 28; the wrapping ``|> `(fn (code,_) => code = genuineN)`` in quickcheck.ML 566 shows success = outcome_code = "genuine").
- `type tool = {name: string, weight: int, auto_option: string, body: body}` (29). `auto_option` is an Isabelle *system option name* (e.g. `auto_quickcheck`) checked via `Options.default_bool`.
- Storage: `Theory_Data` ordered list, `tool_ord` = lexicographic `(weight, name)` with `prod_ord int_ord string_ord` (31–32); `Ord_List.merge/insert` — so tools are kept sorted ascending by weight then name. Quickcheck registers with weight 20 (quickcheck.ML 544).
- `try_tools state` (48–62): if `Proof.goal_finished` → "No subgoal!", NONE. Else print `Trying "a" and "b"...`, then `Par_List.get_some (fn {name, body, ...} => case try (body false) state of SOME (true, (code, _)) => SOME (name, code) | _ => NONE)` — parallel, first success wins, exceptions swallowed by `try`; on NONE prints "Tried in vain". Note: despite the weight ordering, execution is parallel; weight influences ordering/priority, not sequencing of `try`.
- `try` Isar command (64–67): `Toplevel.keep_proof (ignore o try_tools o Toplevel.proof_of)`.
- Auto behavior — `print_function` (72–94): registers an asynchronous PIDE `Command.print_function` named `"auto_" ^ name`, active only for theory-goal commands and when the tool's `auto_option` system option is true; `delay = auto_time_start` option, `pri = ~weight` (higher weight → more negative → note: lower priority value), persistent+strict; the print body runs `body true state` under `Timeout.apply_physical (seconds auto_time_limit)` with visibility off (`Context_Position.set_visible false`), skipped entirely if `auto_time_limit <= 0.0`; on success emits messages via `Output.information`; all exceptions swallowed (`catch _ => ()`).
- `tool_setup tool = (Theory.setup (register_tool tool); print_function tool)` (99).
- Quickcheck's try body (quickcheck.ML 542–566): forces `report=false, quiet=true`, runs `try (test_goal (false, false) ([], []) 1)` — **no time limit at the quickcheck layer** (`limit_time=false`); the physical timeout comes from try.ML's `auto_time_limit` in auto mode, and in manual `try` mode there is none from this wrapper. Outcome codes: `"genuine"`, `"none"`, `"unknown"` (86–90); in auto mode the message is returned in the list, in manual mode it is `writeln`-ed immediately (562).

## Isabelle-infrastructure dependencies with no direct HOL4 analog (port flags)

- **Proof.context / Context.generic / Generic_Data / Theory_Data / Config.T / Attrib.setup_config_*** — pervasive; entire option and registry layer (quickcheck.ML 163–248, try.ML 34–43). HOL4 needs its own ref-based or context-record substitute.
- **Code generation**: the whole `tester`/`compile` pipeline compiles HOL terms to executable ML via Isabelle's code generator — `Code.declare_default_eqns` (common 388), `Quickcheck_Random.catch_match` constant (common 319), `gen_mk_parametric_generator_expr` building HOL terms that *are* the compiled generator (440–446), "Conjecture is not executable" messaging. No HOL4 analog; a port must supply its own evaluation strategy.
- **Locale machinery**: `Named_Target.bottom_locale_of`, `Locale.get_intros/get_unfolds/specification_of/registrations_of/init`, `Morphism.term`, the `locale` config (quickcheck.ML 309–371). No HOL4 analog — can be dropped.
- **Isar/PIDE**: `Outer_Syntax.command`, `Toplevel.*`, `Parse.*`/`Scan.*`, `Proof.raw_goal`/`Proof.map_context_result`, `Command.print_function`, system options (`Options.default_bool/real`, `auto_time_start`, `auto_time_limit`), `Output.information`, `Keyword.is_theory_goal` (quickcheck.ML 409–537, try.ML 64–94).
- **Sort/class infrastructure**: `Sign.of_sort`, `Sorts.meet_sort/inter_sort/has_instance`, `perhaps_constrain`, `ensure_sort`, `instantiation`, `BNF_LFP_Compat`, `Old_Datatype_Aux`, `Typedef.get_info` (common 264–435). HOL4 has no type classes/sorts; the well-sortedness check in `monomorphic_term` degenerates to trivial.
- **Enum.finite_1..finite_5** types (common 213–214) — Isabelle-HOL specific; a HOL4 port must define analogs or substitute other small types.
- **Par_List.get_some** (quickcheck.ML 302, try.ML 57) and `Timeout.apply_physical` — Poly/ML threading exists in HOL4 but there is no packaged `Par_List`/`Timeout` here; needs `Multithreading`/`Thread`-based reimplementation or sequential fallback.
- **Unsynchronized.ref / Exn.result / Timing.timing (#cpu)** — minor, easily replaced.
- **Pattern.rewrite_term / Object_Logic.atomize_term / Variable.focus / Assumption.all_assms_of / Simplifier_Trace.disable** (quickcheck.ML 296, 354–358; common 241–252) — need HOL4 equivalents (conversion-based rewriting, goal destructuring via `strip_forall`, assumption list from goal).
- `define_functions` (common 359–389) uses `Function.add_function`, `Skip_Proof.cheat_tac`, `Local_Theory.define/note` — generator-definition plumbing, Isabelle-specific.
- `post_process_term` (common 489–519) rewrites `fun_upd`-chains into `Set.empty/insert/UNIV - _/Map.empty` displays — depends on Isabelle-HOL constant names but the algorithm is portable.
