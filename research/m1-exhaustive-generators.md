# M1 research: exhaustive_generators.ML + Quickcheck_Exhaustive.thy

Subagent research report, 2026-07-15, supporting `../PLAN_M1.md`.
Notation: `thy:N` = line N of `../source/Quickcheck_Exhaustive.thy`;
`ML:N` = line N of `../source/exhaustive_generators.ML`.
Saved verbatim from the research session.

---

# 1. Type classes and instances (Quickcheck_Exhaustive.thy)

**`orelse`** (thy:14-15): `x orelse y = (case x of Some x' => Some x' | None => y)`, infixr 55, `[code_unfold]`. It is the counterexample-search combinator: first generator branch that yields `Some` wins.

**Class operations** (all results are `(bool × term list) option`, abbreviated `resultT`):
- `class exhaustive = term_of +` `exhaustive :: ('a ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list) option` (thy:20-21). CPS: takes a continuation over raw values plus a size bound.
- `class full_exhaustive = term_of +` `full_exhaustive :: ('a × (unit ⇒ term) ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list) option` (thy:23-25). Continuation receives the value **paired with a `unit ⇒ term` thunk** that lazily builds the reflected syntactic term of that value (for counterexample printing).
- `class check_all = enum + term_of +` `check_all :: ('a × (unit ⇒ term) ⇒ (bool × term list) option) ⇒ (bool × term list) option` and `enum_term_of :: 'a itself ⇒ unit ⇒ term list` (thy:299-301). No size parameter — complete enumeration. `enum` itself is Isabelle's `Enum.enum` class (defined elsewhere, not in these files).
- `class bounded_forall =` `bounded_forall :: ('a ⇒ bool) ⇒ natural ⇒ bool` (thy:633-634). No term_of superclass.
- `class fast_exhaustive = term_of +` `fast_exhaustive :: ('a ⇒ unit) ⇒ natural ⇒ unit` (thy:639-640). Exception-based: `throw_Counterexample :: term list ⇒ unit` and `catch_Counterexample :: unit ⇒ term list option` are **axiomatized** (thy:642-643) and mapped by `code_printing` (thy:645-649) to raising/handling the ML exception `Exhaustive_Generators.Counterexample` (declared ML:73). No `fast_exhaustive` instances exist in either file, and the ML file has `fast_exhaustiveT` (ML:81) but no equation builder/instantiator for it.

**Instances in the .thy file:**
- `natural :: full_exhaustive` (thy:27-45): `full_exhaustive_natural' f d i = (if d < i then None else f (i, λ_. term_of i) orelse full_exhaustive_natural' f d (i+1))`; entry `full_exhaustive f d = full_exhaustive_natural' f d 0`. `natural :: exhaustive` analogous without thunks (thy:47-64).
- `integer :: exhaustive/full_exhaustive` (thy:66-108): counts `i` from `-d` to `d` (`exhaustive f d = exhaustive_integer' f d (-d)` after natural→integer conversion, thy:79).
- `nat` (thy:110-127): delegates to `natural` via `nat_of_natural`.
- `int` (thy:129-172): direct loop from `-d` to `d` (thy:141-143).
- `prod :: (exhaustive, exhaustive) exhaustive` (thy:174-181): `exhaustive f d = exhaustive (λx. exhaustive (λy. f (x,y)) d) d` — **same** `d` for both components, no size splitting. full version (thy:193-201) uses `valtermify_pair` (thy:187-189: pairs values and builds `Pair {⋅} x {⋅} y` term).
- `set :: (exhaustive) exhaustive` (thy:203-217): `exhaustive_set f i = if i = 0 then None else f {} orelse exhaustive_set (λA. f A orelse exhaustive (λx. if x ∈ A then None else f (insert x A)) (i-1)) (i-1)` — sets of growing size, skipping duplicate elements. Full version thy:219-234 (`valterm_emptyset`/`valtermify_insert`, dedup via `fst x ∈ fst A`).
- **`fun :: ({equal,exhaustive}, exhaustive) exhaustive`** (thy:236-254):
  ```
  exhaustive_fun' f i d =
    (exhaustive (λb. f (λ_. b)) d) orelse
    (if i > 1 then exhaustive_fun'
        (λg. exhaustive (λa. exhaustive (λb. f (g(a := b))) d) d) (i - 1) d
     else None)
  exhaustive_fun f d = exhaustive_fun' f d d
  ```
  i.e. functions are enumerated as constant functions updated at up to `d` points (`fun_upd` chains); domain needs `equal` for `fun_upd`. `full_exhaustive_fun` (thy:273-295) is identical in shape using `valtermify_absdummy` (thy:256-260: value `λ_. v`, term `Abs "x" (typerep 'a) (t ())`) and `valtermify_fun_upd` (thy:266-269).
- `bool`: **only a `check_all` instance appears in this file** (thy:433-447: `f (valtermify False) orelse f (valtermify True)`). `bool :: exhaustive` is not defined here (derived by the datatype plugin, not in these files). Same for `list` and `option` exhaustive instances — **no `list` instance of any of these classes appears in the .thy file at all**; datatypes get instances via the ML plugin (§2).
- `char`: only `check_all` (thy:514-533): linear `orelse`-fold over `Enum.enum :: char list`.
- `check_all` instances also for: `unit` (thy:420-430), `prod` (thy:459-472, nested check_all + `termify_pair`), `sum` (thy:488-512: all `Inl` then all `Inr`), `option` (thy:535-565: `None` first, then `Some` over `check_all`), `set` (thy:403-418: `check_all_subsets` folding over `zip Enum.enum (enum_term_of ...)`, thy:382-388 — enumerates all subsets by binary include/exclude), `fun` (thy:343-376): `check_all f = check_all_n_lists (λ(ys, yst). f (the ∘ map_of (zip enum ys), mk_term yst)) (length Enum.enum)` — enumerates all graphs as lists of range values over the enumerated domain; `check_all_n_lists` (thy:303-309) builds all length-n lists; `mk_map_term` (thy:322-341) reconstructs the function term as `fun_upd (... (λx::T1. HOL.undefined::T2) ...) a b` folds; `Enum.finite_1..4` (thy:568-629).

**termify / `Code_Evaluation.term` thunks**: everywhere a `unit ⇒ term` accompanies a value (`full_exhaustive`, `check_all`), the thunk builds the *reflected term* of the generated value lazily, so counterexample terms can be printed even for functions/abstract values where `term_of` on the value is impossible or expensive; the `valtermify_*` combinators keep value and term in lockstep. In `mk_full_generator_expr` the counterexample list is produced by forcing these thunks (`v $ ()`, ML:388) rather than calling `term_of` on the value.

**CPS plumbing at the end of the .thy** (thy:652-734): `'a cps`, `'a pos_bound_cps = ('a ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list) option` (bind decrements the bound, returns `None` at 0, thy:684), `'a neg_bound_cps` over `'a unknown` (`Unknown | Known 'a`) and `term list three_valued` (`Unknown_value | Value | No_value`) with 3-valued plus (thy:713-723) and negation converters `neg_bound_cps_not`/`pos_bound_cps_not` (thy:728-734). These are *defined* here but not used by exhaustive_generators.ML (they serve other tools, e.g. the smart-generator/predicate compilation — not in these files).

# 2. Deriving instances for a new datatype (exhaustive_generators.ML)

Entry points: `instantiate_exhaustive_datatype` (ML:218-221), `instantiate_full_exhaustive_datatype` (ML:223-226), `instantiate_bounded_forall_datatype` (ML:213-216), all specializations of `instantiate_datatype` (ML:194-211), hooked to the datatype package via `Quickcheck_Common.datatype_interpretation` with plugins `quickcheck_exhaustive` / `quickcheck_full_exhaustive` (ML:535-537, 550-551) and `BNF_LFP_Compat.interpretation` + `Quickcheck_Common.ensure_sort` for bounded_forall (ML:539-544).

**instantiate_datatype flow** (ML:194-211):
1. Reject if `contains_recursive_type_under_function_types descr` (see §8) — prints a message and returns thy unchanged (ML:208-211).
2. `Class.instantiation (tycos, vs, sort)`.
3. `Quickcheck_Common.define_functions (fn functerms => mk_equations functerms (descr, vs, Ts @ Us), NONE) prfx argnames fullnames (map mk_T (Ts @ Us))` — defines one (mutually recursive) function per datatype in the descriptor; names are `"exhaustive_" ^ name` for `names @ auxnames` (ML:199); argnames are `["f","i"]` (exhaustive/full) or `["P","i"]` (bounded_forall). `NONE` = no custom termination tactic. (`define_functions` body is in quickcheck_common.ML, **not in these files**.)
4. `Class.prove_instantiation_exit` with `intro_classes_tac`.

**mk_equation_terms** (ML:91-101): via `Old_Datatype_Aux.interpret_construction descr vs {atyp = mk_call, dtyp = mk_aux_call}` it obtains, per datatype `T`, its constructor list; each constructor `(c, xs)` becomes `mk_consexpr T (c, xs)`; per type, `mk_rhs` combines constructor expressions; LHS is `exhaustive_T $ f $ i` (ML:100, `size = Free "i" :: natural`, ML:54). Result: `Trueprop (lhs = rhs)` equations.

**Size threading**: `size_pred = "(i::natural) - 1"` (ML:55). Every generator call for a constructor *argument* — whether an `atyp` call to the class constant `exhaustive` (`gen_mk_call`, ML:103) or a `dtyp` recursive call to the k-th function being defined (`gen_mk_aux_call`, ML:105-109, `nth functerms k`) — is applied at `size_pred`. So depth decreases by exactly 1 per constructor level, uniformly on all arguments.

**mk_equations** (plain exhaustive, ML:119-127): `test_function = Free ("f", T --> resultT)`;
`mk_rhs exprs = if i > 0 then expr_c1 orelse expr_c2 orelse ... else None` (via `mk_none_continuation` = `orelse`, ML:58-60). `gen_mk_consexpr` (ML:111-117): for constructor `C : T1 ⇒ ... ⇒ Tn ⇒ T`, start from `f (C x1 ... xn)` (Bounds n-1..0) and `fold_rev` the per-argument wrappers, producing:
```
exhaustive_T1 (λx1. exhaustive_T2 (λx2. ... f (C x1 ... xn)) (i-1)) (i-1)
```

**mk_full_equations** (ML:138-185): `test_function = Free ("f", (T × (unit⇒term)) --> resultT)`. Each argument call wraps the continuation in `case_prod (λx xt. …)` (ML:143-163), so each generated argument occupies **two** bound variables (value at `Bound (2k+1)`, term thunk at `Bound (2k)`, ML:168). The reconstruction term is built inline (ML:169-181): `fold (λu t. Code_Evaluation.App t (u ()))` over the thunks, starting from `Code_Evaluation.Const (literal-name-of-C) (typerep of C's type)`; `f` receives the pair `(C x1…xn, λ_::unit. that term)`. Same `if i > 0 then … orelse … else None` rhs (ML:183-184).

**mk_bounded_forall_equations** (ML:129-136): `P : T --> bool`; rhs = `if i > 0 then conj of constructor expressions else True`; constructor expression is `bounded_forall (λx1. … P (C x1…xn)) (i-1)` nests.

# 3. mk_test_term / mk_smart_test_term' — complete algorithm

`mk_test_term lookup mk_closure mk_if mk_let none_t return ctxt` (ML:245-315) is shared by four compilations that differ only in the plugged parameters:

| compilation | mk_closure (per var) | none_t | return | mk_if | mk_let |
|---|---|---|---|---|---|
| `mk_generator_expr` (ML:350-370) | `exhaustive_T (λv. t) depth` | `None` | `Some (genuine, [term_of v1,…] @ safe eval_terms)` (ML:345-348, 361-362) | `Quickcheck_Common.mk_safe_if genuine_only none_t` | `mk_safe_let_expr` |
| `mk_full_generator_expr` (ML:372-405) | `check_all (case_prod (λv tv. t))` if `T : check_all` else `full_exhaustive (case_prod (λv tv. t)) depth` (ML:389-397) | `None` | `Some (genuine, [tv1 (), …] @ safe eval_terms)` | same | `mk_safe_let_expr`, additionally substituting the let-bound var's term thunk by `λ_. mk_safe_term t` (ML:400-402) |
| `mk_fast_generator_expr` (ML:317-336) | `fast_exhaustive_T (λv. t) depth` | `()` | `throw_Counterexample [term_of v1,…]` | plain `mk_if` | plain `mk_let_expr` |
| `mk_validator_expr` (ML:413-428) | `bounded_forall_T (λv. t) depth` | `True` | `K False` | plain | plain |

Setup inside `mk_test_term`:
- `cnstrs`: assoc list of all datatype constructors in the theory, `(const_name, (arity, type_name))`, from `BNF_LFP_Compat.get_all` (ML:247-251).
- `is_constrt (Const (s, T), ts)`: true iff `s` is a known constructor, `length ts` equals its arity (fully applied) and `body_type T` is that constructor's datatype (ML:252-256).
- `mk_naive_test_term t = fold_rev mk_closure (map lookup (Term.add_free_names t [])) (mk_if (t, none_t, return) true)` (ML:257-258) — used when `smart_quantifier` is off: generate all frees at once, test the whole formula.
- `mk_test (vars, check) = fold_rev mk_closure (map lookup vars) check` (ML:259) — wraps `check` in generator closures for `vars`; the first list element becomes the outermost closure (`fold_rev`). `vars` come from `Term.add_free_names`, so ordering follows that function's accumulation (first-occurring free ends up innermost — a property of `Term.add_free_names`, not stated in these files).
- Top level (ML:313-314): `mk_smart_test_term = Quickcheck_Common.strip_imp #> (fn (assms, concl) => mk_smart_test_term' concl [] assms true)` — the goal is split into premises + conclusion (`strip_imp` body not in these files), initial `bound_vars = []`, initial `genuine = true`.

**`mk_smart_test_term' concl bound_vars assms genuine`** (ML:260-312), pseudocode:

```
vars_of t = free_names(t) \ bound_vars

case assms of
| [] =>
    (* all premises handled: generate remaining conclusion vars, test conclusion *)
    mk_test (vars_of concl,  mk_if (concl, none_t, return) genuine)
    (* i.e. if concl holds -> no counterexample (none_t); else -> return *)

| assm :: rest =>
    if optimise_equality (config, default true) andalso assm is "lhs = rhs" then
      try_equality (lhs, rhs)
        with fallback try_equality (rhs, lhs)
        with fallback default
    else default

try_equality (lhs, t) fallback_c:
  CASE A — t is a Free x (variable side):                      (ML:263-276)
    if x ∈ free_names(lhs) ∪ bound_vars then fallback_c
      (* x already generated, or the equation is recursive in x *)
    else  (* LET-BINDING: never generate x; compute it *)
      rec_call g = mk_smart_test_term' concl (vars_of assm ∪ bound_vars) rest g
      safe g     = (if x has a generator (lookup succeeds)
                    then mk_closure x else identity) (rec_call g)
        (* fallback path: on pattern-match failure of the let,
           exhaustively generate x instead *)
      mk_test (vars_of assm \ {x},      (* generate the OTHER vars of assm first *)
               mk_let safe x (try lookup x) lhs rec_call genuine)
        (* generated shape (safe variant, ML:235-243):
             catch_match (let x = lhs in <rest-test>)
                         (if genuine_only then None else safe false)   *)

  CASE B — t is a fully-applied constructor term C a1 ... an:   (ML:277-296)
    (checked by is_constrt (strip_comb t))
    fresh vars v1..vn (variant names "x"), fresh dummy_var
    new_assms  = [v1 = a1, ..., vn = an]
    bound_vars' = free_names(lhs) ∪ {v1..vn} ∪ bound_vars
    cont_t = mk_smart_test_term' concl bound_vars' (new_assms @ rest) genuine
    mk_test (vars_of lhs,               (* generate lhs's vars *)
             case lhs of C v1 ... vn => cont_t
                       | dummy       => none_t)
        (* built with Case_Translation.make_case; non-matching branch
           yields none_t = premise false = no counterexample here *)

  otherwise: fallback_c

default (assm, rest):                                           (ML:297-301)
  mk_test (vars_of assm,
           mk_if (¬ assm, none_t,
                  mk_smart_test_term' concl (vars_of assm ∪ bound_vars) rest)
                 genuine)
  (* generate exactly the vars this premise needs; if the premise fails,
     prune (none_t); else continue with the remaining premises *)
```

Key properties: variables are generated **lazily, premise by premise, in premise order** — each guard is hoisted as high as possible, i.e. tested as soon as all its variables have been generated, before later variables are generated at all. An equality premise `t = x` (either orientation) with `x` not yet generated becomes a `let`, eliminating a whole generator dimension. An equality `lhs = C a1…an` (either orientation) becomes a case split on `lhs` with the argument equalities `vi = ai` **prepended** to the premise list, recursively enabling nested pattern lets/splits. Both optimizations are gated by `optimise_equality`.

`mk_safe_let_expr` (ML:235-243) exact shape: `Quickcheck_Random.catch_match (Let t (λx. e genuine)) (if genuine_only then None else safe false)` — `catch_match` (from Quickcheck_Random, not in these files) catches ML pattern-match failure of underspecified functions; the recovery path re-runs with `genuine = false`.

Final expression: `λgenuine_only. λdepth. <test>` (ML:370, 405); the fast/validator versions are `λdepth. …` only (ML:336, 428). `mk_parametric_generator_expr` (ML:407-411) merges the per-cardinality goals into one function dispatching on a card index, with default `λ_ _. None` (via `Quickcheck_Common.gen_mk_parametric_generator_expr`, body not in these files).

# 4. check_all / enum — when complete enumeration is used

- In `mk_full_generator_expr` only (the default path, since `full_support` defaults true): per free variable, if `Sign.of_sort thy (T, @{sort check_all})` then `check_all` (no depth — complete enumeration) else `full_exhaustive … depth` (ML:389-397). So the decision is **per-variable sort membership**, not a computed cardinality.
- `size_matters_for thy Ts = not (forall (fn T => Sign.of_sort thy (T, @{sort check_all})) Ts)` (ML:526) is passed to `Quickcheck_Common.generator_test_goal_terms` (ML:528-530); its use (presumably: skip size iteration when all types are fully enumerable) is in quickcheck_common.ML, **not in these files**.
- Cardinality numbers are only used *inside* the `check_all` instances themselves via `length (Enum.enum :: 'a list)` (thy:358) — the framework never computes cardinality in the ML file. `Quickcheck_Common.mk_safe_if` is unrelated to cardinality: it is the guarded-if constructor used at ML:366/399 (body not in these files; from context it produces the genuine/spurious-aware conditional).

# 5. bounded_forall — where used

Only for **top-level free variables of whole goals**, in two places:
1. `mk_validator_expr` (ML:413-428): compiles a goal to `λdepth. bounded_forall (λx1. … bounded_forall (λxn. <if-then-else validity test>) depth …) depth :: natural ⇒ bool`; registered as batch validator `"exhaustive"` (ML:522-524, 554). Uses `none_t = True`, `return = K False` — result is "holds up to depth".
2. `mk_bounded_forall_generator_expr` (ML:430-441): wraps the validator into a counterexample-style tester returning `Some [dummy…]` (list of `Pure.dummy_pattern` reflected consts, one per free var + eval term — no real witness terms) when the validator returns False. Selected as the main tester only when config `quickcheck_bounded_forall` is true (ML:45, 473).

Nothing in these files uses `bounded_forall` for bounded quantifiers *inside* goal bodies.

# 6. Counterexample reconstruction — `(bool * term list) option`

- **The bool is the "genuine" flag**: `mk_return t genuine = Some (reflect_bool genuine, t)` (ML:345-348). It starts `true` (ML:314) and becomes `false` only on the recovery path of a safe let (`safe false`, ML:242) — i.e. when the counterexample was found after a pattern-match failure (underspecified function) and may be spurious. The compiled generator also takes a `genuine_only :: bool` argument; when true, those recovery paths yield `None` instead (ML:242, and inside `Quickcheck_Common.mk_safe_if`, not in these files).
- **Term list order**: `names = Term.add_free_names t []`, `frees = map Free (Term.add_frees t [])` (ML:353-354/376-377); the returned list is `map term_of frees @ map mk_safe_term eval_terms` (plain, ML:361-362) or `map (fn v => v $ ()) term_vars @ map mk_safe_term eval_terms` (full, ML:387-388), where `term_vars` are the `unit ⇒ term` thunk variables `t_<name>` in the same order as `names` (ML:380-384). So: **one term per free variable of the goal, in `Term.add_frees` order, followed by the eval_terms**. Matching back to variable names is done by the caller (Quickcheck framework, not in these files) by zipping with the same free-variable list.
- `mk_safe_term t = catch_match (term_of t) (reflected "unknown" constant)` (ML:338-343); `unknown :: 'a` is axiomatized and printed as `?` (thy:739-741) — eval terms that fail to evaluate show as `?`.
- Post-processing: if `quickcheck_pretty`, each returned term is passed through `Quickcheck_Common.post_process_term` (ML:486-487; body not in these files).

# 7. Config flags (exact names, defaults, effects)

All in ML:41-47 plus ML:546:
- `quickcheck_smart_quantifier` (`smart_quantifier`), default **true**: use `mk_smart_test_term` (per-premise lazy generation) vs `mk_naive_test_term` (ML:315).
- `quickcheck_optimise_equality` (`optimise_equality`), default **true**: enable let-binding/case-splitting of equality premises (ML:306-311). (There is **no `optimise_show` flag** — that name does not occur; the questioner likely means this one.)
- `quickcheck_fast` (`fast`), default **false**: use exception-based `mk_fast_generator_expr` (ML:472).
- `quickcheck_bounded_forall` (`bounded_forall`), default **false**: use `mk_bounded_forall_generator_expr` as tester (ML:473).
- `quickcheck_full_support` (`full_support`), default **true**: use `mk_full_generator_expr` (full_exhaustive/check_all with term thunks); otherwise plain `mk_generator_expr` (ML:474).
- `quickcheck_pretty` (`quickcheck_pretty`), default **true**: post-process counterexample terms (ML:486-487).
- `quickcheck_exhaustive_active` (`active`), default **true**: registered with the tester so quickcheck runs it (ML:546, 552).

# 8. Rejected types — exact check

`contains_recursive_type_under_function_types` (ML:190-192):
```
exists (fn (_, (_, _, cs)) => cs |> exists (snd #> exists (fn dT =>
  (case Old_Datatype_Aux.strip_dtyp dT of
    (_ :: _, Old_Datatype_Aux.DtRec _) => true | _ => false)))) descr
```
i.e. any constructor argument whose stripped dtyp is a **recursive occurrence (`DtRec`) under at least one function arrow** (non-empty binder list). If so, `instantiate_datatype` skips instantiation entirely with message "Creation of <name> failed because the datatype is recursive under a function type" (ML:209-211). A second guard exists inside the equation builders: `gen_mk_aux_call`/`mk_aux_call` raise exception `FUNCTION_TYPE` (ML:71, 108, 156) if the recursive call has function-type arguments (`fTs` non-null) — unreachable in practice because of the pre-check; no handler for `FUNCTION_TYPE` exists in this file. Non-recursive occurrences under function types are fine (the `fun` instance handles them via the class constraint).

# 9. quickcheck_common.ML interaction and code-generator dependencies

Invoked from quickcheck_common.ML / other infrastructure (bodies **not** in the provided files — only call sites verifiable here):
- `Quickcheck_Common.define_functions` (ML:203-205): defines the mutually recursive generator functions inside the instantiation target.
- `Quickcheck_Common.datatype_interpretation` (ML:535-537, 550-551) and `BNF_LFP_Compat.interpretation` + `Quickcheck_Common.ensure_sort` (ML:539-544): datatype-plugin hooks (`quickcheck_exhaustive`, `quickcheck_full_exhaustive`, `quickcheck_bounded_forall`) that derive instances for every new datatype whose argument sorts can be satisfied; `Quickcheck_Common.compat_prefs` (ML:250, 540, 543) selects the old-datatype compatibility view.
- `Quickcheck_Common.strip_imp`, `mk_safe_if`, `reflect_bool`, `post_process_term`, `gen_mk_parametric_generator_expr`, `generator_test_goal_terms` (ML:314, 366/399, 348, 487/508, 408, 529).
- Registration: `Quickcheck.add_tester ("exhaustive", (active, test_goals))`, `add_batch_generator`, `add_batch_validator` (ML:552-554).
- There is **no "generator_dseq compilation"** in these two files; DSeq/`Predicate` are not referenced anywhere in them (that machinery belongs to other Quickcheck files).

**Hard dependencies on Isabelle's code generator with no HOL4 analog:**
- `Code_Runtime.dynamic_value_strict` with code target `"Quickcheck"` (ML:467, 477-482, 501-505, 517-519): compiles the constructed HOL term to ML at runtime and injects the resulting closure back through `Proof_Data` slots (`Data`, ML:446-457) via the named `put_counterexample` / `put_counterexample_batch` / `put_validator_batch` hooks (ML:463-465).
- `Code_Evaluation.term/App/Const/Abs/term_of/valtermify/termify` and `Typerep` — the reflected-term infrastructure used for counterexample reconstruction (thy: throughout; ML:169-181, 338-343).
- `Code_Numeral.natural` as the executable size type (ML signature lines 13-19, 493-494, 513, 524).
- `code_printing` serialization of `throw_Counterexample`/`catch_Counterexample` to ML exceptions (thy:645-649).
- `Quickcheck_Random.catch_match` (ML:240, 342): a code-generator-level catch of ML `Match` exceptions.
- `[code_unfold]` declarations on `orelse` and all `valtermify_*`/`termify_*` helpers (thy:15, 188, 257, 267, 316, 391-395, 453, 479-484) exist purely to make the generated code efficient.

Not present in these files (asked about but absent): the `enum` class definition, `list`/`char`/`bool` exhaustive instances, `Quickcheck_Common.mk_safe_if`'s body, `strip_imp`'s body, `post_process_term`, the size-iteration policy of `generator_test_goal_terms`, and any `fast_exhaustive` instances or derivation code.
