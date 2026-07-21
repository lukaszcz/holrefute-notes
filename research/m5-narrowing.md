# M5 narrowing research: Isabelle's narrowing-based Quickcheck and its native-SML reimplementation

*Date: 2026-07-21.*

*Method: full line-by-line reads of the `.agent-files/source/` snapshots
`narrowing_generators.ML` (549 lines), `Narrowing_Engine.hs` (119
lines), `PNF_Narrowing_Engine.hs` (294 lines),
`Quickcheck_Narrowing.thy` (335 lines) — all four verified
byte-identical (`diff`) to the Isabelle2025-2 distribution at
`~/.local/opt/Isabelle2025-2/src/HOL/{Tools/Quickcheck/,}`; the
narrowing sections of `papers/bulwahn-cpp2012-quickcheck.txt` (§5,
316–390), `papers/bulwahn-phdthesis-2013.txt` (ch. 5, 2845–3630), and
`papers/runciman-smallcheck-2008.txt` (§3–4, esp. the Lazy SmallCheck
implementation ~480–600); Isabelle `src/Tools/quickcheck.ML` for
option defaults (164, 174); and, on the HOL4 side,
`src/HolRefute/Refute_Eval.sig` (full), `Refute_QC.sml` (full),
targeted reads of `Refute_EvalSML.sml`, `Refute_EvalCompute.sml`,
`Refute_EvalCv.sml`, `Refute_Extract.sml`,
`src/compute/src/computeLib.sml` (COND skip, 304–310),
`src/portableML/poly/Susp.sml` (full), and PLAN.md §1.2/§3.3/M5. All
line references are exact against these copies. Anything not verified
is marked OPEN.*

## Table of contents

1. [Data model](#1-data-model)
2. [The plain refinement engine (`Narrowing_Engine.hs`)](#2-the-plain-refinement-engine)
3. [The PNF engine (`PNF_Narrowing_Engine.hs`)](#3-the-pnf-engine)
4. [The ML driver (`narrowing_generators.ML`)](#4-the-ml-driver)
5. [Native SML analysis for HolRefute](#5-native-sml-analysis-for-holrefute)
6. [Open questions / owner decisions](#6-open-questions--owner-decisions)

---

## 1. Data model

All object-level types live in `Quickcheck_Narrowing.thy` and are
code-generated into the Haskell module `Generated_Code`; the engines
are handwritten Haskell that pattern-match on the generated types.

### 1.1 `narrowing_type`, `narrowing_term`

- `narrowing_type = Narrowing_sum_of_products "narrowing_type list
  list"` (thy 52–53): the *shape* of a type truncated at the current
  depth — outer list = constructors (sum), inner list = argument
  types of that constructor (product). `bool` ↦ `T [[],[]]`; `nat` at
  depth d unrolls d levels (thesis 3159–3175). Depth-0 unrolling of a
  recursive occurrence is `Narrowing_sum_of_products []` — the empty
  sum (see §1.4).
- `narrowing_term = Narrowing_variable "integer list" narrowing_type
  | Narrowing_constructor integer "narrowing_term list"` (thy
  55–57): a partial constructor term. Variables ("holes") carry their
  *position* — the path of argument indices from the root (thesis
  3177–3187: positions replace the fresh names of the abstract
  description) — plus the shape available for refining them.
  Constructors are identified by index into the sum-of-products list.

### 1.2 `narrowing_cons`, the `narrowing` class, seriesization

- `narrowing_cons = Narrowing_cons narrowing_type
  "(narrowing_term list => 'a) list"` (thy 59–60): a shape paired
  with one *conversion function* per constructor, rebuilding a real
  value of type `'a` from the argument partial terms.
- `type_synonym 'a narrowing = "integer => 'a narrowing_cons"` (thy
  94) and `class narrowing = fixes narrowing :: "integer => 'a
  narrowing_cons"` (thy 147–148).
- **"Seriesization" here** = exactly Lazy SmallCheck's notion, not
  original SmallCheck's. SmallCheck: `type Series a = Int -> [a]` — a
  depth-indexed *list of ground values* (runciman ~184). Lazy
  SmallCheck: `type Series a = Int -> Cons a` with `data Cons a =
  Type :*: [[Term] -> a]` (runciman §4.5–4.6) — a depth-indexed
  *symbolic description* (shape + converters). Isabelle's
  `'a narrowing` is the Lazy SmallCheck form verbatim; ground values
  only ever materialize through `conv` at property-application time,
  and holes materialize as sentinel `error` calls (§1.3). So a
  "series" enumerates constructor *shapes to depth d*, never values.

### 1.3 Combinators (`cons`/`conv`/`apply`/`sum`) and depth threading

- `cons a d = Narrowing_cons (Narrowing_sum_of_products [[]])
  [(λ_. a)]` (thy 96–98) — one nullary alternative; ignores depth.
- `conv cs (Narrowing_variable p _) = error (marker # map toEnum p)`;
  `conv cs (Narrowing_constructor i xs) = (nth cs i) xs` (thy
  100–103). `marker` is `'\0'` (thy 88–90); `nth`/`error`/`toEnum`
  are Haskell-printed aliases (thy 76–86). This is the *only* place
  holes become sentinel exceptions.
- `apply f a d` (thy 109–118): if `d > 0`, take `f`'s alternatives at
  `d` and the argument generator `a` at `d − 1`; prepend the
  argument's shape `ta` to every product; each conversion function
  peels one `narrowing_term` and converts it (`λ(x#xs). cf xs (conv
  cas x)`). The `shallow = non_empty ta` guard (thy 105–107, 115–117)
  drops alternatives whose argument type has no constructors at
  `d − 1`. If `d = 0`: empty sum — no alternatives at all.
- `sum a b d` appends both sums and both converter lists (thy
  120–125).
- Two `fundef_cong` lemmas (thy 127–143) declare that `sum` uses its
  arguments at the same `d` and `apply` uses the argument generator
  only at `d' < d`. **This is why depth is threaded through the
  logical definitions at all**: it makes the recursive per-datatype
  generator equations admissible for Isabelle's function package
  (recursion decreases the depth), where the thesis-era code had to
  *axiomatize* the instances because the type description is an
  infinite tree (thesis 3489–3502). The Haskell semantics is
  unchanged; depth-d truncation of the shape is what bounds the plain
  engine's search (§2.5).

### 1.4 Deriving `narrowing` instances (ML side)

`mk_equations` (ML 148–171) builds, per datatype τ of a mutual group,
`narrowing_τ = sum (consexpr C₁) (sum … (consexpr Cₙ))` with
`consexpr C = apply … (apply (cons C) gen_arg₁) … gen_argₖ`
(`mk_consexpr` ML 159–161, `mk_cons`/`mk_apply`/`mk_sum` ML 131–143;
`narrowingT T = integer --> T narrowing_cons` ML 129). Recursive
occurrences use the simultaneously-defined constant (`mk_aux_call` ML
152–157). Types **recursive under a function type** raise
`FUNCTION_TYPE` (ML 125, 155) / are detected by
`contains_recursive_type_under_function_types` (ML 173–175) and the
whole instantiation is silently skipped (ML 182–189) — such types
simply have no `narrowing` instance. Instantiation is registered as a
datatype-plugin interpretation under sort `narrowing` (ML 545–546).

Non-datatype instances in the theory: `set` (thy 226–233, `apply
(cons set) narrowing` over lists), `int`/`integer` (thy 263–292):
`drawn_from (around_zero d)` (thy 238–247) — a *flat* depth-dependent
enumeration `[0, 1, −1, …, d, −d]` where each value is a nullary
"constructor", exactly Lazy SmallCheck's `drawnFrom` (runciman
~475–495).

### 1.5 `partial_term_of`

Class `partial_term_of = typerep + fixes partial_term_of :: 'a itself
=> narrowing_term => Code_Evaluation.term` (thy 68–69) converts a
partial `narrowing_term` back into Isabelle's reflected term type for
display. Everything is proved with the one-liner
`partial_term_of_anything: partial_term_of x nt ≡ t` (thy 71–72) —
the function is logically unconstrained; only its *code equations*
matter:

- variable equation (ML 102–109): `partial_term_of ty
  (Narrowing_variable p tt) ≡ Code_Evaluation.Free (STR ''_'') …` —
  **holes display as the wildcard `_`**.
- per-constructor equation (`mk_partial_term_of_eq` ML 73–91):
  `partial_term_of ty (Narrowing_constructor i [a₁…aₖ]) ≡ App (… App
  (Const C typerep) (partial_term_of a₁)) … (partial_term_of aₖ)`.
- `int`/`integer` overrides (thy 274–281, 294–301) decode the
  `around_zero` constructor index back to the number (`i mod 2 = 0 ⇒
  −i div 2`, else `(i+1) div 2` — matching the `[0,1,−1,2,−2,…]`
  order), variables again ↦ `Free ''_''`.
- instances are auto-created for every datatype with a `typerep`
  instance (`ensure_partial_term_of` ML 64–68, code eqns 116–118).

### 1.6 `ffun`/`cfun` function finitization

Functions cannot be narrowed directly, so function-typed *quantified
variables* are replaced by finite descriptions:

- `('a,'b) ffun = Constant 'b | Update 'a 'b ('a,'b) ffun` with
  `eval_ffun` = last-update-wins lookup (thy 181–191); `'b cfun =
  Constant 'b` with `eval_cfun` = constant function (thy 193–200).
  Both carry the `quickcheck_narrowing` plugin (thy 181, 193), so they
  get `narrowing` + `partial_term_of` instances like any datatype.
- `finitize_functions` (ML 352–388) rewrites each bound variable of
  type `dT → rT`: if `dT` is itself a function type ⇒ `cfun rT'`
  applied through `eval_cfun` (constant functions only — the
  higher-order-domain fallback, ML 366–368); otherwise ⇒ `ffun dT rT'`
  through `eval_ffun` (ML 369–371); recursing into the range and
  through product components via `map_prod` (ML 373–382). The goal is
  β-adjusted by substituting `λx. eval_ffun f x`-style wrappers for
  the original variables (ML 384–387).
- Counterexample values are mapped back to `fun_upd` chains by
  `eval_finite_functions` (ML 390–401) inside `post_process` (ML
  440–441). Controlled by `quickcheck_finite_functions` (default
  true, ML 28).

### 1.7 Depth summary

Depth appears in three distinct roles: (a) the generator argument
that truncates shapes (`apply` decrements; the *plain* engine's only
bound, §2.5); (b) the PNF engine's refinement bound `length p < d`
(PNF 109) with the generator depth **hard-wired to 100** in
`exists`/`all` (thy 155–162, `FIXME` comment thy 155); (c) the ML
driver's outer loop over sizes `0..size` (ML 271–311), with
`Quickcheck.size` default **10** (quickcheck.ML 164). Arguments of a
multi-argument property all get the *same* depth (Engine 101–108
passes `d` unchanged; only nesting inside a term burns depth) —
SmallCheck's same-depth-per-argument convention.

---

## 2. The plain refinement engine

`Narrowing_Engine.hs`, used when the (prenexed) goal has no
existentials. Direct descendant of Lazy SmallCheck's implementation
(runciman §4.6); `refine`/`refineList`/`new`/`answer` are near-verbatim.

### 2.1 Symbolic variables and refinement

- `Pos = [Int]` (Engine 10). `new p ps` (14–16): for shape `ps`,
  produce one `Narrowing_constructor c` per alternative, arguments
  all fresh variables at positions `p++[i]` with the sub-shapes.
- `refine t pos` (18–20): walk `t` down `pos`; at the variable,
  replace by `new`. `refineList xs (i:is)` (22–23) does the same
  through a top-level argument list (head of the position indexes the
  argument). Refining a depth-exhausted variable (shape `[]`) yields
  the empty list — that branch is silently *passed over* (counted as
  tested, see 2.4) — this is the plain engine's depth cutoff.
- `total` (27–29) computes all ground completions of a partial term —
  **dead code** in the current engine (no call site; reported
  counterexamples stay partial). Useful as the grounding primitive
  for HolRefute certification (§5.6).

### 2.2 Sentinel exception protocol

- Building the value: the `Testable` function instance (101–108)
  fetches `Narrowing_cons t c = narrowing d`, converts the argument
  partial term with `conv c` — every hole becomes
  `error ('\0' : map toEnum pos)` (thy 100–103). Because Haskell
  constructors are non-strict, these error thunks sit inside the
  built value unevaluated.
- Observing: `answeri a known unknown` (33–39) does
  `try (evaluate a)`; `Right b` ⇒ `known True b`;
  `Left (ErrorCall ('\0':p))` ⇒ `unknown (map fromEnum p)` — **the
  exception is Haskell's `ErrorCall`, payload = the sentinel byte
  `'\0'` followed by the demanded variable's position, one `Char` per
  path index**; any other exception is re-thrown.
- `answer genuine_only a known unknown` (41–44) additionally catches
  `PatternMatchFail` — an incomplete pattern match in the generated
  code, i.e. an underspecified function — and returns
  `known False genuine_only`: first component "not genuine", second
  the test verdict. With `genuine_only = False` the verdict is
  `False` ⇒ reported as a *potential* counterexample; with
  `genuine_only = True` it is `True` ⇒ the test is treated as passed
  and skipped. **This is the `catch_match` analog** of the
  exhaustive/random generators.

### 2.3 The `Testable`/`Result` compilation of the property

`Result { args :: [narrowing_term], showArgs :: [narrowing_term ->
String], apply_fun :: [narrowing_term] -> Bool }` (82–86). `property`
peels function arguments one at a time (101–108): argument n starts
as `Narrowing_variable [n] t`, `apply_fun` converts through `conv`,
`showArgs` uses `show . partial_term_of` (so holes print `_`,
§1.5). The `Bool` base instance reverses the collected argument list
(97–99). `run a = let P f = property a in f` (90–91),
`refute genuine_only r = ref genuine_only r (args r)` (62–63).

### 2.4 The refute driver

```
ref g r xs = eval g (apply_fun r xs)
               (\genuine res -> if res then return 1 else report genuine r xs)
               (\p -> sumMapM (ref g r) 1 (refineList xs p))     -- 58–60
```

Depth-first search over the refinement tree, **re-evaluating the
property from scratch at every node**. `report` (51–53) prints
`SOME (true|false, [reified terms])` — an *ML expression in text
form* (the `Show` instances 71–80 print `Typerep`/`Term` as ML
constructor syntax) — flushes, and `exitWith ExitSuccess`;
`sumMapM` (65–67) counts tests. `depthCheck` (112–114) runs one
depth and prints `NONE` if the search exhausts. (`smallCheck` 116–117
exists but is unused — the 0..size iteration lives in the ML driver,
§4.3.)

### 2.5 Where laziness is essential

1. **Non-strict constructor fields**: `conv` must be able to build
   `Suc (error …)` without raising. This is the load-bearing use — a
   strict language cannot build this value at all without changing
   the data representation (§5.1).
2. **Demand-driven evaluation**: `evaluate` forces only the WHNF of
   the `Bool`; which hole raises first is exactly the first hole the
   property *needs* (lazy `&&`/pattern matching order determines
   demand — Lazy SmallCheck's §4.2 "laziness is delicate" discussion
   applies verbatim: conjunct order changes pruning, runciman
   ~440–470).
3. **Call-by-need sharing** within one evaluation: a forced subterm
   is not re-forced.
4. Incidental, *not* essential: lazy list comprehensions in
   `new`/`refineList` (small finite lists), the lazy `r = run …` knot
   in the `Testable` instance (101–108), and `treeOf`'s
   `f undefined` trick in the PNF engine (see §3.6).
Nothing in the *protocol between runs* is lazy: every refinement
candidate is a fresh, independent evaluation.

No depth check appears anywhere in the engine — bounding is entirely
via the depth-truncated shapes inside the terms (§1.3, §2.1).

---

## 3. The PNF engine

`PNF_Narrowing_Engine.hs` ("A narrowing-based Evaluator for Formulas
in Prefix Normal Form based on the compilation technique of
LazySmallCheck", 1–3). Same sentinel protocol, entirely different
driver: a persistent *quantifier/refinement tree* replaces the
stateless DFS, to support existentials. Abstract description with a
worked example: thesis §5.3 (2968–3110, figure 5.1); implementation:
thesis §5.4 (3136–3530) — the snapshot code matches the thesis
listings almost token-for-token.

### 3.1 Data structures

- `data Quantifier = Existential | Universal` (19).
- `data Truth = Eval Bool | Unevaluated | Unknown` (21): a leaf is
  `Unevaluated` (never tested), `Unknown` (refinement hit the depth
  bound), or decided.
- `conj`/`disj` (23–39): three-valued operators per the thesis truth
  table (thesis ~2980): `False` dominates `conj`, `True` dominates
  `disj`; between the indefinites, `conj` prefers `Unevaluated`
  (`U ∧ X = X`) and `disj` prefers `Unknown` (`U ∨ X = U`). Rationale
  (thesis 3095–3106): the tool searches for *false*; under `∨` an
  unknown disjunct already blocks falsity, so evaluating the other is
  pointless; under `∧` the unevaluated conjunct could still deliver
  `False`, so it must stay schedulable. (A prover would invert both
  choices.) `ball`/`bexists` fold these over subtree values (41–42).
- `data Tree = Leaf Truth | Variable Quantifier Truth Pos
  narrowing_type Tree | Constructor Quantifier Truth Pos [Tree]`
  (44–46). `Variable` = an unrefined quantified variable (one child);
  `Constructor` = a refined one (one child per constructor).
  **Three-valued caching**: every inner node caches the truth value
  of its subtree (`value_of` 48–51); `update` (71–82) writes a leaf
  verdict and recomputes cached values along the path only
  (`ball`/`bexists` chosen by the node's quantifier, 82), so the
  root's value is always current and `find` can steer by cached
  values without re-walking decided subtrees.
- `data Edge = V Pos narrowing_type | C Pos Int; type Path = [Edge]`
  (53–54): a root-to-leaf path doubles as the description of one
  assignment of partial terms.

### 3.2 The loop

`refute exec genuine_only d t` (102–112):

1. `find t` (62–67): depth-first path to the first leaf that is
   `Unevaluated` (at `Constructor` nodes, the first `Unevaluated`
   child — cached values make this O(path)).
2. Rebuild the partial argument list from the path: `terms_of []
   path` (128–137) buckets edges by leading position index and
   reassembles `narrowing_term`s (`term_of` 124–126).
3. `answer genuine_only (exec terms)` (108, §3.4): `Known b` ⇒
   `update path (Eval b) t`; `Refine p` ⇒ if `length p < d` then
   `refine_tree path p t` else `update path Unknown t` (109) — **the
   depth bound is engine-side here** (position length ≈ constructor
   nesting), because the generator depth was fixed at 100 (thy
   155–162).
4. Loop while the root is `Unevaluated`; stop on `Eval b`/`Unknown`
   (110–112).

`refine_tree es p t` (93–98): `replace` (86–91) walks the path prefix
up to the critical position and substitutes the `Variable` node by a
`Constructor` node with one branch per constructor alternative, each
branch being fresh `Variable` spines (positions `p++[i]`) wrapped
around **a copy of the old subtree `t`** — subtree duplication is
how one refinement multiplies the pending work below it (thesis:
"duplicates subtrees in case of refinements", cpp2012 383–386).

### 3.3 Result extraction

`depthCheck` (114–118): root `Eval False` ⇒ print
`SOME (show counterexample)`, else `NONE`. Extraction:

- `exampleOf` (255–264): at a Universal node take *the* false branch
  (`termlist_of` 211–227 finds the child with `value_of = Eval
  False`, reassembling the constructor term across split positions
  via the `fixp` re-scan 226–227); at an Existential node take *all*
  false branches (`alltermlist_of` 229–248) — the counterexample must
  show that every witness candidate fails.
- `Example` is reified to `Counterexample` (266–273) whose `Show`
  instance prints literal ML constructor text
  `Narrowing_Generators.Universal_Counterexample …` etc. —
  the ML side `datatype counterexample` (ML 14–16, 324–327) is the
  mirror image; `reifysOf` (290–293) supplies the per-quantifier
  `partial_term_of` reifiers stored in the `Property` value.
- `checkOf` (280–283) and `treeOf` (285–288) destructure the
  generated `Property` value (thy 150–153: `Universal ty (term ⇒
  property) reifier | Existential … | Property bool`): `checkOf`
  yields the `[narrowing_term] -> Bool` evaluator, `treeOf` the
  initial `Variable`-spine tree. Both walk the property by applying
  the quantifier body to `undefined` (287–288, 292–293) — safe only
  by laziness (the body is not inspected, only the spine).
- Lines 170–210 are a commented-out earlier draft (dead).

### 3.4 Sentinel/genuineness differences from the plain engine

`answeri` (143–149) identical. `answer` (151–154) catches
`PatternMatchFail` ⇒ `known genuine_only`: with `genuine_only =
False` the leaf becomes `Eval False` — the stuck test is treated as a
*counterexample*, and the ML side's cookie for the existential path
marks **every** PNF counterexample genuine (`(K true, …)` ML 472;
`pair true` ML 479). So the potential/genuine distinction collapses
to "genuine" on the PNF path — a known imprecision. With
`genuine_only = True` stuck tests count as passed, as in the plain
engine.

### 3.5 When Isabelle selects PNF vs plain

`test_term` (ML 451–518): the goal's frees are universally closed (ML
459), rewritten to prenex form by `make_pnf_term` (ML 406–413; rewrite
set = `all_simps`/`ex_simps` *reversed* (prenexing) + `iff_conv_conj_imp`
+ `not_ex` + `not_all` + `Ex1_def`). Then:
`Config.get ctxt allow_existentials andalso contains_existentials
pnf_t` (ML 462, 421–422; `quickcheck_allow_existentials` default
**true**, ML 27) ⇒ PNF path; else plain path. The chosen engine file
is written as module `Narrowing_Engine` either way (ML 240, 254–255)
— both files declare `module Narrowing_Engine` — so `Main` (ML
243–250) is engine-agnostic. With `allow_existentials = false` an
existential goal falls into the plain branch, where the leftover
`∃` in the body is simply a non-executable constant ⇒ "Conjecture is
not executable" (ML 483, 515).

### 3.6 Laziness in the PNF engine specifically

Beyond §2.5 (which applies to `exec` evaluation unchanged): the tree
operations themselves are all strict-safe *except* `treeOf`/
`reifysOf`/`checkOf`'s `f undefined` spine walks (285–293) — a
strict port must either thread a dummy `narrowing_term` (a
`Narrowing_variable` works: the body is only ever *applied*, and in
`checkOf`'s case applied to the real terms) or restructure `Property`
so the spine is first-order data. Everything else (find/update/
replace/terms_of) is ordinary strict functional programming.

---

## 4. The ML driver

### 4.1 Registration, gating, options

- Tester name **"narrowing"**, registered with its `active` config
  (ML 547); `quickcheck_narrowing_active` default **false** (ML 539)
  — narrowing is opt-in, unlike exhaustive.
- `test_goals` (ML 520–534) refuses (with a hint message) unless
  `$ISABELLE_GHC` is set; polymorphic goals are monomorphized by the
  shared `Quickcheck_Common.instantiate_goals` (ML 524).
- Options: `quickcheck_allow_existentials` (true, ML 27),
  `quickcheck_finite_functions` (true, ML 28),
  `quickcheck_narrowing_overlord` (false, ML 29; keeps the temp dir),
  `quickcheck_narrowing_ghc_options` ("", ML 30), plus the shared
  `Quickcheck.genuine_only` (false), `quiet`, `verbose`, and
  `Quickcheck.size` (**10**, quickcheck.ML 164) read at ML 454–457.
  There is no separate depth option — `size` *is* the depth bound.

### 4.2 Goal compilation (what code is emitted)

Two paths in `test_term` (ML 451–518), both ending in
`dynamic_value_strict` (ML 314–319) which drives Isabelle's code
generator on target `"Haskell_Quickcheck"` (ML 195; a derived Haskell
target, thy 14, with `integer` printed as `Prelude.Int` thy 28–31 and
a handful of printing tweaks thy 16–47, 303–322):

- **plain path** (ML 487–517): abstract the frees (`λx₁…xₙ. goal`,
  ML 488–490), `finitize_functions` on the abstraction (ML 490–491),
  wrap in `ensure_testable` (ML 492–494) — a logical identity (thy
  174–176) whose class `is_testable` (thy 164–172: `bool` and
  `fun ("{term_of, narrowing, partial_term_of}") is_testable`) plus a
  `[code]` equation mentioning bool-instance dictionaries (thy
  216–222) forces all needed class instances into the generated
  code. The generated `Generated_Code.hs` therefore contains: the
  datatypes, all reachable function definitions, `narrowing` +
  `partial_term_of` instances, and `value () = <the λ-term>`; the
  engine's `Testable` machinery consumes it as a curried
  `a -> b -> … -> Bool`.
- **PNF path** (ML 462–485): `strip_quantifiers` (415–419),
  finitization applied to the quantifier binders (`wrap` 464–467),
  then `mk_property` (424–432) rebuilds
  `Quickcheck_Narrowing.all/exists (λx. …) (Property body)`, so
  `value ()` is a `property` value carrying, per quantifier, the
  depth-100 `narrowing_cons` conversion and the `partial_term_of`
  reifier (thy 155–162).
- **Premises/conditions get no special treatment on either path** —
  no analog of exhaustive's `mk_smart_test_term` premise
  decomposition; premises remain `⟶` in the body and are pruned
  dynamically by lazy evaluation (the cpp2012 red-black-tree
  discussion, 358–364, presents this as narrowing's substitute for
  smart quantifiers).

### 4.3 The run loop and the answer protocol

`value` (ML 216–312): write includes + engine (`pnf_narrowing_engine`
iff `contains_existentials`, ML 254–255; files read at ML 200–204) +
`Generated_Code.hs` + `Main.hs` (`main = getArgs >>= \[potential,
size] -> Narrowing_Engine.depthCheck (read potential) (read size)
(Generated_Code.value ())`, ML 243–250 — the first argument is
`genuine_only` despite the name); compile with GHC once (ML
257–268); then `with_size genuine_only k` for k = 0, 1, …, `size`
(ML 271–311): run the executable with `(genuine_only, k)`, read
stdout; `"NONE"` ⇒ next k; otherwise the last nonempty line (ML
291–292) is *ML source text* which is compiled and executed to stash
the counterexample closure in `Proof_Data` (ML 293–299, cookies
`put_counterexample`/`put_existential_counterexample`, ML 335–350) —
a reflection protocol HolRefute does not need (native substrate
already reconstructs terms via in-process tables).

**Genuine/potential loop** (plain path): `is_genuine = SOME (true,_)`
(ML 495–496); a potential hit is pretty-printed with a "Quickcheck
continues to find a genuine counterexample..." message and the loop
restarts at the *next* size with `genuine_only := true` (ML
300–308). PNF path: `is_genuine = K true` (ML 472) — no retry ever.

### 4.4 Counterexample post-processing

Plain: `counterexample_of` zips frees with `post_process`-ed terms
(ML 497–498; `post_process = perhaps post_process_term ∘
eval_finite_functions`, 440–441). PNF: `mk_terms` (443–449) keeps
only the *universal* positions and builds, per universal variable, a
`mk_case_term` (434–438): descending the `counterexample` tree, an
`Existential_Counterexample` becomes a `case` expression over that
existential variable's tried instantiations — reproducing thesis
§5.4.4's `m = case n of Zero ⇒ Suc _ | Suc _ ⇒ Zero`. Note the case
scrutinees are the (existential) variables — the binding is not a
ground assignment.

---

## 5. Native SML analysis for HolRefute

Target: reimplement both engines natively in Poly/ML — no GHC, no
process boundary, no text-reflection protocol.

### 5.1 Replacing laziness: lazy extraction

The one load-bearing Haskell feature is non-strict constructor
fields (§2.5). In strict SML a hole cannot live inside a value of the
*ordinary* extracted datatype; the representation must change:

- Every extracted datatype gets suspended fields:
  `datatype nat = Zero | Suc of nat Susp.susp` — and holes are
  `Susp.delay (fn () => raise Hole pos)`. A memoizing suspension
  library already exists in-tree:
  `src/portableML/poly/Susp.sml` (`delay`/`force` with `VAL|THUNK`
  ref — memoized, giving call-by-need sharing within a run;
  Poly/ML-only, which matches HolRefute's Poly-only status). Base
  types (`IntInf.int`, …) are whole-value holes: represent leaf
  positions as `int Susp.susp` too.
- Every extracted function forces its scrutinee at each match site
  (`case Susp.force x of …`); the pattern-match compilation in
  `Refute_Extract` must emit forcing at exactly case/equality sites
  and nowhere else, preserving the demand order of lazy evaluation
  for the *first-order* fragment. SML's `andalso`/`orelse` are
  already short-circuit, matching Haskell `&&`/`||` demand on the
  left conjunct; note Haskell's `a && b` never demands `b` when `a`
  is `False` and neither does `andalso` — demand semantics coincide.
- Equality: `Refute_Extract` already emits its own structural
  equality functions (`eq_refute_N`, Refute_Extract.sml 180, 405–500)
  rather than polymorphic equality — necessary here, since Poly/ML
  structural equality on a `susp` (a `ref`) would compare
  references, not force. The lazy variant emits forcing equalities;
  incremental forcing during equality is precisely lazy `==`'s
  demand.
- `conv` becomes ordinary: `Narrowing_variable p _ ⇒ Susp.delay (fn
  () => raise Hole p)` wrapped per field. A dedicated
  `exception Hole of int list` replaces the string-encoded
  `ErrorCall`; no sentinel byte or `toEnum` marshalling is needed
  in-process.

Cost: this is a *second extraction mode* in `Refute_Extract` (lazy
datatypes, forcing matches, lazy equalities, `Hole`), not a tweak of
the strict one — the emitted programs are different. The strict mode
must remain for exhaustive/random (thunk overhead would slow them for
nothing).

### 5.2 Does sentinel-exception + re-run-from-scratch work strictly?

Yes, and it is *simpler* than in Haskell:

- The protocol between refinement steps never relies on laziness —
  each candidate evaluation is independent in Haskell too (§2.5). The
  strict port evaluates `apply_fun args` inside
  `(SOME (f ()) handle Hole p => NONE-with-p | Match => stuck)`;
  SML exceptions are precise and evaluation order deterministic, so
  the "first demanded hole" is well-defined without the imprecise-
  exceptions caveat of GHC (runciman ~530: GHC may report any of
  several demanded holes; SML reports exactly the first in
  evaluation order — same soundness, deterministic).
- The `catch_match` analog is `handle Match` — already the planned
  convention for the native substrate (PLAN §3.3 native bullet:
  "`catch_match ⇒ handle Match`"); partial matches arise from
  extraction of underspecified `case`s exactly as in generated
  Haskell.
- Complexity: identical asymptotics to the Haskell engines. Number
  of property evaluations = number of nodes in the refinement search
  (plain: DFS tree; PNF: one evaluation per `find` iteration); each
  evaluation costs one property run over partial values. Overheads
  vs. Haskell: none structural. Overheads vs. *strict ground*
  enumeration: a constant factor per constructor
  (allocation + ref + forced-flag indirection, typically 2–4×) plus
  loss of unboxed representations; the payoff is the exponential
  pruning whenever the property is lazy in some argument part (LSC
  paper Table: 109600 → 1716 tests, runciman §4.1–4.2), and the
  ability to handle `∃` over infinite types at all. For fully strict
  properties, narrowing degrades to enumeration-with-overhead plus
  extra partial candidates (runciman §4.4 `prop_set`: LSC 2378 vs.
  SC 1957 tests) — narrowing complements, and must not replace, the
  strict strategies.

### 5.3 Fit with the strategy seam and the plan IR

- **Seam** (`Refute_Eval.sig` 21–23, 42–46; M2-D1): `strategy =
  Exhaustive | Random of {seed}`, `compile : config -> strategy ->
  plan list -> compile_result`. Adding a `Narrowing of {…}` variant
  is mechanically compatible: every substrate matches on `strategy`
  and can answer `Inapplicable` (sig 38–40); `Auto` falls through
  (Refute_QC.sml 277–294). A narrowing *backend* (like
  `exhaustive_backend`/`random_backend`, Refute_QC.sml 466–481)
  dispatching `strategy_run (Narrowing …)` fits the registry.
- **Plan IR does not fit** (`Refute_Eval.sig` 4–10:
  `Test/Gen/Bind/Split/Guard/Prune`). It encodes *ground generation
  order* plus the smart-quantifier optimizations
  (`compile_plan`, Refute_QC.sml 65–137). Narrowing (i) needs an
  existential quantifier node the IR lacks, (ii) needs the
  quantifier-free body as one symbolic term, and (iii) gets the
  Guard/Bind/Split payoff for free from lazy pruning — Isabelle
  itself bypasses the smart-quantifier compiler entirely for
  narrowing (§4.2). Forcing narrowing through plans would mean
  compiling `Gen*…Test` degenerate plans and ignoring
  Bind/Split/Guard, while still being unable to express `∃`.
  **Conclusion: narrowing needs its own compile-path input.** Two
  shapes (owner decision D2): widen the seam's third argument to a
  problem datatype (`Plans of plan list | Pnf of {prefix : (quant *
  term) list, body : term}`), or keep `plan list` and let the
  `Narrowing` strategy carry the PNF structure inside the strategy
  payload. Either preserves M2-D1's strategy-as-data shape;
  `strategy_run`'s scheduling loop (sizes, chunking,
  `record_candidate`, Refute_QC.sml 334–464) reusable as-is with
  size ↦ depth.

### 5.4 Which substrates can host narrowing (verified)

- **NativeSML: yes — the only full host.** Needs exceptions,
  closures, in-process compilation: all present
  (`Refute_EvalSML.sml`: `PolyML.compiler` install at 245–289,
  existing `exception Stuck`/deadline machinery 4–5, 300–330;
  extraction hook `extract_tests_hook` 326–345 is the seam a lazy
  extraction mode plugs into).
- **Compute: partially — the blanket claim "compute cannot observe
  partial evaluation" is FALSE, but exact lazy demand is not
  observable.** Verified: `EVAL`/`CBV_CONV` reduces *open* terms and
  leaves non-T/F residuals that the substrate already classifies
  (`IsStuck`, Refute_EvalCompute.sml 10–18); the bool compset
  declares `set_skip … boolSyntax.conditional NONE`
  (computeLib.sml 310), so `COND` branches are not forced under a
  stuck guard, and constructor-discrimination rewrites decide
  e.g. `[] = x::l ⇒ F` with free `x,l`. So one *could* run narrowing
  on compute: instantiate holes as fresh free variables, EVAL, and
  on a non-T/F residual pick a hole variable occurring in the
  residual to refine. But CBV still eagerly evaluates non-skipped
  arguments (wasted work lazy evaluation avoids), and "which hole is
  demanded" must be recovered heuristically from the residual — an
  over-approximation of lazy demand: sound and complete (any
  residual variable may be refined) but with weaker pruning.
  Verdict: feasible as a slow, non-parity variant; recommend
  `Inapplicable` in M5 (owner decision D3).
- **Cv: no.** Verified: the cv substrate's single evaluation
  entrypoint is `cv_transLib.cv_eval` on a closed application
  (Refute_EvalCv.sml 1595); cv terms are closed, first-order values
  in the `Num`/`Pair` universe with no exceptions and no free
  variables — there is no way to represent a hole, observe
  stuckness, or recover a demanded position. The only conceivable
  route is a deep-embedded narrowing *interpreter* (reflect the goal
  and evaluate partial terms as object-level data inside one
  translated HOL function) — a verified-evaluator project far
  outside Isabelle parity; not proposed.

### 5.5 Component inventory for a native port

1. `Refute_Narrow` shape/term types: `narrowing_type` (sum-of-
   products to depth d, computed from `Refute_Gen.spec_of`'s
   `GenDatatype` constructor lists — no logical `narrowing`
   instances needed since generation is meta-level; the fundef-cong
   depth plumbing of §1.3 is an Isabelle-only artifact),
   `narrowing_term` with positions, `refine`/`refineList`/`new`
   (Engine 14–23 — direct transliteration, strict-safe).
2. Lazy extraction mode in `Refute_Extract` (§5.1) + `conv`-style
   builders per datatype + `partial_term_of`-style *reconstruction to
   HOL terms* with holes ↦ display wildcard (native substrate already
   has reconstruction tables; extend with a hole case).
3. Plain driver = `ref`/`refute` (Engine 58–63) over the compiled
   test; PNF driver = `Tree`/`find`/`update`/`refine_tree`/`refute`
   (PNF 44–112) + extraction `termlist_of`/`alltermlist_of`/
   `exampleOf` (PNF 211–264) — all strict-safe transliterations;
   only `treeOf`-style spine construction needs the dummy-argument
   restructure (§3.6).
4. PNF normalization of the HOL goal (port of ML 406–422:
   prenexing rewrites, `strip_quantifiers`, `contains_existentials`)
   — HOL4 has the needed rewrites (`FORALL_AND_THM` etc.); the goal
   arrives already universally closed per instance.
5. `ffun`/`cfun` finitization: define the two datatypes once in
   `refuteTheory` (they are ordinary datatypes; `eval_ffun`/
   `eval_cfun` as in thy 185–198), port `finitize_functions`
   (ML 352–388) as a HOL-term pass, and `eval_finite_functions`
   (ML 390–401) mapping results to `combinTheory.UPDATE` chains —
   matching PLAN §3.3's existing `⌜(λx. d) (a =+ b)⌝` display
   convention.
6. Driver integration: depth loop 0..`size` with genuine-only retry
   (ML 271–311 semantics), `record_candidate` reuse, stats.

### 5.6 Certification friction (new relative to Isabelle)

Isabelle reports narrowing counterexamples unchecked; HolRefute's
trust model requires `Refute_Cert.certify` on a ground `env`
(Refute_QC.sml 195–236). Two frictions:

- **Partial counterexamples** (holes = `_`): certification needs
  ground terms. The engine's dead `total` (Engine 27–29) is the
  grounding primitive: instantiate each hole with its minimal
  completion, certify that; if certification fails, fall back to
  reporting `Potential` with the `_`-display. (Isabelle-parity would
  report the partial value as genuine without checking.)
- **Existential (PNF) counterexamples** are not assignments but
  case-trees over existential variables (§4.4); certifying one means
  proving `¬goal-instance`, i.e. a universally quantified fact —
  possible in principle by replaying the finite refinement tree as a
  case-split + EVAL proof (every existential node's branches are all
  false leaves/subtrees), but that is a new proof procedure.
  Isabelle-parity = report genuine unchecked, which violates the
  no-oracle owner invariant. See D6.

---

## 6. Open questions / owner decisions

Isabelle-parity default stated for each; recommendation only where
the parity default conflicts with standing HolRefute invariants.

- **D1 — Strategy seam extension.** Add `Narrowing of {…}` to
  `Refute_Eval.strategy` and a third registered backend, with
  compute/cv answering `Inapplicable` (parity analog: narrowing is a
  separate tester name "narrowing", ML 547). Alternative: fully
  separate backend outside the QC seam. Parity default: same-level
  tester ⇒ strategy variant.
- **D2 — Compile-path input** (§5.3): widen `compile`'s third
  argument to `Plans of plan list | Pnf of {prefix, body}` vs. carry
  the PNF structure in the `Narrowing` payload. No Isabelle analog
  (their seam is per-tester). Recommend the explicit problem
  datatype; smart-quantifier/`optimise_equality` machinery stays off
  for narrowing (parity: verified, §4.2).
- **D3 — Substrate scope.** Native-only in M5; compute-hosted
  residual-inspection narrowing (§5.4) recorded as possible future
  work, cv impossible. Parity: single-backend (GHC) precedent.
- **D4 — One engine or two.** Parity: two engines, plain selected
  when no existentials (§3.5), with `allow_existentials` (default
  true) gating PNF. The PNF engine is strictly more general but
  differs observably (genuine/potential collapse §3.4, depth-bound
  location §1.7, no per-hit retry §4.3). Parity default: port both +
  the `allow_existentials` flag.
- **D5 — Depth semantics.** Parity: outer loop 0..`size` (size
  default 10); plain engine bounded by generator shapes at depth k,
  PNF by `length pos < k` with generator depth fixed at 100 (a
  marked FIXME, thy 155). Decide whether to reproduce the 100
  constant or use the loop depth for shape construction uniformly
  (recommended; the 100 is an admitted wart and invisible when
  `size < 100` except through `exists`/`all` shape size).
- **D6 — Certification of narrowing hits** (§5.6). (a) partial
  values: ground-via-`total` then certify, else `Potential`
  (deviates from parity's unchecked-genuine, upholds the trust
  model — recommended); (b) PNF/existential hits: `Potential`-only
  in M5 vs. case-split replay certification (new machinery). Parity
  default (report genuine unchecked) conflicts with the no-oracle
  invariant — recommend `Potential` until replay certification
  exists.
- **D7 — Function finitization.** Port `ffun`/`cfun` +
  `finite_functions` flag (parity default true), `cfun` (constant
  functions only) for higher-order domains, product recursion,
  results displayed as `UPDATE` chains (parity, ML 352–401). Decide
  the HolRefute flag name and whether `refuteTheory` hosts the two
  datatypes (recommended) vs. per-goal definition (theory-hygiene
  risk).
- **D8 — Genuine/potential mapping.** `handle Match` = catch_match
  analog (parity, §5.2); plain path: potential hit ⇒ report + retry
  next depth genuine-only (parity, ML 300–308); PNF path: parity
  collapses to genuine — decide whether to reproduce or to propagate
  a potential flag through the tree (cheap: carry it in `Truth`'s
  `Eval`). Recommend the improvement; note it changes verdicts vs.
  Isabelle only by *downgrading* claims.
- **D9 — Recursion under function types**: no narrowing generator
  (parity, ML 173–189) ⇒ `Inapplicable` with a clear message listing
  the offending type.
- **D10 — Numeric/base types.** Parity: `int`/`integer` via flat
  `around_zero` per depth (thy 263–301) with index-decoding display.
  Decide the HolRefute set (`num`, `int`, `char`, words via
  `GenNum`/`GenEnum`) and whether flat numeric holes are whole-value
  suspensions (§5.1) — recommended.
- **D11 — Activation default.** Parity: `quickcheck_narrowing_active
  = false` (ML 539) — narrowing opt-in, never in the default
  battery. Decide HolRefute's default (off, or on-with-low-priority
  in `Auto` given there is no GHC-availability excuse). Parity
  default: off.
- **D12 — Hole display.** Parity: `_` wildcard via
  `partial_term_of`'s `Free ''_''` (ML 104–105). In HOL4, an
  underscore-named free variable in the reported binding is the
  direct analog; decide variable-vs-marker-constant representation
  (same question as m3-model.md's marker decision — align with
  whatever MF display chose).
