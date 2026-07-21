# M5 research — Predicate_Compile smart generators and their HOL4 scope

Date: 2026-07-21.

**Method.** Full reads of
`.agent-files/source/predicate_compile_quickcheck.ML` (verified
byte-identical to the Isabelle2025-2 installed copy via `diff`),
`~/.local/opt/Isabelle2025-2/src/HOL/Tools/Predicate_Compile/`
`mode_inference.ML`, `predicate_compile_aux.ML`,
`predicate_compile_compilations.ML`, `predicate_compile.ML`,
`Predicate_Compile.thy`; full read of `predicate_compile_core.ML`
(both halves); targeted reads of `core_data.ML` (signature + data),
`predicate_compile_fun.ML` (header), `Quickcheck_Exhaustive.thy`
(CPS combinators, grep-extracted lines), `src/Tools/quickcheck.ML`
(tester dispatch). Papers: LPAR-18 "Smart testing" read in full;
thesis ch. 4 (§4.2.4–4.2.6, lines 2163–2842) read; CPP 2012 skimmed.
HOL4 side: full reads of `src/HolRefute/Refute_QC.sml`,
`Refute_Gen.sml`, `Refute_Eval.sml` (head), `src/IndDef/IndDefLib.sig`;
targeted `Refute_ModelFinder_HOL.sml` (intro recovery, :1150–1550);
PLAN.md §3.3 and M5 section. Unqualified `PC/` paths below abbreviate
`~/.local/opt/Isabelle2025-2/src/HOL/Tools/Predicate_Compile/`;
unqualified HolRefute files live in `src/HolRefute/`.

---

## Contents

1. [Mode formalism and mode inference](#1-mode-formalism)
2. [Compilations; the CPS positive generator](#2-compilation)
3. [The Quickcheck driver (predicate_compile_quickcheck.ML)](#3-driver)
4. [What HOL4 provides; what the scope excludes](#4-hol4-assets)
5. [Integration into HolRefute's QC architecture](#5-integration)
6. [Open questions / owner decisions](#6-owner-decisions)

---

## 1. Mode formalism

### 1.1 Modes

`datatype mode = Bool | Input | Output | Pair of mode * mode | Fun of
mode * mode` (PC/predicate_compile_aux.ML:184). A predicate of type
`τ1 ⇒ … ⇒ τk ⇒ bool` gets modes of shape `m1 ⇒ … ⇒ mk ⇒ Bool` built
with `Fun`; `Pair` refines tupled arguments; `Fun` as an *argument*
mode is the higher-order case (a predicate parameter, itself moded).
`eq_mode` (aux:186–197) quotients by `Pair(Input,Input) ≡ Input` and
`Pair(Output,Output) ≡ Output`. `all_modes_of_typ` (aux:236–248)
generates the full 2^k candidate set; per-argument candidates are
`[Input, Output]` for first-order arguments and full function-mode
products for predicate-typed arguments (aux:222–234).
`all_smodes_of_typ` (aux:250–261) is the restriction with no
higher-order modes, selected per predicate by the
`no_higher_order_predicate` option (core:1235–1239). Printed syntax:
`i`, `o`, `bool`, `*`, `=>` (aux:405–415); function names embed
`ascii_string_of_mode` (aux:417–433, used at core:1118–1124).

The compiled function type for mode `M` over predicate type `T` is
`funT_of` (aux:706–713): input argument types (with HO arguments
recursively converted) currying into `monadT (tuple-of-output-types)`.

### 1.2 Premise classification

`datatype indprem = Prem of term | Negprem of term | Sidecond of term
| Generator of (string * typ)` (aux:438–439). `dest_prem`
(core:1213–1224) classifies an intro-rule premise: application of a
higher-order *parameter* variable ⇒ `Prem`; `Not $ t` where `t` is a
registered predicate ⇒ `Negprem` (double negation is an error,
:1219–1220); head a `Const` registered in `Core_Data` ⇒ `Prem`;
anything else — in particular any term whose head is an ordinary
function — ⇒ `Sidecond`. Side conditions never get modes: they are
executable boolean tests requiring all their variables known
(mode_inference.ML:361 gives them derivation `Context Bool` with
`missing_vars`). `Generator` premises never come from the user; they
are inserted by the generator-enriched mode analysis (§1.4).

`prepare_intrs` (core:1226–1281) turns the intro theorems of an SCC
into `(preds, all_vs, param_vs, all_modes, clauses)` where each clause
is `(concl-args ts, indprem list)` (add_clause :1267–1277) and
`all_modes` is the full candidate set per predicate (:1240–1245,
subject to `proposed_modes` / `check_matches_type` :201–234).

### 1.3 Mode derivations and consistency

A chosen mode for one premise is a *derivation tree*
`datatype mode_derivation = Mode_App | Context of mode | Mode_Pair |
Term of mode` (mode_inference.ML:60–61): `Context m` labels the
predicate head (or a HO parameter) with mode `m`, `Term Input`/`Term
Output` label argument subterms, `Mode_App`/`Mode_Pair` follow term
structure. `mode_of`/`head_mode_of` (:71–82) recompute the head mode;
`moded_clause = term list * (indprem * mode_derivation) list` (:102).

`derivations_of`/`all_derivations_of` (:242–278) enumerate all
derivations of a premise term against the current mode table `modes`
and known-variable set `vs`, returning `(deriv, missing_vars)` pairs:
- an argument may take `Term Output` only if `is_possible_output`
  (:203–209): all its non-invertible subterms are already fully known
  and of equality type, and every free var of the term is eqT — i.e.
  outputs must be *matchable patterns*;
- an argument taking `Term Input` records `missing_vars vs t` (:253)
  — variables not yet known; a nonempty list means this choice is only
  usable if generators may fill the gap;
- "invertible" = datatype constructor: `is_invertible_function`
  (:170–172) via `lookup_constr` (aux:478–487, Ctr_Sugar). Function
  calls inside would-be patterns are extracted by
  `collect_non_invertible_subterms` (:185–201) into a fresh variable
  plus an equation side condition — this is how function calls in
  input/output positions become residual tests (used at compile time,
  core:713–714, 717–718).

### 1.4 Clause check, premise reordering, generator insertion

`check_mode_clause'` (:373–426) checks one clause against a candidate
`(polarity, mode)`:
- initial known vars = HO params ∪ `vars_of_destructable_term` of the
  input arguments (:387–388) — variables under constructors in input
  patterns count as known;
- loop `check_mode_prems` (:394–408): `select_mode_prem` (:356–371)
  picks, among all *remaining* premises (if `reorder_premises`, else
  only the head premise, :367–370), the premise/derivation minimizing
  `deriv_ord'` (:313–349), a lexicographic order of five criteria
  (:346): fewest missing vars (`mvars_ord`), prefer premises with a
  registered functional/alternative compilation (`fun_ord`, via
  `Core_Data.alternative_compilation_of`), prefer modes that don't
  themselves need random generation (`random_mode_ord`, reading the
  `needs_random` bit), fewest output positions (`output_mode_ord`),
  prefer recursive calls (`recursive_ord`). These are exactly the five
  heuristics of the LPAR-18 paper §5 (paper lines 361–366) — note the
  code puts "functional" 2nd and the paper narrates the same order.
- if the best choice still has `missing_vars` and
  `use_generators ∧ pol`, a `Generator (v, T)` pseudo-premise (with
  derivation `Term Output`) is prepended per missing variable and the
  clause's `rnd` flag is set (:400–405); otherwise the clause fails
  this mode (:406–408);
- negative premises may only use all-input modes of the *opposite*
  polarity's mode table (:362–364, `is_all_input` :141–149); side
  conditions always "succeed" with their missing vars (:361) — i.e.
  missing vars of a side condition also trigger generator insertion;
- after all premises, every clause-head argument (inputs and outputs)
  must be constructible from known vars (:410–413); any remaining
  unconstrained head variables get trailing generators (:416–423).

`check_modes_pred'` (:430–458) keeps a candidate mode iff *every*
clause of the predicate checks; the surviving mode carries
`rnd = ∃ clause needing generators` (:448). `infer_modes` (:491–546)
runs the whole thing as a decreasing fixpoint (`fixp` :470–472, or
`fixp_with_state` collecting per-clause error strings when
`show_invalid_clauses`): start from all candidate modes for every
predicate in the SCC, in both polarities when
`infer_pos_and_neg_modes` (:522–526); each iteration re-checks all
modes against the current table plus `extra_modes` of
already-compiled predicates mentioned in premises (:499–519, looked
up per polarity via `lookup_mode`/`lookup_neg_mode` =
`Core_Data.modes_of compilation` / of the negative compilation,
core:1397–1398). After stabilization, `get_modes_pred'` (:460–468)
re-runs the clause check to materialize the moded clauses, and
`needs_random` per (pred, positive mode) is returned (:541–543) and
stored (core:1403, `Core_Data.set_needs_random`).

The driver `gen_add_equations` (core:1437–1459) processes SCCs of the
intro graph in dependency order and sets
`mode_analysis_options = {use_generators = #use_generators steps,
reorder_premises = not (no_topmost_reordering ∧ this-SCC-is-topmost),
infer_pos_and_neg_modes = #use_generators steps}` (:1450–1453) — so
for generator compilations, positive and negative modes are always
inferred together, and premise reordering is on by default.

Mode-failure reporting: `error_of` "Clauses i… of p violates mode m"
(mode_inference.ML:137–139), surfaced only via
`check_proposed_modes`/`check_expected_modes` (core:159–199) or
tracing; a predicate simply ending up with *no* modes is not itself an
error at inference time — the Quickcheck driver detects it later (§3).

---

## 2. Compilation

### 2.1 The compilation zoo, and which one Quickcheck uses

`datatype compilation = Pred | Depth_Limited | Random |
Depth_Limited_Random | DSeq | Annotated | Pos_Random_DSeq |
Neg_Random_DSeq | New_Pos_Random_DSeq | New_Neg_Random_DSeq |
Pos_Generator_DSeq | Neg_Generator_DSeq | Pos_Generator_CPS |
Neg_Generator_CPS` (aux:618–620), with `negative_compilation_of`
pairing pos/neg (aux:622–630). Each compilation is a `comp_modifiers`
record (core:242–252): target `compfuns` (the monad), function-name
prefix, `mk_random` (what a `Generator` premise compiles to),
`modify_funT`/`additional_arguments`/`wrap_compilation` (extra
depth/seed plumbing for the older non-monadic-depth variants).

**In Isabelle2025-2, Quickcheck's smart testers are exactly:**
`smart_exhaustive` ↦ `Pos_Generator_CPS` and `smart_slow_exhaustive`
↦ `Pos_Generator_DSeq` (predicate_compile_quickcheck.ML:420–426);
`smart_exhaustive` is active by default
(`quickcheck_smart_exhaustive_active`, default `K true`, :415–416),
`smart_slow_exhaustive` default off (:417–418). No random smart
tester is registered (the `Pos_Random_DSeq`/`New_Pos_Random_DSeq`/
`Depth_Limited_Random` branches of `compile_term` :227–239, 283–350
are reachable only via the API, and the `Depth_Limited_Random`
dispatch is commented out :238–239). So "CPS positive-generator
compilation" = the `Pos_Generator_CPS`/`Neg_Generator_CPS` pair; PLAN
M5's "positive only" additionally drops the negative half (see §4.3).

### 2.2 The CPS monads

Types (HOL/Quickcheck_Exhaustive.thy):
- positive: `'a pos_bound_cps =
  ('a ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list)
  option` (thy:674–676; ML mirror `Pos_Bounded_CPS_Comp_Funs.mk_monadT`
  PC/predicate_compile_compilations.ML:123–124, `resultT =
  (bool × term list) option` :123);
- negative: `'a neg_bound_cps =
  ('a unknown ⇒ term list three_valued) ⇒ natural ⇒ term list
  three_valued` with `unknown = Unknown | Known 'a`, `three_valued =
  Unknown_value | Value 'a | No_value` (thy:692–699;
  `Neg_Bounded_CPS_Comp_Funs.mk_monadT` compilations:178–181).

Combinators (thy):
- `pos_bound_cps_empty = λcont i. None` (:677–678); `single v =
  λcont i. cont v` (:680–681);
- `bind m f = λcont i. if i = 0 then None else m (λa. f a cont i)
  (i − 1)` (:683–684) — **the depth limit lives inside bind**; every
  premise chained costs one depth unit, and exhaustion is a sound
  underapproximation (returns None = "no counterexample found");
- `plus a b = λc i. case a c i of None ⇒ b c i | Some x ⇒ Some x`
  (:686–687) — clause union with first-success short-circuit;
- `if b = single () / empty` (:689–690);
- negative bind continues with `Unknown` at depth 0 (:707–711);
  negative plus makes failure absorb unknown (:713–723, Kleene
  three-valued as in thesis:2685–2693);
- the polarity bridges: `neg_bound_cps_not : unit pos_bound_cps ⇒
  unit neg_bound_cps` (:728–730) and `pos_bound_cps_not : unit
  neg_bound_cps ⇒ unit pos_bound_cps = λc i. case n (λu. Value []) i
  of No_value ⇒ c () | Value _ ⇒ None | Unknown_value ⇒ None`
  (:732–734) — a negated premise proved unrefutable within depth
  blocks the positive search (sound: only *certain* failure of `Q`
  lets `¬Q` pass).

The `(bool × term list)` payload is Quickcheck's counterexample
protocol: the continuation eventually supplies `Some (True,
[term_of x1, …])` (quickcheck ML:273–276); the bool is the
genuine/potential flag used by the exhaustive framework.

`comp_modifiers` for the pair: `pos_generator_cps_comp_modifiers`
(core:532–547) — prefix `generator_cps_pos_`, compfuns
`Pos_Bounded_CPS_Comp_Funs`, and crucially `mk_random = λT _. Const
(Quickcheck_Exhaustive.exhaustive, (T ⇒ resultT) ⇒ natural ⇒
resultT)` (:537–541): a `Generator` premise compiles to the type's
*exhaustive type class enumerator*, whose type is literally
`T pos_bound_cps` — the type-based generator is a monad value, no
adapter needed. `neg_generator_cps_comp_modifiers` (:549–560) has
`mk_random = error "No enumerators"` — generators are inserted only
in positive polarity (matching mode_inference.ML:401 `… andalso pol`).

For contrast, `pos_generator_dseq_comp_modifiers` (core:503–517) uses
`Lazy_Sequence.small_lazy` as generator, monad `natural ⇒ 'a
lazy_sequence` with depth-decrementing `pos_decr_bind`
(compilations:329–392); the random smart variants
(`New_Pos_Random_DSeq`, compilations:463–533, core:468–488) thread
`natural ⇒ natural ⇒ seed ⇒ natural ⇒ 'a lazy_sequence` (nrandom,
size, seed, depth) and use the `Quickcheck_Random.random` class op as
generator — i.e. random vs exhaustive smart generation differ *only*
in the monad carrier and the `mk_random` constant; the mode analysis
and clause compilation are shared. Depth-limited vs unlimited compfuns
selection per SCC would use a termination analysis, but
`is_terminating = false (* FIXME *)` (core:961), so depth-limited
compfuns are always chosen for the DSeq family (core:962–972); the
CPS family is depth-limited intrinsically (not listed in
`is_depth_limited_compilation`, aux:636–638 — which also contains a
latent typo, `Pos_Generator_DSeq` twice, `Neg_Generator_DSeq` never).

### 2.3 From moded clauses to code

`compile_pred` (core:959–1021): for predicate `s`, type `T`, one
`(pol, mode)` and its moded clauses, build input-pattern variables
`in_ts` (fresh names threaded over the input types, HO params
positioned, :983–996) and emit
`fun_const in_ts (++ additional args) = compilation` where the
compilation is `foldr1 mk_plus (map compile_clause clauses)` (or
`mk_empty` for no clauses) (:1004–1015). Switch detection
(`mk_switch_tree`/`compile_switch`, :828–954) would factor common
constructor patterns into case trees, but Quickcheck's options set
`detect_switches = false` (quickcheck ML:99) so smart generators use
the plain union.

`compile_clause` (core:707–784) is the heart:
- result = `mk_bind (mk_single inp, compile_prems in_ts' …)` (:781–783)
  where `inp` is the tuple of input patterns;
- `compile_prems` walks premises in the mode-analysis order; at each
  step, `compile_match` (:639–662) builds a `case` over the tuple of
  the *previous* step's output terms with the constructor patterns of
  the moded outputs and a catch-all branch returning `mk_empty` —
  pattern-match failure = clause failure; residual equations from
  non-invertible subterms and duplicate variables (`distinct_v`
  :577–594) become an `If` guard around the success branch (:656–660);
- per premise (:737–776):
  - `Prem t` ⇒ `compile_expr` (:664–705): head constant becomes
    `Const (function_name_of compilation ctxt name mode)` (or a
    registered `alternative_compilation`, :673–678); input arguments
    are applied, outputs elided; HO params are passed through
    (`Free (s, funT)`), other HO argument terms are eta-wrapped as
    `mk_if`-lifted tests (:679–691); the call is then `mk_bind`-chained
    with the rest (:737–748, 778–780);
  - `Negprem t` ⇒ `mk_not compfuns (compile_expr with the negative
    comp_modifiers)` (:749–761) — this is where
    `pos_bound_cps_not`/`neg_bound_cps_not` enter;
  - `Sidecond t` ⇒ `mk_if compfuns t` bound in sequence (:762–769);
  - `Generator (v, T)` ⇒ `Comp_Mod.mk_random T`, binding `v` (:770–776).

So a moded clause becomes exactly the LPAR/thesis scheme (thesis
:2711–2763): a chain `single inp >>= case-match >>= premise₁ >>= … >>=
single (tuple outs)` unioned over clauses; e.g. `distinctᵒ = single []
⊔ (distinctᵒ >>= λxs. exhaustive >>= λx. if x ∉ set xs then single
(x·xs) else empty)` (thesis:2729–2732, paper:493–496).

`define_functions` (core:1164–1180) declares one new constant per
(pred, mode, polarity) with `funT_of`-derived type;
`add_generator_cps_equations` (core:1579–1596) instantiates the
generic `Steps` driver with pos/neg CPS modifiers, `prove =
prove_by_skip` (:1207–1210 — generator equations are **asserted** via
`Skip_Proof.make_thm`, never proved), `use_generators = true`, qname
`generator_cps_equation`; equations are stored and registered as
default code equations (core:1423–1432) so the code generator can
evaluate them.

---

## 3. Driver: predicate_compile_quickcheck.ML

All refs into the snapshot
`.agent-files/source/predicate_compile_quickcheck.ML` (identical to
installed).

**Goal → predicate.** `compile_term` (:217–353):
1. close the goal term over its frees (:219);
2. `define_quickcheck_predicate` (aux:1204–1224): strip the λ-prefix,
   split the HOL implications `strip_horn` (aux:1196–1202), declare a
   fresh constant `quickcheck : τ1 ⇒ … ⇒ τn ⇒ bool` and assert (by
   `Skip_Proof.cheat_tac`, aux:1219–1221) the single intro rule
   `prems ⟹ ¬concl ⟹ quickcheck v1 … vn` (aux:1216–1218) — i.e. the
   *negated* conjecture as a Horn clause whose solutions are
   counterexamples;
3. add it to the `code_pred_def` named theorems (:223–224) and run the
   full preprocessor `Predicate_Compile.preprocess options` on the new
   constant (:225–226). With Quickcheck's options (:83–105:
   `inductify = true, specialise = true, function_flattening = true,
   detect_switches = false, smart_depth_limiting = true,
   compilation = Random` (the field is ignored — dispatch is explicit),
   `skip_proof = false` but irrelevant since the CPS steps use
   `prove_by_skip`), the preprocessor
   (PC/predicate_compile.ML:82–149) walks the specification graph of
   every constant reachable from the goal
   (`Predicate_Compile_Data.obtain_specification_graph`, :136–149),
   per SCC: turns *functions into predicates* (flattening,
   `Predicate_Compile_Fun.define_predicates` :98–105 /
   `rewrite_intro` :55–63, with the fail-safe variant silently
   keeping the original on failure), flattens formulas to Horn clauses
   (`Predicate_Compile_Pred.preprocess` :51–52 — the quantifier
   massaging / NNF / new-predicates-for-subformulas step of paper §4),
   introduces constants for HO abstractions (:69–70), removes
   pointless clauses and inlineable equality premises (:110–113),
   expands tuples, specialises patterns
   (`Predicate_Compile_Specialisation.find_specialisations`
   :123–126; thesis:2780–2813 explains why), peephole-optimises, then
   `Core_Data.register_intros` (:128–131). `function_flattening` is
   dynamically overridden by the Quickcheck config
   `allow_function_inversion` at :406 (its fail-safe flag is the
   tester tuple's second component, false for both smart testers,
   :424–426). Note `smart_depth_limiting` is set (:103) but consumed
   nowhere in 2025-2 (grep over Tools: only option plumbing) —
   vestigial.
4. compile: dispatch to `add_generator_cps_equations` for
   `Pos_Generator_CPS` (:236–237);
5. look up the inferred modes of `quickcheck` for the target
   compilation and require the all-`Output` mode (:242–245); if
   absent: `error ("Predicate Compile Quickcheck failed: " ^ commas
   (map string_of_mode modes))` (:260) — this is the user-visible
   failure when generator-mode analysis cannot cover some clause
   (rare, since generators can always fill gaps *unless* a premise is
   an unexecutable side condition or a negated premise with no
   all-input negative mode);
6. build the query term: for CPS, `prog $ (λ(v1,…,vn). Some (True,
   [term_of v1, …]))` of type `natural ⇒ (bool × term list) option`
   (:273–276, mk_cpsT :208–209);
7. evaluate via `Code_Runtime.dynamic_value_strict` against the
   ML-level `Proof_Data` slot `put_cps_result` (:328–338) — the
   compiled program is generated ML, executed natively; result
   `fn _ ⇒ fn _ ⇒ Option.map snd o compiled_term` ignores Quickcheck's
   size and nrandom entirely (:337) — **for CPS the only dial is
   depth**.

**Test loop.** `try_upto_depth` (:355–375) iterates depth `0 …
Config.get ctxt Quickcheck.depth`, timing each level and converting a
raised `Match` into "no counterexample at this depth" with a warning
(:365–366). `compile_term'` (:380–391) packages a hit as
`Quickcheck.Result {counterexample = SOME (true, free_names ~~ terms),
…}` — counterexamples flow back purely as reconstructed `term`s from
the `term_of` calls baked into the continuation. `test_goals`
(:403–413) instantiates type variables via
`Quickcheck_Common.instantiate_goals` and folds
`Quickcheck_Common.collect_results` over the instantiations. Tester
registration (:420–426) also installs
`Exhaustive_Generators.setup_exhaustive_datatype_interpretation`
(:422) so every new datatype gets the `exhaustive` instance the
generator compilation relies on. Errors raised inside a tester (e.g.
the mode-failure `error` above, or preprocessor failures) propagate
out of `test_goals` into `Quickcheck.test_terms`
(src/Tools/quickcheck.ML:295–307), which runs all active testers
under a timeout via `Par_List.get_some`; with several active testers
an exception in one cancels that branch (OPEN: exact surfacing —
error message vs silent — when another tester succeeds first was not
traced further).

Knobs: `nrandom` ref (=3, :77, unused by CPS), `debug` ref switching
to `debug_options` (:107–129, adds tracing + `no_topmost_reordering =
true`), `no_higher_order_predicate` ref (:81, 164–183).

---

## 4. HOL4 assets and the scoped-down feature set

### 4.1 What Hol_reln/IndDefLib provides

`IndDefLib.Hol_reln : term quotation -> thm * thm * thm`
(src/IndDef/IndDefLib.sig:11) returns (rules, induction, cases). The
registries IndDefLib persists are the monoset (`the_monoset`,
`add_mono_thm`, `export_mono`, sig:19–22) and the rule-induction map
(sig:36–42) — there is **no** structured "intro rules of constant c"
theory data. The recoverable artifacts are the stored theorems
`<stem>_rules` / `<stem>_cases` / `<stem>_ind`, and HolRefute already
exploits exactly that: `Refute_ModelFinder_HOL.fixpoint_group_of_const`
(Refute_ModelFinder_HOL.sml:1160–1224) locates the cases theorem for a
constant, `DB.fetch (#Thy key) (stem ^ "_rules")` (:1181–1182), splits
both into `quantified_conjuncts`, validates that every rule head is a
member of the cases group (:1189–1197), and populates `intro_table` /
`case_table` keyed by head constant (:1207–1216); consumers read via
`intro_props_for_const` (:1311–1313). `intro_triple_for` (:1402–1421)
then parses one rule into `{variables, side, main, conclusion}` by
`strip_forall`/`strip_imp`/`strip_conj` (:1404–1406), partitioning
premises into `main` (mentioning the defined constant(s), all required
to be *directly headed* by it) and `side` (everything else) — with the
mutual-group variant `joint_intro_triple_for` (:1501–1519). This is
precisely the Horn-clause front end the mode analysis needs; the
`main`/`side` split is `dest_prem`'s Prem/Sidecond distinction
restricted to the SCC being compiled (premises headed by *other*
already-registered inductive relations would additionally need to be
`Prem`s — an extension of the triple, cf. mode inference's
`extra_modes`, mode_inference.ML:499–519). Negated premises currently
land in `side`; positive-only scope keeps them there (§4.3).

### 4.2 Existing genspec/plan machinery

`Refute_Gen.genspec` (Refute_Gen.sml:16–25): GenDatatype / GenEnum /
GenNum / GenFun / GenCustom, with `NoGenerator` (:27),
`abstract_generator` + `predicate_of` (:330–396, :66). The plan IR is
`Refute_Eval.plan = Test | Gen of var × plan | Bind of var × term ×
plan option × plan | Split of term × (constr × vars × plan) list |
Guard of term × plan | Prune` (Refute_Eval.sml:4–10). `Refute_QC.
compile_plan` (Refute_QC.sml:65–137) is the smart-quantifier
transformation (port of Isabelle's `mk_smart_test_term'`, comment
:44–64): it walks premises **in goal order** (no reordering), turning
equations into `Bind` (variable = computable term, with a
generate-and-guard `fallback`, :83–98) or constructor `Split`
(:100–117), and everything else into `gen_all vars ∘ Guard` (:80–81);
`guarded_gen` (:18–23) inserts an abstract-type characterizing
predicate as a Guard after each Gen. Substrates compile
`strategy → plan list → compile_result` (Refute_Eval.sml:42–46);
exhaustive/random backends in Refute_QC.sml:466–488.

**Observation:** the plan IR is already the target shape of Isabelle's
clause compilation — `Gen` ≙ `Generator` premise, `Bind` ≙ a
functional-mode premise with exactly one solution, `Guard` ≙ all-input
premise / side condition, `Split` ≙ `compile_match`'s constructor
case. What is missing is (a) a node meaning "enumerate the (possibly
many) solutions of relation premise `R t̄` in mode M, binding the
output subterms", and (b) recursion — a *named*, self-referential
enumerator for `R` itself, which cannot be expressed by finite plan
unfolding.

### 4.3 What "CPS positive-generator compilation only" excludes

Relative to the full Isabelle pipeline:
- **Negative generator compilation** (`Neg_Generator_CPS`, the
  three-valued `unknown`/`three_valued` monad, `neg_bound_cps_*`,
  thy:692–734; neg comp_modifiers core:549–560; the pos/neg dual mode
  tables of infer_modes). Consequence: a negated premise `¬R x̄` can
  never *generate* and can never be evaluated with unknowns — it must
  be a Guard with all variables already bound (which HolRefute's
  substrates evaluate exactly, so no three-valued logic is needed;
  the soundness subtlety of depth-limited negation disappears because
  the guard is decided by full evaluation, not by a depth-bounded
  search).
- **Random smart generation** (`Pos_Random_DSeq`,
  `New_Pos_Random_DSeq`, `Depth_Limited_Random` compilations and their
  seed/size threading) — matching 2025-2, where no random smart tester
  is registered anyway (§2.1).
- **DSeq / lazy-sequence variants** (`Pos_Generator_DSeq` =
  `smart_slow_exhaustive`, default-off in Isabelle, :417–418).
- **Function flattening** (PC/predicate_compile_fun.ML — functions to
  (n+1)-ary predicates enabling inversion, paper:290–314) and the
  whole **inductify preprocessing** (predicate_compile_data.ML /
  predicate_compile_pred.ML: formula→Horn conversion, quantifier
  elimination, HO-abstraction lifting) and **specialisation**
  (predicate_compile_specialisation.ML, thesis:2780–2813).
- **Switch detection** (off for Quickcheck anyway), **proof
  generation** (predicate_compile_proof.ML — even Isabelle skips it
  for generators), **alternative/functional compilations**,
  **`values` command**, **arithmetic inversion** (thesis:2766–2779).

### 4.4 Minimal useful feature set (LPAR-18 evaluation as guide)

The paper's wins (paper:514–637): D1–D3 (`distinct`), S1–S3
(`sorted`) — up to 10⁵× fewer tests (Table 1 :514–518), size 15→20+
reach (Table 2 :558–580); data-structure invariants (2-3/AVL/RB
trees) — 12/20 vs 7/20 faults found (:596–623); the hotel key card
protocol trace (:624–637). What each needed: generator-enriched mode
analysis + recursion + side-condition checks (all of D/S and trees);
the `lengthP`/`zipP` example and the hotel system additionally needed
function flattening and quantifier preprocessing (paper:500–512,
:629–631); RB trees show graceful degradation when no ground dataflow
exists (:620–623). **Critical scoping fact:** in Isabelle every
headline precondition (`distinct`, `sorted`, `balanced`, `is-rbt`) is
a recursive *function* reached only via flattening/inductify; the
direct analog of "Hol_reln intro rules only" is the hotel-key class —
operational semantics, typing judgments, trace/reachability
predicates — which in HOL4 practice *are* `Hol_reln` relations. So
the scoped feature set that preserves the paper's value on HOL4-shaped
goals is: (1) Horn clauses from `<stem>_rules` (incl. mutual groups),
(2) positive mode inference with generator insertion and the
five-criterion premise reordering, (3) CPS-positive compilation with
depth-in-bind, type-based generators from existing genspecs at
`Generator` premises, side conditions as guards, (4) the all-output
mode driving the top-level plan. Everything in §4.3 stays out.

---

## 5. Integration into HolRefute's QC architecture

**Where it sits.** Not a new backend/strategy and not a genspec form:
- A genspec is type-indexed; a smart generator is *relation*-indexed
  (and mode-indexed) — `GenCustom` cannot host it without abusing the
  type key (the tuple type of `R`'s arguments is not unique to `R`).
- A new strategy (4th backend) would duplicate the whole
  schedule/certify loop for what is really a different *plan* for the
  same exhaustive strategy.
- It is best understood as (i) an extension of `compile_plan` — the
  same pass that already does smart-quantifier premise handling — plus
  (ii) one new plan construct and (iii) a per-(relation, mode)
  compiled-enumerator table that substrates consult.

**Trigger.** Inside `compile_plan`'s assumption loop
(Refute_QC.sml:74–131): a premise whose head constant `c` satisfies
`fixpoint_group_of_const … c = SOME group` (i.e. Hol_reln-recovered
intro rules exist, Refute_ModelFinder_HOL.sml:1160–1224) and whose
argument positions split, under an inferred mode, into
already-bound inputs and free-variable/constructor-pattern outputs.
Today such a premise falls to `default ()` = `gen_all vars (Guard …)`
(:80–81) — generate-then-test, exactly what the smart generator
replaces with enumerate-only-solutions. Premises over non-registered
predicates keep the current path unchanged, giving the same graceful
degradation as Isabelle (`Sidecond`). The relation-membership test
with *all* arguments bound also stays a plain `Guard` (mode all-input
≙ `mk_if`).

**Mechanism sketch** (for the M5 plan, not decided here — see §6):
mode inference ports as a small self-contained pass over
`intro_triple`s of the SCC (fixpoint over the group, mode_inference.ML
:470–546 shape, first-order modes only); compilation emits, per
needed (relation, mode), a depth-fueled enumerator. The natural
HolRefute realization of the CPS monad is per-substrate, honoring the
three-substrate lockstep-determinism law (src/HolRefute/CLAUDE.md
"Determinism"): the enumerator's *solution order* is fixed by the
clause order and premise order chosen at plan time, so all substrates
can agree; the depth budget maps onto the existing `size` schedule or
a new knob (§6). The plan IR grows one node, e.g.
`Enum of {rel : term, args : term list, mode : …, outs : term list,
plan}`, mirroring how `Split` already carries structured info; the
three substrate compilers (`Refute_EvalSML`, `Refute_EvalCompute`,
`Refute_EvalCv`) each learn to compile it — NativeSML by emitting the
recursive CPS function directly (the paper's target language *is*
SML), Compute/Cv by a HOL-level fueled function defined at compile
time (fuel ⇒ trivial termination; Cv's snapshot/revert bracket already
covers per-call definitions — "No spurious definitions" rule applies).
Substrates that cannot compile the node report `Inapplicable`, which
`Auto` already handles (Refute_QC.sml:277–294).

**Interaction with the existing smart-quantifier transformation.**
`optimise_equality`'s `Bind` (Refute_QC.sml:83–98) is the degenerate
functional-mode case of premise compilation; `Split` (:100–117) is
`compile_match`. The smart-generator pass generalizes both and adds
what they lack: premise *reordering* (Isabelle reorders during mode
selection, mode_inference.ML:367–369; compile_plan is order-preserving
today) and multi-solution premises. A clean layering: keep
`smart_quantifier`/`optimise_equality` semantics as-is when no
registered relation premise occurs; when one does, run the ported mode
analysis over the whole premise list of the goal (the goal is exactly
Isabelle's synthetic `quickcheck` clause, aux:1216–1218 — HolRefute
never needs to *define* the predicate since compile_plan already works
on the raw implication) and let it subsume the equality optimization
for the affected prefix. `guarded_gen`'s abstract-type predicate
insertion (:18–23) is orthogonal and stays.

**Counterexample flow** is unchanged: plans produce candidate `env`s;
`record_candidate` → `Refute_Cert.certify` (Refute_QC.sml:195–236)
remains the oracle, so a buggy enumerator costs completeness, not
soundness — strictly better than Isabelle, whose generator equations
are cheat-asserted (core:1207–1210) and whose results are only
re-checked by the `genuine` re-test.

---

## 6. Open questions / owner decisions

Each with alternatives; recommendation marked ▸. Parity notes cite
Isabelle behavior.

**D-M5-SG1 — Representation: plan-IR node + relation-enumerator table
vs plan-only unfolding vs new backend.** Unfolding intro rules into
the existing IR cannot express recursion (unbounded depth); a fourth
backend duplicates orchestration. ▸ New plan node (`Enum`) plus a
compile-time table of per-(relation, mode) enumerator programs the
substrate compilers consume. Parity: Isabelle likewise defines named
per-mode functions (core:1164–1180) and unions clauses.

**D-M5-SG2 — Substrate coverage.** (a) all three substrates in
lockstep (determinism law satisfied globally); (b) implement in
NativeSML + Compute first, Cv `Inapplicable` on plans containing
`Enum`; (c) NativeSML only. The determinism selftest compares
substrates *when they run*; `Inapplicable` fall-through is an existing
sanctioned path. ▸ (b): native emission is the Isabelle-parity core;
a HOL fueled-function gives Compute nearly free; Cv needs
`cv_auto_trans` of the fueled function inside the existing bracket —
promote to (a) once the fueled definition exists, since Cv reuses it.

**D-M5-SG3 — Depth semantics.** Isabelle: CPS depth is a dedicated
`Quickcheck.depth` iterated 0..max (quickcheck ML:355–375), size and
nrandom ignored (:337); one depth unit per monadic bind (thy:683–684).
HolRefute schedules `(card, size)` entries (Refute_QC.sml:174–189).
Options: (a) reuse `size` as the depth budget for `Enum` nodes;
(b) new qc-config `depth` with its own outer loop. ▸ (a) — one dial,
schedule and `complete`-tracking unchanged; note the deviation (an
Isabelle `size=7, depth=12` run has no direct analog).

**D-M5-SG4 — Mode-inference scope.** Full port (HO modes, pos/neg
polarity tables, `needs_random` bit) vs first-order positive-only
(all_smodes analog; negated premises always Sidecond; no polarity
split — `infer_pos_and_neg_modes` exists only to serve negative
compilation, core:1450–1453). ▸ First-order positive-only, but keep
the five-criterion reordering (mode_inference.ML:313–349) and
generator insertion (:400–423) intact — they are the substance.
Parity loss: HO-parameter relations (`EVERY P`-style Hol_reln with
predicate parameters) won't get smart modes; they degrade to Guard.

**D-M5-SG5 — Premise reordering vs goal order.** compile_plan is
currently order-preserving; Isabelle reorders except optionally at the
topmost predicate (`no_topmost_reordering`, quickcheck options :104
false / debug :128 true). ▸ Reorder inside the mode analysis
(including the goal-level clause), since the ranking is exactly what
makes generators "smart"; keep a config escape hatch mirroring
`no_topmost_reordering`.

**D-M5-SG6 — Boolean recursive functions as clause sources.** In
Isabelle every flagship example (`distinct`, `sorted`, tree
invariants) reaches the compiler only via function flattening —
excluded from M5 scope. HOL4 analogs (`ALL_DISTINCT`, `SORTED`) are
functions, so a Hol_reln-only trigger misses them. Options: (a)
Hol_reln only (strict scope); (b) additionally accept
predicate-valued *function* definitions whose equations are already
Horn-shaped (each equation `p (C x̄) = conj of atoms` rewrites to intro
rules — a micro-slice of predicate_compile_pred, no new constants);
(c) full flattening (out of scope by PLAN). ▸ Ask owner; recommend
(a) for the M5 milestone with (b) recorded as the follow-up that
unlocks the LPAR benchmark class — the difference decides whether the
paper's D/S/tree evaluation is reproducible on HOL4 at all.

**D-M5-SG7 — Recursion across relations / mutual groups.** The
mutual case needs the SCC fixpoint and joint triples
(`joint_intro_triple_for`, Refute_ModelFinder_HOL.sml:1501–1519
already parses them). ▸ Support the group (the recovery code exists);
cross-group references use previously compiled modes (extra_modes
analog) or degrade to Guard.

**D-M5-SG8 — Config surface and failure reporting.** Isabelle:
separate always-on tester; mode failure = hard `error` "Predicate
Compile Quickcheck failed: …" (:260). HolRefute convention: degrade
with reasons, never error (Unknown/Inapplicable; "no spurious
definitions" memory). ▸ New qc flag `smart_generators : bool`
(default on, like `quickcheck_smart_exhaustive_active` :415–416);
when mode analysis fails for a triggering premise, fall back silently
to the current Gen+Guard plan and record the reason at verbosity ≥ 2 —
strictly more graceful than Isabelle's error, with no completeness
loss relative to today.

**D-M5-SG9 — Enumerator solution payloads.** Isabelle threads
`(bool × term list)` with baked-in `term_of` reconstruction
(:273–276). HolRefute substrates already reconstruct HOL terms from
their own value representations (env-based candidates). ▸ Drop the
bool and term-list protocol entirely; `Enum` outputs bind plan
variables like `Gen`/`Bind` do.

**OPEN.** (1) Exact user-facing surfacing of a tester `error` under
`Par_List.get_some` with multiple active testers (src/Tools/
quickcheck.ML:295–307) — not traced to the message layer. (2)
`smart_depth_limiting` appears to be dead in 2025-2 (set at
quickcheck ML:103/127, option plumbing only elsewhere) — treat as
vestigial, nothing to port. (3) Whether any stock HOL4 corpus goal
actually carries a Hol_reln premise reachable by REFUTE_TAC today
(determines D-M5-SG6 urgency) — needs a corpus grep during M5
planning, not done here.
