# Refute — counterexample generation for HOL4

Implementation plan. Researched against the Isabelle2025-2 distribution at
`~/.local/opt/Isabelle2025-2` (all `src/HOL/Tools/Nitpick/*.ML` and
`src/HOL/Tools/Quickcheck/*.ML` sources read directly), the primary
literature, and the HOL4 tree in this repository. Nothing below is
guessed; file references name the artifacts that were inspected.

## 0. Goal

A HOL4 library **Refute** exposing a unified interface over two backends:

- **QC backend** (Quickcheck-parity): executable property tester —
  random, exhaustive, native narrowing, and smart generators.
- **MF backend** (Nitpick-parity): bounded model finder translating HOL
  to Kodkod's first-order relational logic (FORL), solved via SAT.

Target: feature parity with Isabelle's Quickcheck and Nitpick, with two
deliberate improvements: (1) counterexamples are **EVAL-certified into
theorems** whenever executable, and (2) a single front-end, result type,
and option set covers both backends.

### 0.1 Hard invariant: theory hygiene (owner directive, 2026-07-16)

> "Keeping around extra definitions created by REFUTE_TAC just to
> generate counterexamples is ABSOLUTELY NOT ALLOWED. No spurious
> definitions may ever enter a theory."

This is absolute and unconditional — it binds every milestone, every
substrate, and every failure path. Any Refute component that creates
theory content at runtime (definitions, constants, theorem bindings —
e.g. the cv substrate's translations and datatype encoders) must fully
revert everything it created before returning, on success and on every
exception/interrupt path alike. Performance is never a justification
for leaking; if a revert path cannot be made safe, the component must
refuse the goal (report it inapplicable) rather than leave residue.
Enforced by `theory_tests` export-cleanliness regressions.

## 1. Owner decisions (settled 2026-07-14)

| # | Decision | Choice |
|---|----------|--------|
| D1 | Naming / location | `src/HolRefute/` (amended by M1-D1, see below; originally `src/Refute/`), public structure `Refute`; Harrison's `src/refute`/`refuteLib` untouched |
| D2 | Platform | Poly/ML-only (build-gated); uses `PolyML.compiler`, threads, `Timeout` |
| D3 | QC evaluation substrate | Pluggable evaluator interface with **three** instances: computeLib/EVAL, cv_compute/`cv_eval`, native SML via new extraction + `PolyML.compiler` |
| D4 | QC strategies | Random + exhaustive (with smart-quantifier premise pruning) first; narrowing later as a **native SML** lazy engine (no GHC); predicate-mode "smart" generators last; strategy registry from day one |
| D5 | Kodkod link | External **Kodkodi** process, HolSmt-style: port Isabelle's `kodkod.ML` (FORL AST, `.kki` serializer, output parser), locate via environment variable, report "not configured" when absent |
| D6 | Trust model | EVAL-certified when executable (theorem `⊢ ¬instance`), structured diagnostic otherwise; **no oracle theorems** |
| D7 | Interface | Unified parallel front-end: backend registry, typed config record, `Refute.refute`/`Refute.refute_goal`/`REFUTE_TAC`, backends race under one deadline, first hit wins |
| D8 | Phasing | Tester first (M1–M2), then Kodkod core (M3), Nitpick depth (M4), narrowing + smart + polish (M5) |

### 1.1 M1 owner decisions (settled 2026-07-15; details in `PLAN_M1.md`)

| # | Decision | Choice |
|---|----------|--------|
| M1-D1 | Directory (amends D1) | `src/HolRefute/` — `src/Refute` differs from Harrison's `src/refute` only by case, which breaks checkouts on case-insensitive filesystems (macOS/Windows). Structure `Refute` and theory `refute` unchanged |
| M1-D2 | QC execution architecture | **Test-plan IR**: smart-quantifier transformation compiles goals to an ML plan datatype (`Gen`/`Bind`/`Split`/`Guard`/`Test`) carrying HOL terms; compute substrate interprets it with per-candidate EVAL; the plan is the substrate interface for M2 (native: plan→SML, cv: plan→HOL loop). Rejected: HOL-level test programs (runtime `tDefine` pollution, all-or-nothing stuck evaluation), naive whole-goal instantiation (no premise pruning) |
| M1-D3 | Embedded quantifiers | Preprocessing expands ∀/∃ over finitely enumerable types (bool, enums, `rf1..rf6`, small words, finite compounds) into finite conjunctions/disjunctions; quantifiers over non-enumerable types ⇒ `Unknown` with reason (Isabelle parity). Bounded-num patterns deferred to M5 |
| M1-D4 | Racing primitive | New `ParList` structure (Isabelle `Par_List.get_some` semantics) in `src/portableML/poly/concurrent/`, built on `Standard_Thread` + interrupt; not `Future` (honors `Multithreading.max_threads`, which is 1 interactively ⇒ silent serialization); sequential fallback included |

### 1.2 M2 owner decisions (settled 2026-07-16; details in `PLAN_M2.md`)

| # | Decision | Choice |
|---|----------|--------|
| M2-D1 | Substrate seam | Strategy-as-data: one substrate record, `compile : config -> strategy -> plan list -> compile_result` with `strategy = Exhaustive \| Random of {seed}`; both backends dispatch through the seam (fixes M1's random-bypasses-substrate defect); real priority-ordered registry consulted by `Auto` |
| M2-D2 | cv architecture | Hybrid whole-loop: plan IR compiles to a fuel-bounded HOL loop with native generation (premise pruning preserved); LCG + generators for fixed common monomorphic types pre-translated at build time in a new `refute_cv` theory; per goal only goal-specific generators + loop + property are defined and translated. Rejected: batched candidates (loses generation-space premise pruning) |
| M2-D3 | cv theory hygiene | Full revert per call: snapshot/delete_const/delete_binding/scrub (the kernel `try_theory_extension` pattern), including demand-derived from/to encoders; zero export footprint enforced by a `theory_tests` regression. Rejected: keeping encoders (silent export of testing artifacts), no cleanup. Amended 2026-07-16 after verification: requires a small `cv_memLib` fix — lookup-time `uptodate` filtering of the live ThmSetData lists (shipped with the M2 PR; verified end-to-end, diff in `research/m2-claim-verification.md` §D; the bare `uptodate_delta` one-liner is verified insufficient — it gates only the persistent delta store, not AncestryData's `global_value_ref`) — without it, deleted-encoder theorems go stale and re-translation fails. Owner constraint (absolute): no Refute-originated definition may ever remain in a user's theory; encoder-keeping is not a fallback — unsafe paths become cv-`Inapplicable` |
| M2-D4 | PRNG | Unified spec: one LCG + normative consumption discipline defined in `refuteTheory`, implemented identically in the compute interpreter, native codegen, and cv translation — same seed ⇒ identical candidate streams on all substrates; conformance suite becomes strong differential testing. M1 random rewritten over it; portableML `Random` leaves the seam |
| M2-D5 | Executability gate | Single EVAL gate kept: preprocess executability remains a precondition for all QC substrates (testable ⊆ certifiable); substrates change speed only, never result semantics. Testable/certifiable split and certification-via-cv recorded as compatible future refinements |

### 1.3 M3 owner decisions (settled 2026-07-16; details in `PLAN_M3.md`)

| # | Decision | Choice |
|---|----------|--------|
| M3-D1 | Orchestration seam | Per-backend gate: `Refute_Core.preprocess` keeps only backend-agnostic work (assumptions, monomorphization); QC normalization/executability verdict become per-instance data; backends declare `requires : ExecutableGoal \| AnyGoal`; `NotExecutable` excludes only QC backends from the race (MF consumes the pre-normalization `original`). Rejected: QC-owned preprocess, MF-only `run_raw` bypass |
| M3-D2 | Race verdicts | Genuine-decisive: only a `Genuine`/`QuasiGenuine` counterexample (or any, under `abort_potential`) wins the race; Potential-only results are recorded and the race continues, best-by-certainty-then-weight reported at the end. Matches Nitpick/Quickcheck keep-searching semantics |
| M3-D3 | Preproc scope | Specialization and boxing/uncurrying deferred to M4 (binarize already M4); verified as a supported Isabelle configuration (`specialize=false`, `box=false` — zero FunBox/PairBox/special_prefix dependence in nut/rep/kodkod). M3 pipeline: unfold → close → skolemize(3) → axioms → destroy chain → quantifier passes. Config fields exist; unimplemented values raise |
| M3-D4 | Scope strategy without mono | Fundamental-mono shortcut: user `mono` override ∨ `is_type_fundamentally_monotonic` (datatypes/records/numbers — TypeBase recognizers, no calculus) ∨ calculus stubbed `false` (Isabelle's own timeout path). Sound; only tyvars add scope factors; M4 drops the calculus into the prepared slot, purely additive. Card default stays 1-10 |
| M3-D5 | Non-theory term elements | Reserved free variables for fabricated pipeline constants (sel/discr `refute$sel<n>$C`, skolems, internal numerals) and display markers (`?`, `…`, `_`, fake atoms), owned by one naming module porting Nitpick's prefix/name_sep discipline 1:1, with variant renaming of colliding goal vars. Zero theory footprint; markers block EVAL ⇒ Potential falls out of certification for free. Rejected: static constant families, wrapper IR |
| M3-D6 | `expect` granularity | Core `expectation` refined: `ExpectCex` plus `ExpectGenuine \| ExpectQuasiGenuine \| ExpectPotential`, checked against the best counterexample's certainty — one mechanism for all backends; QC's ad-hoc genuine-certified assertion becomes declarative |
| M3-D7 | Kodkodi invocation | Own launcher: `HOL4_KODKODI` = component directory; `Refute_Forl` builds the JVM argv itself (classpath of the four 1.5.7 jars, `-Djava.library.path=$HOL4_KODKODI/jni/<platform>`, main class `isabelle.kodkodi.Kodkodi`); java from `HOL4_JAVA_EXECUTABLE`/`$JAVA_HOME`/PATH; `HOL4_KODKODI_EXEC` overrides verbatim. Unix-only (`Unix.execute` for exit codes + child kill); `is_configured` lazy/memoized, never execs at build time. Rationale: the component's `bin/kodkodi` requires `$ISABELLE_TOOL` and fails outside Isabelle |

### 1.4 M4 owner decisions (settled 2026-07-19; details in `PLAN_M4.md`)

| # | Decision | Choice |
|---|----------|--------|
| M4-D1 | MF type variables | Native tyvars: MF consumes the pre-monomorphization goal (backends declare `MonoInstances \| PolyOriginal`); tyvars get card rows and mono-fused scope blocks; fake-atom display; certification preserved by cert-side rf-instantiation of fake atoms (sound for pure tyvars by cardinality transfer). Restores the mono calculus's scope-fusion payoff, vacuous under rf-instantiation. `merge_type_vars` a recorded follow-on |
| M4-D2 | Mono SAT solver | Port Isabelle's Prop_Logic subset + cdclite (~350 lines, in-process) as `Refute_PropSat` — the effective upstream default (dptsat is gone); JVM-free unit-testable. Rejected: HolSat external minisat, naive DPLL |
| M4-D3 | Finitization trust | Fix the `do_notin_mtype_fv` A-atom concreteness bug (contradicts JAR 2011 Def 6.3 and the file's own V-case; fix is conservative) with citation + regression; keep Isabelle-parity verdicts — calculus-driven smart finitization yields Genuine (`sound_finitizes` counts user-forced entries only) |
| M4-D4 | Retyped constants (binarize/box) | Reserved-variable replacement extending M3-D5: kernel-illegal retyped constant occurrences become reserved free variables carrying the original name; legal instances retype normally. Rejected: nut-layer retyping, real theory constant families |
| M4-D5 | Binarize trigger | Ship Suc-free restatements of common list/arith equations in `refuteTheory` (Isabelle's own Nitpick.thy device) so `binary_ints = smart` fires despite HOL4's pervasive SUC-pattern definitions |
| M4-D6 | Mutual (co)inductive groups | Joint unrolling now (owner override of refuse-first): shared group iterator, lockstep equations substituting every member, per-member ubfp/lbfp bounds, joint wf over a sum-typed relation; star trick restricted to singleton groups. Designed new code — Isabelle never faces mutual groups (sum-typed package reduction) |
| M4-D7 | Coinductive recognition | Patch CoIndDefLib with a coinduction ThmSetData registry mirroring `IndDefLib.export_rule_induction` (~20 lines at the prepared hook site); whole-tree rebuild gives complete coverage. Rejected: name-convention harvest |
| M4-D8 | Codata registrations | Lazy load-time table in `Refute_ModelFinder_HOL` keyed `{Thy,Tyop}` + session-level `register_codatatype` API; built-ins `llist`, `ltree`, `itree`, `itreeTau`. `stream` dropped (type abbreviation `:num -> 'a`, unregistrable — §3.5 amended). Rejected: theory-data registry (would force coalgebras ancestry and persist Refute data into user theories) |
| M4-D9 | Typedefs | `register_typedef {ty, abs, rep, absrep_thm}` + detection guard degrading goals over unregistered typedefs' Rep/Abs to Unknown (closes a spurious-Genuine hole); DB harvest deferred to M5 |
| M4-D10 | Multi-model semantics | Global budgets threaded through the instance fold (`max_genuine = N` means N total); any Genuine — including certification-promoted unsound models — zeroes the potential budget and drops unsound problems (upstream's rule extended to the certification path) |
| M4-D11 | Acceptance corpus | Hotel_Nits ported (pinned cards); re-baseline policy for Isabelle's flagged "unfortunate" potential verdicts (loosened expectation only there; semantic potentials stay pinned); full ~320-invocation subset at 30 s/case, HOLSELFTESTLEVEL=2, re-tiering only if wall time exceeds ~10 min |

### 1.5 M5 owner decisions (settled 2026-07-21; details in `PLAN_M5.md`)

| # | Decision | Choice |
|---|----------|--------|
| M5-D1 | Narrowing seam | Substrate compile input widens to `qc_problem = Plans of plan list \| Pnf of {prefix, body}`; `Narrowing` strategy variant + registered backend; native-SML-only host (compute residual-inspection = future work, cv impossible). Rejected: generalized single IR, PNF-in-strategy-payload, standalone backend |
| M5-D2 | Narrowing engines | Both plain + PNF ported; Isabelle selection rule (PNF iff existentials ∧ `allow_existentials`, default true) |
| M5-D3 | Narrowing certification | Replay certification in M5: partial hits grounded (minimal completion) + EVAL-certified; existential hits certified by case-split replay of the refinement tree; `Potential` only as failure fallback. Parity's unchecked-genuine rejected (D6) |
| M5-D4 | Certification opt-out | qc-wide `certify : bool` (default true); `false` skips Refute_Cert for all QC strategies; hits labeled `Genuine` with `cert = NONE` (MF convention — theorem absence surfaced by the empty `cert` field and an "uncertified" report marker, not the certainty label; amended 2026-07-21 from QuasiGenuine on the fundamentals-symmetry argument). "QC Genuine ⇒ cert attached" becomes conditional on `certify = true`, pinned as such |
| M5-D5 | Narrowing default | Active by default, weight 40 — documented deviation from Isabelle's off-default (their GHC-availability hedge does not apply to a native engine) |
| M5-D6 | Smart-gen representation | `Enum` plan-IR node + per-(relation, mode) enumerator table; mode inference (with reordering) in plan compilation; all three substrates in M5 (native CPS emission; compute fueled HOL function; cv cv_auto_trans of the same in the revert bracket); gates: 3-way conformance + cv hygiene regression |
| M5-D7 | Smart-gen triggers | Hol_reln-recovered relations + Horn-shaped boolean function equations (on-the-fly intro conversion, zero definitions); full flattening stays excluded |
| M5-D8 | Bounded-num + λ gate | Equivalence-rewrite bounded ∀/∃ (`<`/`≤`/`IN count`/`MEM`) to `EVERY`/`EXISTS` over `COUNT_LIST` (lemmas in refuteTheory); `has_unexpanded_binder` λ clause relaxed to recurse into bodies; corpus-sweep acceptance gate, whitelist fallback recorded |
| M5-D9 | `path` registration | `path_case` added upstream in pathScript.sml (+ TypeBase, llist-modernization precedent; omission verified historical, not design); `lbtree` + `path` join the builtin codatatype table |
| M5-D10 | DB harvest | Lazy at the MF detection guard: per-type home-theory shape scan, sound-by-validation via the existing registration checks, session-cached (incl. negatives), Unknown unchanged on miss |
| M5-D11 | Frac / `rat` | Carrier = existing `frac` typedef + ersatz suite in refuteTheory (normalization-by-construction argument documented + pinned); registration default-on at M5 exit iff the ExpectNone rat corpus is green, else opt-in |
| M5-D12 | Mono `inv`/`O` | Coverage-only (promotion already landed in M4): four test layers + written curried-adaptation soundness argument + stale-text fixes. Demote-first rejected |

- 2026-07-23 — M5-D11: the 13-case solver-gated `rat` ExpectNone
  corpus (including equality shapes) is green after Frac
  constant-layer unification; rational Frac registration is therefore
  default-on, while `real` remains deferred.

## 2. Research ground truth (what we are cloning)

> **Full research reports**: the complete investigation reports this
> section condenses are preserved in `.agent-files/research/` (see
> `research/INDEX.md`): the Nitpick and Quickcheck implementation
> maps, the Kodkod/try integration report, the two HOL4 surveys, and
> the adversarially verified literature synthesis.
>
> **Stable reference copies**: all Isabelle sources cited in this
> section are snapshotted (from Isabelle2025-2) in
> `.agent-files/source/` — the complete `src/HOL/Tools/Nitpick/*.ML`,
> `src/HOL/Tools/Quickcheck/*.ML` (+ the two `Narrowing_Engine` `.hs`
> files), `src/Tools/{quickcheck,try}.ML`,
> `predicate_compile_quickcheck.ML`, and the theory-side scaffolding
> `Nitpick.thy` / `Quickcheck_{Random,Exhaustive,Narrowing}.thy`.
> Line-number references below resolve against these copies.

### 2.1 Quickcheck (Isabelle sources: `src/Tools/quickcheck.ML`,
`src/HOL/Tools/Quickcheck/{quickcheck_common,random_generators,exhaustive_generators,narrowing_generators,abstract_generators,find_unused_assms}.ML`,
theories `Quickcheck_Random.thy`, `Quickcheck_Exhaustive.thy`, `Quickcheck_Narrowing.thy`)

Facts that drive the design:

- **Framework**: testers registered in generic data
  (`Quickcheck.add_tester`); active testers run **in parallel**
  (`Par_List.get_some`) under `Timeout.apply_physical`; result record
  carries `counterexample : (bool * (string * term) list) option` where
  the bool is the **genuine** flag, plus eval terms, timings, reports.
- **Counterexample semantics**: partial/underspecified functions raise
  ML `Match` during testing; the `catch_match` wrapper converts that
  into a *potentially spurious* counterexample (`genuine = false`).
  Flow: on a potential cex, print it and keep searching genuine-only;
  `abort_potential` / `genuine_only` options modify this.
- **Random**: class `random :: natural ⇒ seed ⇒ ('a × (unit ⇒ term)) × seed`
  — every generated value paired with a *lazy term reconstruction*.
  Datatype instances derived per type: weighted constructor selection
  (`Random.select_weight`), recursion budget via
  `beyond k l = (if l > k then l else 0)` zeroing recursive constructor
  weights at size exhaustion, size floor via shortest constructor path.
  Function values: lazy association-list memoization (`random_fun_aux`),
  displayed as `fun_upd` chains. No shrinking.
- **Exhaustive** (default): CPS classes
  `exhaustive : ('a ⇒ (bool × term list) option) ⇒ natural ⇒ (bool × term list) option`
  (+ `full_exhaustive` threading term reconstruction, `check_all` for
  complete enumeration of finite `enum` types, `bounded_forall` for
  validators, `fast_exhaustive` exception-based). **Smart quantifiers**
  (`mk_smart_test_term'`): premises restructure generation — an
  equality premise `x = e` binds `x` by `let`; a constructor-pattern
  equality becomes a `case` that only continues in the matching branch;
  other premises guard before later variables are generated. This is a
  real program transformation, *not* a codegen passthrough.
- **Sizes/iteration**: size 1..`size` (default 10), `iterations` 100
  (random); combined (cardinality, size) enumeration ordered by
  `card + size` for finite-type instantiations; type variables
  instantiated with finite types `finite_1..finite_N`
  (`finite_types` = true, `finite_type_size` = 3), one monomorphic goal
  per instantiation, tested with `check_all`.
- **Narrowing**: emits Haskell (`Narrowing_Engine.hs`,
  `PNF_Narrowing_Engine.hs`), LazySmallCheck-style: symbolic variables
  refined only when the property forces them (sentinel exception
  carrying the variable position); PNF engine supports existentials via
  a quantifier tree with three-valued caching; functions finitized to
  `ffun`/`cfun` datatypes; `partial_term_of` displays partially refined
  values with `_` wildcards. Requires GHC in Isabelle — we will instead
  implement the same semantics natively in SML (D4).
- **Derivation plumbing**: datatype-package plugins auto-derive
  instances at `Datatype` time; types recursive under a function type
  get no exhaustive/narrowing instance; `quickcheck_generator` command
  derives generators for an *abstract* type from user-supplied
  "constructors" (+ optional characteristic predicate, used by the
  `use_subtype` lifting).
- **Options** (all become Refute config fields; Isabelle defaults in
  parens): size (10), iterations (100), depth (10), timeout (30),
  default_type, no_assms (false), report (true), quiet, verbose,
  genuine_only (false), abort_potential (false), finite_types (true),
  finite_type_size (3), use_subtype (false),
  allow_function_inversion (false), tag, eval terms, expect.

### 2.2 Nitpick (Isabelle sources: `src/HOL/Tools/Nitpick/*.ML`,
`Nitpick.thy`; papers: Blanchette & Nipkow ITP 2010, Blanchette TAP
2010 "Relational analysis of (co)inductive predicates ...", Blanchette
& Krauss "Monotonicity inference for higher-order formulas" (IJCAR
2010/JAR 2011), Blanchette's PhD thesis TU München 2012; Torlak &
Jackson TACAS 2007 for Kodkod; Kuncak & Jackson ESEC/FSE 2005 for the
SUA idiom)

Pipeline (from `nitpick.ML` `pick_them_nits_in_term`, ~740 lines):

1. **Goal setup**: negate conjecture (`falsify`), take assumptions,
   build `hol_ctxt` with tables: definitions, simps/psimps,
   intro rules for (co)inductive predicates, ersatz constants.
2. **Preprocess** (`nitpick_preproc.ML`): unfold definitions → close
   form → skolemize (positive existentials, depth 3) → **specialize**
   constants on static higher-order/ground arguments (defunctionalization
   with congruence axioms) → collect definitional/nondefinitional
   axioms per constant (depth-capped recursion; tracks
   `got_all_mono_user_axioms` / `no_poly_user_axioms` for the
   genuineness verdict) → optional **binarize** nat/int (two's
   complement via a `word` datatype over `unsigned_bit`/`signed_bit`)
   → **box** functions/pairs (`FunBox`/`PairBox` — separate cardinality
   control) → destroy constructor applications into
   discriminator/selector form → destroy set comprehensions and
   quantified equalities → distribute/push quantifiers.
3. **Monotonicity** (`nitpick_mono.ML`, self-contained mtype/annotation
   calculus reduced to SAT): monotonic types share one scope block and
   need only maximal cardinality — the main scope-pruning lever.
   Datatypes are fundamentally monotonic; others get the calculus under
   `tac_timeout` (0.5 s).
4. **Scopes** (`nitpick_scope.ML`): per-type cardinality rows
   (card default `1-10`), per-predicate unroll depths (`iter` default
   `0,1,2,4,8,12,16,20,24,28`), `bits` `1-10`, `bisim_depth` 9. Cartesian
   product ordered by a cost heuristic favoring small synchronized
   cards, truncated at `max_scopes` = 5000; inconsistent card
   assignments repaired (constructors can't populate the requested
   card). Auto mode caps ranges at 6.
5. **Translation**: HOL term → **nut** IR (`nitpick_nut.ML`) →
   representation selection (`nitpick_rep.ML`:
   `Atom/Struct/Vect/Func/Opt/Formula(polarity)`) → Kodkod formula via
   ~40 peephole smart constructors (`nitpick_peephole.ML`,
   `nitpick_kodkod.ML`). Three-valued (Kleene) logic realized as
   polarity-tracked formula pairs; `none` (empty relation) is ⊥ inside
   terms. Datatypes: **SUA** axioms (Selector-Uniqueness-Acyclicity +
   partition; GENERATOR deliberately omitted — models are
   subterm-closed finite substructures; sound in the three-valued
   setting, Thm 5.2 of TAP 2010). Acyclicity for mutual recursion via
   an NFA over selector edges and SCC decomposition; symmetry-breaking
   axioms per datatype (`datatype_sym_break` = 5). Codatatypes: **SUB**
   (drop acyclicity, add bisimilarity axiom with iterator depth
   `bisim_depth`); post-hoc `bisimilar_values` recheck feeds
   `codatatypes_ok`. (Co)inductive predicates, three strategies:
   well-founded (termination tactic proves wf → use fixed-point
   equation directly), else **unroll** `iter` times through an iterator
   type, or the **star trick** for linear predicates (rewrite as
   `base ∪ step* · base` with rtrancl — exact, no unrolling). nat/int:
   unary atom encoding with tabulated `Suc`/`+`/`<` relations by
   default, binary optional. Sets = `α → bool` function graphs
   (`Func (_, Formula Neut)`).
6. **Solve**: per scope emit up to two Kodkod problems — a *sound* one
   (genuine models) and an *unsound* one (potential models, bounded
   quantifiers); batch 50 problems per Kodkodi invocation
   (`solve_all`); incremental SAT (SAT4J) when >1 solutions requested;
   drop sound problems whose unsound sibling was UNSAT.
7. **Reconstruct** (`nitpick_model.ML`): relation tuples → HOL terms
   per rep; special displays: `…` unrepresentative, `?` unknown, `_`
   irrelevant, `ω` cyclic codata values; `eval` terms evaluated in the
   model; per-type `atoms` naming; registered term postprocessors
   (e.g. `real`/`rat` via the `Frac` ersatz representation).
8. **Verdict**:
   `genuine ⟺ got_all_user_axioms ∧ none_true wfs ∧ sound_finitizes ∧ total_consts ≠ SOME true ∧ codatatypes_ok`;
   outcomes `genuine` / `quasi_genuine` / `potential` / `none` /
   `unknown`, with "Try again with ..." hints naming the responsible
   options.
9. **Kodkod invocation** (`kodkod.ML` external path — Isabelle's
   default; the in-JVM Scala path was demoted for timeout robustness):
   write textual `.kki` (settings incl. `solver: "..."`,
   `univ: u<card>`, bounds, int_bounds, `solve <formula>;`), run
   `kodkodi -max-msecs T [-solve-all] -max-solutions N < f.kki`, parse
   `---OUTCOME---` / `---INSTANCE---` / `relations:{...}` markers.
   Kodkodi 1.5.7 component: `kodkod-1.5.jar`, `kodkodi-1.5.7.jar`,
   ANTLR runtime, `sat4j-2.3.jar` (pure Java, always works), optional
   native JNI solvers (x86-64 Linux/macOS only) and external MiniSat.
   Timeout fudge 250 ms for JVM startup; result cache keyed on problem.
- **Theory scaffolding** (`Nitpick.thy`): `FunBox`, `PairBox`, `word`,
  `unsigned_bit`/`signed_bit`, `bisim_iterator`, `bisim`,
  `bisim_iterator_max`, `Quot`, `safe_The`, `unknown`, ersatz constants
  (`wf' r ≡ acyclic r ∧ (finite r ∨ unknown)`, `card'`, `sum'`,
  `fold_graph'`, `wfrec'`), `nitpick_unfold/simp/psimp` attributes,
  `Frac` machinery for `rat`/`real`.
- **Limitations to inherit knowingly**: cannot genuinely falsify
  essentially-existential quantification over infinite types (only
  potential cexes there); schematic *type* variables rejected;
  polymorphic axioms degrade verdict to quasi-genuine.

### 2.3 `try` integration (Isabelle `src/Tools/try.ML`)

Tools register `{name, weight, auto_option, body}`; the `try` command
runs them via `Par_List.get_some`, first success wins; auto mode runs
in the background at 2 s budget. Weights: solve_direct 10,
quickcheck 20, nitpick 50. This is the model for Refute's front-end
orchestration (D7), minus the async-editor part (no PIDE in HOL4).

### 2.4 HOL4 assets (verified in this tree)

- `src/compute/src/computeLib` — `CBV_CONV`/`EVAL`, compset
  registration, `add_datatype_info`, `RESTR_EVAL_CONV`, `set_skip`.
- `src/num/theories/cv_compute/automation/cv_transLib` — `cv_trans`,
  `cv_auto_trans`, `cv_eval`, `cv_eval_raw`; first-order `cv` fragment,
  termination obligations, closed terms.
- `tools-poly/execompile.ML`, `tools-poly/poly/quse.sml` — the
  `PolyML.compiler` (reader + params → thunk) in-process compilation
  idiom.
- `src/emit/EmitML` + `ConstMapML` + `src/emit/ML/*` — HOL→SML
  extraction precedent (file-based, aging); we mine `ConstMapML`
  mappings but write a fresh in-memory extractor (M2).
- `src/1/TypeBase(.Pure)` — per-type: constructors, case const/def,
  nchotomy, distinctness, injectivity, size, fields/accessors/updates
  (records), recognizers, destructors, `extra` slot; non-datatypes via
  `mk_nondatatype_info`. `src/datatype/EnumType` for enumerated types.
- `src/IndDef/IndDefLib` — `Hol_reln` saves `NAME_rules/ind/strongind/cases`;
  per-theory rule-induction and monotonicity registries (`ThmSetData`).
  `CoIndDefLib.Hol_coreln` for coinductive relations.
- `src/HolSat` — DIMACS pipeline, bundled minisat, countermodel path
  (`SAT_cex`), oracle precedent. `src/metis/normalForms` — NNF/CNF,
  `SKOLEMIZE_CONV`, definitional CNF. `src/metis/mlibModel` — Hurd's
  finite model evaluator (random perturbation search; useful for test
  cross-checking, not on the critical path).
- `src/HolSmt/SolverSpec` — external-solver pattern: write temp file,
  `Systeml.system_ps (cmd ^ infile ^ " > " ^ outfile)`, parse; env-var
  configuration (`HOL4_Z3_EXECUTABLE` precedent); `is_configured`
  gating in selftests. HolSmt never parses models back — nothing to
  reuse there.
- `src/portableML/poly/concurrent/Timeout` — `Timeout.apply`;
  `src/AI/sml_inspection/smlTimeout` — thread kill. `Random` (Paulson
  LCG) in `src/portableML/poly`.
- `src/coalgebras/` — `llist`, `stream`, `ltree`, `itree`: the concrete
  codatatypes to register with the MF backend.
- Build/selftest conventions: `src/HolSmt/Holmakefile`, `selftest.sml`
  with `testutils`, entry via `src/parallel_builds/core/Holmakefile`
  (`SRCRELNAMES`), docs in `Manual/Description/*.smd`.
- Name audit: `refuteLib` taken (Harrison); bare `Refute` free; no
  quickcheck/nitpick/kodkod artifacts anywhere; no JVM dependency
  anywhere (Kodkodi introduces it, optional at runtime).

## 3. Architecture

```
src/HolRefute/
  refuteScript.sml         -- support theory (§3.4): ersatz consts, boxes,
                              bisim scaffolding, finite enum types rf1..rf6
  Refute.sig / Refute.sml  -- public API: config, results, registry,
                              refute / refute_goal / REFUTE_TAC, per-backend
                              entries, certification
  Refute_Core.sml          -- problem/result/certainty types, backend
                              signature, orchestration (threads+Timeout),
                              monomorphization, reporting/pretty-printing
  Refute_Cert.sml          -- counterexample certification via EVAL/cv_eval
  -- QC backend --
  Refute_Gen.sml           -- generator *specifications* derived from
                              TypeBase; user registry for custom/abstract
                              type generators
  Refute_Eval.sig/.sml     -- evaluator (substrate) interface + registry
  Refute_EvalCompute.sml   -- substrate 1: computeLib
  Refute_EvalCv.sml        -- substrate 2: cv_transLib/cv_eval
  Refute_EvalSML.sml       -- substrate 3: extraction + PolyML.compiler
  Refute_Extract.sml       -- HOL -> SML extraction (executable fragment)
  Refute_QC.sml            -- strategies: random, exhaustive (smart
                              quantifiers), size/iteration loops, reports
  Refute_Narrow.sml        -- (M5) native SML lazy narrowing engine
  -- MF backend --
  Refute_Forl.sml                  -- port of kodkod.ML: FORL AST,
                                      .kki writer, output parser,
                                      Kodkodi invocation, cache
  Refute_ForlSat.sml               -- port of kodkod_sat.ML (SAT4J
                                      default)
  Refute_ModelFinder_HOL.sml       -- port of nitpick_hol.ML:
                                      hol_ctxt, tables, TypeBase/
                                      IndDef recognizers, ersatz,
                                      (co)datatype + quotient +
                                      record handling
  Refute_ModelFinder_Preproc.sml   -- port of nitpick_preproc.ML
  Refute_ModelFinder_Mono.sml      -- port of nitpick_mono.ML
  Refute_ModelFinder_Scope.sml     -- port of nitpick_scope.ML
  Refute_ModelFinder_Peephole.sml  -- port of nitpick_peephole.ML
  Refute_ModelFinder_Rep.sml       -- port of nitpick_rep.ML
  Refute_ModelFinder_Nut.sml       -- port of nitpick_nut.ML
  Refute_ModelFinder_Kodkod.sml    -- port of nitpick_kodkod.ML
  Refute_ModelFinder_Model.sml     -- port of nitpick_model.ML
  Refute_ModelFinder.sml           -- port of nitpick.ML: driver,
                                      scopes loop, batching, verdicts
  selftest.sml
  Holmakefile
  README
```

Modules keep a 1:1 correspondence with their Isabelle sources where a
port is intended; deviations are listed in §3.5. All Poly-only.

### 3.1 Core types (Refute_Core)

```sml
datatype certainty = Genuine | QuasiGenuine of string list (* reasons *)
                   | Potential of string list

type counterexample =
  { backend  : string,            (* "random" / "exhaustive" / "kodkod" ... *)
    certainty: certainty,
    bindings : (term * term) list,  (* free var |-> witness *)
    evals    : (term * term) list,  (* requested eval terms |-> values *)
    cert     : thm option,          (* |- ~instance, when certified *)
    scope    : (hol_type * int) list option,  (* MF: cardinalities *)
    stats    : (string * int) list }

datatype outcome =
    Counterexample of counterexample list
  | NoCounterexample          (* exhausted the search space: MF "none",
                                 QC check_all exhaustion *)
  | Unknown of string list    (* timeout / not executable / not configured *)

type problem =
  { goal : term, assumptions : term list, evals : term list }

type backend =
  { name : string, weight : int,
    configured : unit -> bool,
    run : config -> problem -> outcome }
```

A `backend` registry (`register_backend`, ordered by weight) mirrors
`Quickcheck.add_tester` + `Try.tool_setup`. QC strategies and the MF
backend are all registered through it; users can add more.

`config` is a typed record with functional updaters and a global
default (settable, printed by `Refute.show_config()`). Common fields:
`timeout`, `backends` (NONE = all configured), `genuine_only`,
`abort_potential`, `evals`, `expect` (for tests:
`ExpectCex | ExpectNone | ExpectUnknown | NoExpectation`), `verbose`
(via `Feedback.register_trace "Refute"`), `max_counterexamples`.
QC sub-record: `size`, `iterations`, `depth`, `finite_types`,
`finite_type_size`, `substrate` (Auto | Compute | Cv | NativeSML),
`allow_function_inversion`, `use_subtype`. MF sub-record: `card`
(global + per-type alist, ranges as int lists), `iter`, `bits`,
`bisim_depth`, `box`/`finitize`/`mono`/`wf`/`total_consts` three-valued
smart options (global + per-item), `sat_solver`, `batch_size`,
`user_axioms`, `specialize`, `destroy_constrs`, `star_linear_preds`,
`binary_ints`, `datatype_sym_break`, `kodkod_sym_break`,
`max_potential`, `max_genuine`, `atoms`, `whack`, `need`, `format`,
`show_consts/skolems/types`, `tac_timeout`, `max_threads`, `debug`,
`overlord`. This is the full Nitpick/Quickcheck option surface mapped
into one record; names keep Isabelle's vocabulary.

**Orchestration**: `Refute.refute cfg tm`:
1. Normalize the problem (universal closure; optional assumption use).
2. **Monomorphization step shared by both backends**: if the goal has
   type variables, produce instantiations over the `rf1..rfN` finite
   enum types (QC parity: `finite_types`); the MF backend receives only
   monomorphic problems (Nitpick parity: it rejects schematic tyvars —
   our front-end removes them first, which is strictly more capable).
3. Spawn one Poly/ML thread per selected backend
   (`Thread` + `Timeout.apply` from `portableML/poly/concurrent`),
   race under the deadline, interrupt losers on first
   `Counterexample`; merge `Unknown` reasons otherwise. Determinism
   knob: `backends := SOME [name]` or a `sequential` flag.
4. Certify (§3.2), check `expect`, pretty-print report.

`Refute.refute_goal` pulls `proofManagerLib.top_goal()`;
`REFUTE_TAC : tactic` behaves as `ALL_TAC` when nothing is found within
budget and fails with the formatted counterexample report when one is
found (so it can be dropped into scripts/CI as a conjecture guard).
Per-backend direct entries: `Refute.quickcheck`, `Refute.nitpick` (thin
config presets over the same machinery).

### 3.2 Certification (Refute_Cert)

Given bindings `[x1 ↦ v1, ...]` for goal `∀xs. body`:
instantiate, then attempt `EVAL ⌜body[vs]⌝` (fallback `cv_eval` when
translatable). If it reduces to `F`, forward-prove
`⊢ ¬(∀xs. body)` (witness introduction, `EXISTS`-chain over the
negated closure) and attach as `cert`. If reduction gets stuck or
raises, the certainty degrades to `Potential ["underspecified ..."]`
— this subsumes Isabelle's `catch_match` classification *and* filters
any unsoundness of the native-SML substrate: **a counterexample is
never reported as Genuine from the QC backend unless certification
succeeded**. MF counterexamples: certification attempted the same way
when the goal is executable; otherwise the Nitpick verdict formula
(§2.2 item 8) decides `certainty` and `cert = NONE`.

### 3.3 QC backend

**Generator specifications** (Refute_Gen). For each type, derived from
TypeBase at first use (cached in a per-session table, invalidated by
theory load):

```sml
datatype genspec =
    GenDatatype of { constrs : (term * hol_type list) list,
                     recursive : bool list, weights : int list,
                     min_size : int }          (* shortest-path floor *)
  | GenEnum of term list                        (* check_all-able *)
  | GenFun of hol_type * hol_type               (* finite dom / assoc-list *)
  | GenNum of numkind                           (* num, int, char, string,
                                                   words via dimindex *)
  | GenCustom of custom_gen                     (* user-registered *)
```

User registry `register_generator : hol_type -> custom_gen -> unit` and
`abstract_generator : {ty, constructors : term list, pred : term option} -> unit`
(the `quickcheck_generator` analog — pred feeds premise insertion, the
`use_subtype` analog). Types recursive under function types are
rejected for exhaustive (Isabelle parity) with a clear message.

**Strategies** (Refute_QC):

- *random*: sized loop 1..size, `iterations` draws per size; weighted
  constructor choice with the `beyond` budget trick and `min_size`
  floor (exact port of `random_aux` semantics, but as an ML-level
  interpreter of `genspec` for the compute/cv substrates and as
  generated SML for the native substrate); function arguments via
  memoized assoc-list generation displayed as `⌜(λx. d) (a =+ b) ...⌝`
  (`combinTheory.UPDATE`), gated by `allow_function_inversion` for
  inversion-style use.
- *exhaustive* (default): CPS enumeration with size bound; **smart
  quantifier transformation performed on the HOL goal before
  compilation**: premise-equality `let`-binding, constructor-pattern
  `case` splitting, premise-guard hoisting between quantifier
  bindings — port of `mk_smart_test_term'` at the term level so all
  three substrates benefit identically. Finite types (`GenEnum`,
  including `bool`, enum datatypes, words with small `dimindex`,
  `rfN`) use complete enumeration and can return `NoCounterexample`
  with meaning (goal *proved* for those instantiations — reported as
  such, never as a theorem).
- Size/cardinality interleaving for monomorphized goals ordered by
  `card + size` (parity with `test_term_with_cardinality`).

**Substrate interface** (Refute_Eval):

```sml
type run_result = CexFound of (term * term) list * bool (* genuine? *)
                | Exhausted | GaveUp of string
type substrate =
  { name : string,
    applicable : problem -> bool,   (* executability check *)
    compile : config -> compiled_test,  (* one-time cost *)
    run : compiled_test -> strategy_schedule -> run_result }
```

1. **Compute substrate**: instantiate + `EVAL` per test case;
   `applicable` = all constants have compset equations
   (`computeLib.listItems` check); universal, slow. Stuck reduction ⇒
   potential cex candidate (goes to certification, which will also be
   stuck ⇒ reported `Potential`).
2. **cv substrate**: build the *whole test loop* as a HOL function
   (generator + property + size loop, returning
   `NONE + SOME bindings`), `cv_auto_trans` it, one `cv_eval_raw` call
   per schedule chunk. Applicable when `cv_trans` succeeds on all
   involved constants (attempted once, cached). Fast *and* the loop
   itself is verified; certification still runs on the result.
3. **Native SML substrate**: `Refute_Extract` translates the executable
   first-order+HO-executable fragment (datatypes → SML datatypes,
   `num`→`IntInf.int`, recursive definitions from `DefnBase`/compset
   equations, `case`, `let`, literals; explicit failure on
   non-executable constants) into an in-memory SML source string;
   generators emitted as SML (CPS exhaustive / seeded random, exact
   analog of Isabelle's generated code incl. `catch_match ⇒ handle
   Match` and term-reconstruction thunks); compiled with
   `PolyML.compiler` (idiom from `tools-poly/execompile.ML`), executed
   with `Timeout.apply`. Millions of tests/sec; all hits re-checked by
   certification.

`substrate = Auto` picks: NativeSML if extractable, else Cv if
translatable, else Compute — recorded in `stats` for transparency.

### 3.4 Support theory (`refuteScript.sml`)

- Finite enum types `rf1 ... rf6` (via `EnumType.define_enum_type`) for
  type-variable instantiation (`finite_type_size` ≤ 6).
- MF scaffolding (Nitpick.thy ports): `funbox`/`pairbox` datatypes,
  `word` over bit typedecls for binary ints, `bisim_iterator` typedecl,
  `refute_bisim`/`refute_bisim_max` constants, `Quot`, `safe_The`,
  `unknown`, ersatz definitions `wf'`, `card'`, `sum'`, `fold_graph'`,
  `wfrec'`; `Frac`-style representation for `rat`/`real` registration.
- Theory-data registries (persisted via `ThmSetData`, matching
  IndDefLib's pattern): `refute_simp`, `refute_psimp`,
  `refute_unfold` theorem sets (the `nitpick_simp/psimp/unfold`
  attribute analogs), codatatype registrations, frac-type
  registrations, term postprocessors (ML-level, session-only).

### 3.5 MF backend — port with deviations

Straight ports (same algorithms, same defaults, HOL4 idioms):
`Refute_Forl` (incl. problem cache, `solve_all` batching, timeout
fudge), `Refute_ForlSat` (SAT4J default; external-solver env vars
optional),
`Refute_ModelFinder_{Mono,Scope,Peephole,Rep,Nut,Kodkod,Model,Preproc}`,
driver `Refute_ModelFinder` (sound/unsound problem pairs, batch loop, verdict
formula, "Try again with ..." hints, `max_potential`/`max_genuine`).

Kodkodi invocation: `HOL4_KODKODI` env var pointing at a Kodkodi
installation directory (we exec `$HOL4_KODKODI/bin/kodkodi`, or accept
a direct executable path); `Refute_Forl.is_configured()` probes it
(HolSmt `Z3.is_configured` pattern); selftest gates on it. README
documents obtaining Kodkodi (Isabelle components mirror
`https://isabelle.in.tum.de/components/` — `kodkodi-1.5.7.tar.gz` —
or building from Blanchette's repository) and the JVM requirement.

Deviations forced or enabled by HOL4:

- **No type classes**: drop `add_axioms_for_sort` / class-axiom
  machinery entirely; no sort constraints in monomorphization.
- **Type variables**: handled by front-end monomorphization (§3.1);
  the backend itself asserts a monomorphic goal.
- **Definitional tables**: built from `DefnBase` (user definitions +
  congruences), `TypeBase` (case/size/constructor theorems),
  `DB.definitions`, the `refute_simp/psimp/unfold` sets, and
  `IndDefLib`'s per-theory registries for (co)inductive predicates
  (`NAME_rules/ind/cases` located via the rule-induction map; intro
  rules recovered from `_rules`). Equations are equationalized as in
  `equational_fun_axioms`.
- **Records** are TypeBase datatypes with field info — the
  `optimized_record_get/update` path keys off `TypeBase.fields_of`.
- **Codatatypes**: no codatatype package exists; ship a registration
  API `register_codatatype {ty, constructors, ...}` (Nitpick has the
  same API) with built-in registrations for `llist`, `ltree`,
  `itree`, `itreeTau` (constructor sets from `src/coalgebras`;
  amended 2026-07-19 per M4-D8 — `stream` was listed originally but
  is a type abbreviation `:num -> 'a`, not a type operator, and is
  unregistrable by construction); coinductive predicates via the
  CoIndDefLib coinduction registry added in M4 (M4-D7).
- **Quotients**: `src/quotient` registration → `optimized_quot_type_axioms`
  analog using the stored equivalence theorem.
- **Words/fcp**: `:'a word` with known `dimindex` is an exact finite
  type (cardinality 2^n) — better than Isabelle, where words are
  ordinary datatypes; encode via exact `Atom` reps when `n` small,
  refuse otherwise (message suggests card override).
- **Well-foundedness tactic**: where Nitpick calls
  `lexicographic_order`/`size_change`, we call HOL4's `WF_REL_TAC`-less
  automatic prover: `TotalDefn`'s termination machinery
  (`TotalDefn.guessR`-driven) under `tac_timeout`; failures simply mean
  "not wf" → unrolling (sound direction), so weakness here costs only
  precision, never soundness.

### 3.6 Reporting

One formatter for both backends (Isabelle's presentation, adapted):

```
Refute found a counterexample (backend: exhaustive, size 3, 0.4s):
  xs = ⌜[a; a]⌝    ys = ⌜[]⌝
Evaluated terms:
  LENGTH xs = ⌜2⌝
Certified: ⊢ ¬(REVERSE [a;a] ++ [] = [a;a] ++ REVERSE [])
```

potential/quasi verdicts print their reasons and the "Try again with
..." option hints. `expect` mismatches raise (selftest driver).

## 4. Milestones

### M1 — Framework + tester on EVAL (first useful release)
- `src/HolRefute` skeleton, Holmakefile (Poly-gated), build wiring in
  `src/parallel_builds/core/Holmakefile`, sigobj linking.
- `Refute_Core` (types, registry, config, monomorphization,
  orchestration incl. threads/Timeout), `Refute_Cert`, reporting.
- `refuteScript.sml` part 1 (rf types, theorem-set registries).
- `Refute_Gen` (datatype/enum/num/fun specs, user + abstract
  registries), `Refute_QC` random + exhaustive with smart quantifiers,
  compute substrate, function generators, finite-type instantiation.
- `Refute.sig` public API, `REFUTE_TAC`, `refute_goal`.
- `selftest.sml`: ported subset of Isabelle's `Quickcheck_Examples.thy`
  (needle set chosen during implementation) + HOL4-specific cases
  (records, words, quotients-as-unknown), all via `expect`.
- Acceptance: refutes the standard corpus (`REVERSE xs = xs`,
  `nub`/`ALL_DISTINCT` laws, arithmetic non-theorems) in default
  config; `bin/build -t --seq=tools/sequences/upto-parallel` green.

### M2 — Fast substrates
- `Refute_Extract` + native SML substrate (generated generators +
  property, `PolyML.compiler`, Match-catching, seeds); cv substrate
  (whole-loop translation); `Auto` substrate selection; performance
  target: ≥10^5 tests/sec native on list/nat properties (parity with
  Isabelle's reported throughput order).
- Substrate conformance suite: all three substrates must agree on the
  selftest corpus (differential testing).

### M3 — Kodkod core
- `Refute_Forl`, `Refute_ForlSat`, `HOL4_KODKODI` configuration,
  round-trip tests on hand-written FORL problems (port of
  `nitpick_tests.ML` ideas).
- `Refute_ModelFinder_HOL` (tables, recognizers, ersatz),
  `Refute_ModelFinder_Preproc`
  (definitional axioms, skolemization, destroy_constrs; specialization
  and boxing deferred to M4 per M3-D3), `Refute_ModelFinder_{Scope,Rep,Nut,
  Peephole,Kodkod,Model}` for: plain datatypes (SUA + acyclicity NFA +
  symmetry breaking), records, unary nat/int, sets/functions,
  wf-recursive functions, model reconstruction, sound/unsound pairs,
  genuine/potential verdicts.
- Acceptance: refutes the classic Nitpick demos (e.g. `hd`/`tl`
  non-theorems, tree properties) with genuine verdicts; correct
  `potential`-only behavior on essentially-existential goals over num.

### M4 — Nitpick depth (complete 2026-07-21)
- `Refute_ModelFinder_Mono` (mtype calculus) + scope pruning; specialization +
  boxing complete; inductive predicates (wf check via TotalDefn /
  unrolling / star trick); codatatype registrations + bisimulation
  (llist corpus); quotients; binary ints; `iter`/`bits`/`bisim_depth`
  option surface complete; batching + incremental multi-model
  (`max_potential`/`max_genuine`).
- Acceptance: the level-2 port of the selected
  `~~/src/HOL/Nitpick_Examples` corpus, including Core, Datatype, Induct,
  Typedef, Manual, and Hotel equivalents, has re-baselined `expect`
  verdicts and certificate pins.  The JVM-free, soundness, differential,
  theory-hygiene, full-build, and pedant gates are green.  The itemized
  close-out is recorded in `M4_ACCEPTANCE_SWEEP.md`.

### M5 — Parity completion (complete 2026-07-24)
- `Refute_Narrow`: native SML lazy narrowing (thunked
  `narrowing_term` refinement, sentinel-exception position reporting,
  PNF quantifier tree for existentials, `ffun`/`cfun` function
  finitization, partial-value display with `_`) as a fourth QC
  strategy.
- Smart generators: mode analysis over premise relations
  (`Hol_reln` intro rules) compiling premise-driven enumerators —
  scoped-down reimplementation of `Predicate_Compile_Quickcheck`
  (CPS positive-generator compilation only).
- Bounded-quantifier preprocessing rewrites guarded `<`, `≤`, `IN count`,
  and `MEM` ∀/∃ forms to executable `EVERY`/`EXISTS` traversals
  (`COUNT_LIST` for numeric bounds); the QC unexpanded-binder gate now
  recurses through λ bodies while retaining rejection of unexpanded
  quantifiers and choice. Exact rewrites, original-goal certification,
  cross-substrate behavior, and the level-2 corpus sweep are pinned.
- `find_unused_assms` analog; `Refute.try_refute` polish (weights,
  quiet mode) for use by external meta-tools; documentation chapter
  `Manual/Description/Refute.smd`; help doc entries.
- Complete deferred model-finder parity: register `lbtree` and `path`,
  harvest quotient and typedef registrations from their databases, add
  `merge_type_vars`, and implement the Frac/ersatz representation for
  `rat`, registered by default after normalization-faithfulness coverage.
- Add dedicated verdict, scope-fusion, soundness, and certified
  argument-order coverage for the M4-promoted monotonicity handling of
  relation inverse and composition (`inv` and `O`). Keep relation identity
  (`Id`) unfolded because there is no corresponding nut builtin.
- Close-out: every `PLAN_M5.md` §13 criterion passed on 2026-07-24,
  including configured and no-Kodkodi level-2 runs, theory export
  cleanliness, h4pedant, upto-parallel, documentation source gates,
  and public-source inventories. See `M5_ACCEPTANCE_SWEEP.md`.

Each milestone ends with: selftest green at `HOLSELFTESTLEVEL=2`,
`tools/h4pedant` clean, `bin/build -t --seq=tools/sequences/upto-parallel`.

## 5. Testing strategy

- `selftest.sml` (testutils): `expect`-driven corpus per backend and
  per substrate; configuration-gated for Kodkodi (skip + note when
  absent, HolSmt pattern).
- Differential testing: (a) substrates against each other (M2);
  (b) QC vs MF on executable finite-scope goals (both must agree on
  cex existence within the scope); (c) certification as the universal
  oracle — every Genuine result must carry `cert`.
- Unit level: FORL serializer golden files; `.kki` output parser on
  captured Kodkodi transcripts (checked into `src/HolRefute/tests/` so
  parser tests run without a JVM); genspec derivation on the zoo of
  TypeBase types (records, mutual recursion, nested recursion).
- Soundness spot-check: the `expect ExpectNone` corpus includes true
  theorems; any counterexample reported there fails the build.

## 6. Risks and mitigations

- **Kodkodi availability/maintenance** (upstream frozen at 1.5.7):
  text format is stable and self-contained; we pin to it and keep
  `Refute_Forl` behind an interface so a future pure-SML or
  Kodkod-2.x path can replace it (D5 records the rejected
  alternatives). No JVM ⇒ MF reports `Unknown ["kodkod not configured"]`,
  QC unaffected.
- **Extraction correctness** (native substrate): untrusted by design;
  certification gate (§3.2) means bugs cost completeness, not
  soundness. Differential substrate testing catches drift.
- **cv_trans applicability**: strictly best-effort; `Auto` falls back.
- **Thread/interrupt safety**: use only `portableML/poly/concurrent`
  primitives (`Timeout.apply`, `Thread_Attributes`), losers interrupted
  the way `smlTimeout.interruptkill` does; sequential mode is the
  escape hatch and the selftest default (determinism).
- **TotalDefn wf-prover weaker than Isabelle's lexicographic_order**:
  degrades to unrolling — precision loss only; per-const `wf := true`
  override exists (with the verdict downgrade Nitpick also applies).
- **Port volume** (~25 kLOC of Isabelle ML across Nitpick): mitigated
  by the strict 1:1 module mapping, milestone gating, and Isabelle's
  own regression corpus as the executable spec.

## 7. Bibliography (verified primary sources)

> **Local copies**: every paper below is stored in
> `.agent-files/papers/` as extracted text (`<slug>.txt`, via
> `pdftotext -layout`) with the PDF in `papers/pdf/`; see
> `papers/INDEX.md` for slugs, full citations, and source URLs.

- J. C. Blanchette, T. Nipkow: *Nitpick: A Counterexample Generator for
  Higher-Order Logic Based on a Relational Model Finder*, ITP 2010,
  LNCS 6172. — architecture, scopes, genuine/potential.
- J. C. Blanchette: *Relational Analysis of (Co)inductive Predicates,
  (Co)inductive Datatypes, and (Co)recursive Functions*, TAP 2010 /
  Software Quality Journal 2013. — SUA/SUB encodings, three-valued
  logic, wf/unroll/star.
- J. C. Blanchette, A. Krauss: *Monotonicity Inference for Higher-Order
  Formulas*, IJCAR 2010 / JAR 47(4), 2011. — the mtype calculi M1–M3.
- J. C. Blanchette: *Automatic Proofs and Refutations for Higher-Order
  Logic*, PhD thesis, TU München, 2012.
- E. Torlak, D. Jackson: *Kodkod: A Relational Model Finder*, TACAS
  2007. — FORL, sparse-matrix translation, symmetry breaking.
- V. Kuncak, D. Jackson: *Relational Analysis of Algebraic Datatypes*,
  ESEC/FSE 2005. — the selector/discriminator idiom.
- S. Berghofer, T. Nipkow: *Random Testing in Isabelle/HOL*, SEFM 2004.
- L. Bulwahn: *The New Quickcheck for Isabelle/HOL — Random,
  Exhaustive and Symbolic Testing under One Roof*, CPP 2012; *Smart
  Testing of Functional Programs in Isabelle*, LPAR-18 2012; PhD
  thesis, TU München 2013.
- C. Runciman, M. Naylor, F. Lindblad: *SmallCheck and Lazy SmallCheck*,
  Haskell Symposium 2008. — narrowing engine semantics.
- T. Weber: *SAT-based Finite Model Generation for Higher-Order Logic*,
  PhD thesis, TU München, 2008. — Nitpick's predecessor (the original
  Isabelle "Refute").
- Isabelle2025-2 distribution sources as cited throughout §2.
