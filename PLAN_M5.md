# Refute M5 — parity completion: implementation plan

Completed 2026-07-24. Every §13 exit criterion is green; the itemized
evidence and final gate commands are recorded in
`M5_ACCEPTANCE_SWEEP.md`.

Planned 2026-07-21 against the clean M4 tip (`b751e4f3f`). Research
ground truth: `research/m5-narrowing.md`, `research/m5-smart-generators.md`,
`research/m5-mf-parity.md`, `research/m5-frontend-polish.md`,
`research/m5-implementation-state.md` (all line-cited against the
`../source/` snapshots, the Isabelle2025-2 installation, and
`src/HolRefute/*` at the tip). Owner decisions M5-D1..D12 settled
2026-07-21 and recorded in `PLAN.md` §1.5. Nothing below is guessed;
every load-bearing claim cites a report or a verified source location.

## 1. Scope

M5 closes the PLAN.md §4 parity-completion list:

1. **Narrowing** (`Refute_Narrow`): native SML port of both Isabelle
   narrowing engines (plain + PNF), a lazy extraction mode in
   `Refute_Extract`, `ffun`/`cfun` function finitization, hole
   display, and — beyond Isabelle — certification of narrowing hits
   (grounding + case-split replay).
2. **Smart generators**: mode inference over `Hol_reln` intro rules
   *and* Horn-shaped boolean function equations, compiled to a new
   `Enum` plan node backed by per-(relation, mode) enumerators on all
   three substrates.
3. **Bounded-num quantifiers** (M1-D3 deferral) via equivalence
   rewrites to `EVERY`/`EXISTS` over `COUNT_LIST`, plus the global
   relaxation of the λ clause of `has_unexpanded_binder`.
4. **Deferred MF parity**: `lbtree`/`path` codatatype registration
   (with `path_case` added upstream), lazy typedef/quotient DB
   harvest, `merge_type_vars`, the Frac representation for `rat`,
   and the conditioned-on coverage for the already-promoted mono
   `inv`/`O` support.
5. **Front-end**: `find_unused_assms` analog, `try_refute`, the
   `certify` opt-out, quiet mode.
6. **Documentation**: `Manual/Description/Refute.smd` chapter + help
   docs.

Explicitly **not** in M5 (recorded follow-ons): compute-hosted
residual-inspection narrowing (m5-narrowing §5.4), full function
flattening (`predicate_compile_fun` scope — M5-D7 covers only the
Horn slice), higher-order/negative generator modes (m5-smart-gen
D-M5-SG4), `real` via Frac (rat only; certification of real literals
is a real blocker, m5-mf-parity §4.5 Q3), offset/interval bounded
forms `lo ≤ n ∧ n < hi` (plain `<`/`≤`/`count`/`MEM` cover the
corpus bulk), and eager whole-ancestry harvest.

Stale-text corrections shipped with M5: PLAN.md §4's M5 bullet
"Revisit monotonicity handling …" is re-worded to coverage-only
(the promotion landed in M4 — m5-implementation-state §4), and
README:157-169's deferral list is refreshed as items land.

## 2. Owner decisions for M5 (settled 2026-07-21)

| # | Decision | Choice |
|---|----------|--------|
| M5-D1 | Narrowing seam | Problem-datatype widening: substrate `compile`'s third argument becomes `datatype qc_problem = Plans of plan list \| Pnf of {prefix : (quant * term) list, body : term}`; `Narrowing` joins the strategy datatype; a registered narrowing backend dispatches it. Native SML is the only host; compute/cv answer `Inapplicable` (compute residual-inspection recorded as future work; cv verified impossible). Rejected: single generalized IR (union language, disjoint consumer fragments), PNF-in-strategy-payload (strategy stops being pure "how"), standalone backend (duplicates orchestration) |
| M5-D2 | Narrowing engines | Both engines ported with Isabelle's selection rule: plain when the prenexed goal is purely universal, PNF when existentials occur ∧ `allow_existentials` (default true). Rejected: plain-only (drops the headline capability), PNF-only (loses plain-engine parity) |
| M5-D3 | Narrowing certification | Replay certification ships in M5: partial hits are grounded via `total`-style minimal completion then EVAL-certified; existential (PNF) hits are certified by replaying the finite refinement tree as a case-split + EVAL proof of `⊢ ¬instance`; `Potential` only as the failure fallback. Isabelle-parity (unchecked genuine) rejected — violates D6 |
| M5-D4 | Certification opt-out | New qc-wide `certify : bool` (default true). `certify := false` skips `Refute_Cert` entirely (EVAL and replay); hits from all QC strategies are then labeled `Genuine` with `cert = NONE` — the MF convention: theorem absence is surfaced by the empty `cert` field and an "uncertified" marker in the report, not by the certainty label. Amended 2026-07-21 (owner, after the fundamentals discussion): the QC algorithms are metatheory-sound exactly as MF's encoding is (ground evaluation = HOL semantics; lazy-monotonicity for partial narrowing hits; the three-valued PNF logic makes depth bounds yield Unknown, never false refutations), so bug-free engines cannot mislabel at the Genuine grade and the epistemic status is symmetric with MF's uncertified Genuine; implementation bugs are the residual risk on both sides, policed by the same corpus/differential pins. Consequence: the "QC Genuine ⇒ cert attached" invariant holds conditional on `certify = true` and is pinned as such. Rejected: QuasiGenuine (the initial choice — would label the tool's configuration rather than the claim's algorithmic status), Potential (races would run past real hits), a fourth certainty constructor (surface without semantics) |
| M5-D5 | Narrowing default | Active by default at weight 40 (between random 30 and kodkod 50). Documented deviation from Isabelle's `quickcheck_narrowing_active = false`: their default is a GHC-availability hedge that does not apply to a native engine |
| M5-D6 | Smart-gen representation | New `Enum` plan-IR node + a per-(relation, mode) compiled-enumerator table; mode inference (with premise reordering) runs inside plan compilation; **all three substrates in M5**: NativeSML emits recursive CPS enumerators, Compute EVALs a fueled HOL function, cv `cv_auto_trans`'s the same fueled function inside the existing snapshot/revert bracket. Acceptance gates: three-way substrate conformance on Enum plans + a `theory_tests` hygiene regression for enumerator definitions. Rejected: intro-rule unfolding into plans (cannot express recursion), separate backend, native+compute-only staging (weakens the differential-testing acceptance) |
| M5-D7 | Smart-gen triggers | Premises headed by (a) `Hol_reln`-recovered relations (the existing intro table) and (b) boolean-valued function constants whose defining equations are syntactically Horn-shaped (`p pat = conj of atoms`), converted to intro-rule form on the fly — no definitions created. Full function flattening stays excluded |
| M5-D8 | Bounded-num + λ gate | Equivalence-rewrite bounded ∀/∃ (`<`, `≤`, `IN count`, `MEM`) to `EVERY`/`EXISTS` over `COUNT_LIST`/the list term, lemmas proved in `refuteTheory`; `has_unexpanded_binder`'s λ clause relaxed to recurse into λ bodies instead of gating on the binder type. Acceptance gate: corpus sweep pinning no regression of previously-passing goals into stuck-evaluation noise; the combinator whitelist is the recorded fallback if the sweep fails. Rejected: whitelist-first (syntactic special-case), static closed-bound expansion only (no dependent bounds) |
| M5-D9 | `path` registration | `path_case` is defined upstream in `src/coalgebras/pathScript.sml` (with `[compute]` equations + TypeBase registration, following the llist/ltree 2019-2023 modernization precedent — investigated: the omission is un-modernized 2002 code, not a design decision); `path` and `lbtree` then join the builtin codatatype table. Rejected: optional `case_const` in the registry, deferral |
| M5-D10 | DB harvest trigger | Lazy, at the MF detection guard: on meeting an unregistered typedef/quotient, harvest that one type from its home theory's DB (shape scan, validated by the existing `register_typedef`/`register_quotient` checks), cache the result (positive and negative) in the session registries, degrade to `Unknown` with the unchanged message only when harvest fails. Rejected: eager ancestry scan, redundant explicit API |
| M5-D11 | Frac / `rat` | Carrier = HOL4's existing `frac` typedef (`int # int`, `0 < SND`) with the ported ersatz operation suite in `refuteTheory`; the normalization-faithfulness argument (all ersatz results funnel through `norm_frac`, so atoms are 1-1 with rationals) written once and pinned by an ExpectNone corpus over true `rat` theorems including equality shapes. Registration flips default-on at end of M5 **iff** that corpus is green, else ships opt-in. Rejected: fresh normalized-pairs type (duplicate carrier), permanent opt-in |
| M5-D12 | Mono `inv`/`O` | Coverage-only: the M4 promotion stays; M5 adds four test layers (calculus-verdict units, scope-fusion end-to-end, ExpectNone soundness corpus, certified-Genuine argument-order cases), writes the curried-adaptation soundness argument as a comment at `relation_mtype` with the JAR 2011 citation, and fixes the stale PLAN/README wording. Rejected: demote-first |

## 3. Minor decisions settled by this plan

### Narrowing

- **Depth semantics** (m5-narrowing D5): the outer loop runs depth
  0..`size` (Isabelle parity, size default 10) for both engines;
  shape construction uses the loop depth uniformly — the PNF
  engine's hard-wired generator depth 100 (an upstream FIXME,
  Quickcheck_Narrowing.thy:155) is **not** reproduced. Deviation
  visible only through `exists`/`all` shape sizes when `size < 100`.
- **`ffun`/`cfun`** (D7): the two finitization datatypes are defined
  once in `refuteTheory` (ordinary datatypes + `eval_ffun`/
  `eval_cfun`, thy:185-198 ports), never per goal; `finitize_functions`
  ports as a HOL-term pass; results display as `combinTheory.UPDATE`
  chains, matching PLAN §3.3. Flag `finite_functions : bool`
  (default true, Isabelle parity). Higher-order domains get `cfun`
  (constant functions only), as upstream.
- **Genuine/potential on the PNF path** (D8): Isabelle's collapse of
  potential→genuine (ML 472, 479) is **not** reproduced; a potential
  flag is carried through the tree (in `Truth`'s `Eval` payload).
  Deviation is downgrade-only relative to Isabelle.
- **Recursion under function types** (D9): no narrowing generator —
  `Inapplicable` naming the offending type (parity, ML 173-189).
- **Numeric/base types** (D10): `num`/`int`/`char`/small words via
  `Refute_Gen.spec_of`'s `GenNum`/`GenEnum`, encoded as flat
  whole-value suspensions (`around_zero` semantics, thy:263-301).
- **Hole display** (D12): holes are reserved `_`-named free
  variables through the M3-D5 naming module — the same marker
  discipline the MF display already uses; markers block EVAL, so an
  accidentally-unground hit degrades to `Potential` for free.
- **PNF normalization**: port of ML 406-422 as a `Ho_Rewrite`
  prenexing pass (`ex_simps`/`all_simps` reversed + `NOT_FORALL_THM`
  family); runs on the already-universally-closed instance.
- **Engine placement**: both engines live in `Refute_Narrow.sml`
  as strict transliterations (Engine 14-63; PNF 44-112, 211-293);
  the `treeOf`-style `f undefined` spine walks are restructured to
  thread a dummy `Narrowing_variable` (m5-narrowing §3.6).
- **Lazy extraction**: a second mode of `Refute_Extract` emitting
  `Susp`-thunked constructor fields, forcing matches, lazy
  structural equality, and `exception Hole` sentinels; plugs into
  the existing `extract_tests_hook` seam (Refute_EvalSML.sml:326-345).
  The in-tree memoizing `Susp` (portableML/poly) is the thunk type.
- **Sentinel protocol**: `exception Hole of int list` (position
  payload) replaces GHC's `ErrorCall`-with-encoded-position;
  Poly/ML's precise exceptions make the re-run-from-scratch loop
  deterministic (m5-narrowing §5.2).

### Smart generators

- **Fuel knob** (D-M5-SG3, amended): the reserved qc `depth` field
  (default 10) becomes the `Enum` fuel budget — closer to Isabelle
  (CPS depth is a dedicated `Quickcheck.depth`, quickcheck ML:355-375)
  than reusing `size`, and it revives a dead field. Deviation: fuel
  is a per-plan constant, not an extra outer 0..depth loop — the
  existing `(card, size)` schedule is unchanged.
- **Mode-inference scope** (D-M5-SG4): first-order positive-only
  modes; negated premises are always side conditions; no polarity
  split (`infer_pos_and_neg_modes` serves only negative compilation,
  core:1450-1453). The five-criterion premise reordering
  (mode_inference.ML:313-349) and Generator-premise insertion
  (:400-423) are ported intact — they are the substance.
  Higher-order-parameter relations degrade to `Guard`.
- **Reordering** (D-M5-SG5): premises reorder during mode selection
  (including the goal-level clause); config escape hatch
  `reorder_premises : bool` (default true) mirroring
  `no_topmost_reordering`.
- **Mutual groups** (D-M5-SG7): supported via the existing SCC
  recovery (`joint_intro_triple_for`,
  Refute_ModelFinder_HOL.sml:1501-1519); cross-group references use
  previously compiled modes or degrade to `Guard`.
- **Failure reporting** (D-M5-SG8): new qc flag `smart_generators :
  bool` (default true); when mode analysis fails for a triggering
  premise, fall back silently to the current Gen+Guard plan and
  record the reason at verbosity ≥ 2. Never an error (Isabelle's
  hard `error` at predicate_compile_quickcheck:260 is not
  reproduced).
- **Payloads** (D-M5-SG9): no `(bool × term list)` protocol; `Enum`
  outputs bind plan variables exactly like `Gen`/`Bind`, and the
  substrates' own reconstruction tables produce the terms.
- **Horn recognizer** (M5-D7 detail): an equation set qualifies iff
  every equation has the shape `p pat₁ … patₙ = rhs` with `rhs` a
  conjunction of atoms (relation/predicate applications, equalities,
  `T`/`F`), patterns constructor-built, and the equation set
  exhaustive per the stored case theorem; conversion to intro
  triples is purely syntactic and cached alongside the intro table.
  Guessing is impossible by construction: a buggy enumerator costs
  completeness only — certification remains the oracle
  (Refute_QC.sml:195-236).
- **Corpus reach probe** (m5-smart-gen OPEN 3): during
  implementation, grep the selftest + distribution corpora for
  goals with `Hol_reln`/Horn premises reachable by `REFUTE_TAC`;
  the result informs the docs' examples and the selftest needle
  set. Task, not a decision.

### Bounded-num / λ gate

- **Pattern set** (frontend 4.c): the five-row table of
  m5-frontend-polish §4.3 — `<`, `≤` (bound `e+1`), `IN count`,
  `MEM` (any element type), each with the ∃ dual. `MEM` is in
  scope. Offset intervals deferred (§1).
- **Lemma home** (4.e): the exact quantifier-form equalities are
  proved in `refuteScript.sml` (from `EVERY_MEM`/`EXISTS_MEM` +
  `MEM_COUNT_LIST`, rich_listScript.sml:3579; `COUNT_LIST_compute`
  :4641 makes them executable) and join the `normal_rewrites` pass
  (Refute_Core.sml:690-696) — our own selftests pin the statement
  shapes instead of depending on upstream forms.
- **Placement**: the rewrite runs in `preprocess_forms` immediately
  after `normalize`, before plan compilation — generation untouched,
  no lockstep obligation, certification still targets `#original`.
  No closedness condition: a stuck `COUNT_LIST e` at test time is
  the existing stuck-`Test`/`Guard` case.
- **λ relaxation detail**: the clause (Refute_Core.sml:754-761)
  changes from "λ over non-enumerable type ⇒ unexpanded binder" to
  recursing into the body; ∀/∃/`select` binders keep their current
  treatment. The anchor `q (∀n:num. n = 0) = Unknown`
  (selftest.sml:9738-9750) must stay green.
- **λ-relaxation sweep outcome (2026-07-21): green.** A fresh full
  `HOLSELFTESTLEVEL=2` run at `7e0ec922a`, compared with a fresh
  pre-TASK_02 run at `f12872816`, showed no previously-passing goal
  newly stuck, noisy, `Unknown`, or slower-to-noise. The
  combinator-whitelist fallback was not needed.

### MF parity items

- **lbtree/path as builtins** (mf-parity 1.5 Q2/Q3): both enter
  `builtin_codatatypes` (Refute_ModelFinder_HOL.sml:1973-1981),
  theory-availability-gated like the existing four. `lbtree` gets
  **no** new TypeBase entry (not required; avoids reclassification
  churn). `path` does (M5-D9, llist precedent) — the
  registration-clash guard order (`is_data_type`, HOL.sml:3069-3072;
  guards :2263, :2401) is re-verified by a dedicated selftest so the
  codatatype builtin wins over free-datatype misclassification.
- **Harvest mechanics** (2.8 Q2-Q4): scan the type's home theory
  plus the abs/rep constants' theories if different; quotients by
  shape (`QUOTIENT R abs rep`, `dest_bare_quotient`,
  HOL.sml:2196-2209) with the `<tyname>_QUOTIENT` name as a fast
  path; typedefs by `<tyop>_TY_DEF` (complete for (ty, P)) + a
  bijections-shape scan validated by `register_typedef`'s existing
  `_TY_DEF` cross-check (HOL.sml:2405-2420) — harvest is
  sound-by-validation. Negative results cached per session to avoid
  rescans.
- **merge_type_vars** (3.5): `mf_config` field `merge_type_vars :
  bool` (default false, Isabelle parity); in sortless HOL4 the
  merge degenerates to "replace every goal tyvar by the
  alphabetically first" (nitpick_hol.ML:2375-2394 port); hooks
  pre-`make_context` per instance (Refute_ModelFinder.sml:300-305)
  and covers the instance's `evals` (parity, nitpick.ML:257, 265).
  Cert-sound as a type instantiation under M4-D1's fake-atom
  rf-instantiation. The "scope limit reached" hint gains the parity
  mention (ModelFinder.sml:819-821).
- **Frac details** (4.5 Q3-Q5): `real` explicitly deferred with a
  README note; model display uses `rat` numerals via `rat_cons`
  `//` (ratScript.sml:279), pinned by goldens; the binary-ints
  blockers (Preproc.sml:109-121 already force unary ints when frac
  constants occur, driver warning ModelFinder.sml:338-344) get
  pinning tests, no code change.
- **inv/O extras** (5.5 Q2/Q3): the curried double-annotation
  argument is written at `relation_mtype`
  (Refute_ModelFinder_Mono.sml:871-889) citing JAR 2011; `Id` stays
  unfolded (no nut builtin — promotion would need machinery M4
  never planned) and is noted in the parity table.

### find_unused_assms / try_refute / config

- **Unknown mapping** (frontend 1.a): deviation from Isabelle —
  `Unknown` and timeout probes count as **not droppable** and are
  reported in a skipped count (upstream counts a 30 s timeout as
  droppable, quickcheck.ML:282-307 — misleading under our stricter
  gate).
- **Probe set** (1.b): QC-only by default
  (`upd_backends (SOME ["exhaustive","random"])`, the
  `Refute.quickcheck` selection); full registry opt-in via the
  passed config. Probes run with `abort_potential` + quiet, parity.
- **Parallelism** (1.c): sequential in M5 (cv-bracket safety).
- **Premise granularity** (1.d): HOL4 implications indexed as
  written (no ∧-splitting); difference documented.
- **Module** (1.e): new `Refute_Unused.sml`, thin facade re-export
  through `Refute` (three functions over `DB.thms`/theory segment/
  single theorem).
- **Algorithm**: exact port of find_unused_assms.ML:48-65 —
  droppable singles first, then the level-wise monotone closure
  grown only from droppable singles, reported as the maximal
  antichain.
- **Quiet** (2.a): `quiet : bool` config field composing with
  `find_unused_assms` and doc examples; implemented as a scoped
  trace-level-0 bracket around the call (printing today is
  global-trace-gated, Refute_Core.sml:919-926, Refute_QC.sml:233-234).
- **`try_refute`** (2.b-2.d): result `(string * outcome) option`
  (backend name + outcome, `try.ML` protocol); forces `sequential`,
  a fixed seed, and `NoExpectation`; whole-call budget via an outer
  `Timeout.apply` around `refute_problem` (deadline threading into
  backends recorded as the Nitpick-style refinement). Weights
  already try-parity (20/30/50; ordering Refute_Core.sml:1055-1059)
  — narrowing slots in at 40.
- **Reserved knobs stay reserved**: `use_subtype` (subtype-lifting
  refinement) and `allow_function_inversion` (function-inversion
  slice of the excluded flattening scope) remain consumer-less;
  `show_config` annotates them "reserved"; documented in the
  chapter. `depth` becomes live (Enum fuel).

### Documentation

- Static transcripts, HolSmt-style — no executed `repl` blocks
  (polyscripter heap story for the Refute heap is unverified;
  revisit later) (frontend 3.a).
- Chapter nested under `libraries`: new `Manual/Description/Refute.smd`
  + one indented `chapters.txt` line + one `\input{Refute}` block in
  `libraries.smd` (:2773-2781 precedent); wildcard pickup is
  automatic (Manual/Description/Holmakefile:48) (3.c).
- Help docs: `help/Docfiles/Refute.<entry>.smd` — umbrella
  `Refute.config` entry + individual entries for the public entry
  points (`refute`, `refute_goal`, `REFUTE_TAC`, `quickcheck`,
  `nitpick`, `try_refute`, `find_unused_assms`) and the `register_*`
  family (3.b). Gates: polyscripter parse, AliasGen, smdpp
  check-html/refs.

## 4. Narrowing (Refute_Narrow + seams)

### 4.1 Seam changes (M5-D1)

`Refute_Eval.sig`:

```sml
datatype quant = Forall | Exists
datatype qc_problem =
    Plans of plan list
  | Pnf of {prefix : (quant * term) list, body : term}
datatype strategy = Exhaustive | Random of {seed : IntInf.int}
                  | Narrowing
type substrate =
  { name : string, priority : int,
    compile : Refute_Core.config -> strategy -> qc_problem ->
      compile_result }
```

All existing call sites wrap their plan lists in `Plans`
(mechanical). Compute/cv match `Pnf _ => Inapplicable ["narrowing
requires the native substrate"]`. `strategy_run`'s scheduling loop
(sizes, chunking, `record_candidate`, Refute_QC.sml:334-464) is
reused with size ↦ depth; the narrowing backend registers like
`exhaustive_backend`/`random_backend` (Refute_QC.sml:466-481) at
weight 40, with a certainty ceiling (per-backend ceilings are the
M4 mechanism any new backend must feed —
m5-implementation-state §2.4).

The smart-quantifier compiler is bypassed for narrowing (parity:
Isabelle compiles the raw prenexed goal, m5-narrowing §4.2): the
narrowing path builds `Pnf` directly from the instance via the
prenexing pass (§3 above).

### 4.2 Engine port map

Component inventory (m5-narrowing §5.5, all strict-safe
transliterations):

1. Shape/term types: `narrowing_type` (sum-of-products to depth d,
   computed from `Refute_Gen.spec_of` constructor lists — no
   logical class instances; generation is meta-level),
   `narrowing_term` with positions, `refine`/`refineList`/`new`
   (Engine 14-23).
2. Plain driver: `ref`/`refute` DFS (Engine 58-63) over the
   compiled test; per-hit genuine-only retry at the next depth
   (ML 300-308 semantics).
3. PNF driver: `Tree`/`find`/`update`/`refine_tree`/`refute`
   (PNF 44-112) + extraction `termlist_of`/`alltermlist_of`/
   `exampleOf` (PNF 211-264), with the potential flag threaded
   through `Truth` (deviation, §3).
4. `partial_term_of`-style reconstruction to HOL terms with holes ↦
   reserved `_` variables (native substrate reconstruction tables
   extended with a hole case).
5. `ffun`/`cfun` + `finitize_functions` + `eval_finite_functions`
   (ML 352-401) as a HOL-term pass; results to `UPDATE` chains.
6. Lazy extraction mode (§3; m5-narrowing §5.1) with `exception
   Hole` sentinels; compiled via the existing `PolyML.compiler`
   install (Refute_EvalSML.sml:245-289) and deadline machinery
   (:300-330).

### 4.3 Certification (M5-D3/D4)

`Refute_Cert` grows two entry points:

- `ground_and_certify`: instantiate each hole with its minimal
  completion (the `total` primitive, Engine 27-29 — dead upstream,
  live here), then the existing EVAL certification. Failure ⇒
  `Potential ["partial counterexample; grounding uncertifiable"]`.
- `certify_case_tree`: replay the PNF refinement tree as a proof of
  `⊢ ¬instance`. For each existential node over variable `y` of
  type τ refined to depth k: case-split via τ's nchotomy (TypeBase),
  recursing into subtrees; leaves close by EVAL. The depth bound is
  discharged by the same finite-enumeration lemmas the bounded-num
  work proves (§3 — `EVERY`/`COUNT_LIST` shapes), since a
  depth-k-complete refinement of a finitely-branching type is a
  finite enumeration. Universal nodes contribute witness
  instantiations (`EXISTS`-chain), existential nodes contribute
  case splits. Output is an ordinary theorem — no oracle. Failure
  at any step ⇒ `Potential` with the reason.

`certify := false` (M5-D4) short-circuits both paths for all QC
strategies: candidates skip `Refute_Cert.certify` in
`record_candidate` and are labeled `Genuine` with `cert = NONE`;
the report formatter marks them "uncertified" (MF convention —
theorem absence lives in the `cert` field, not the label).

### 4.4 Options

`allow_existentials : bool` (true), `finite_functions : bool`
(true), `certify : bool` (true) in qc_config; narrowing depth =
`size` (§3). Backend name `"narrowing"`, weight 40, active by
default (M5-D5).

## 5. Smart generators

### 5.1 Pipeline

Inside `compile_plan`'s assumption loop (Refute_QC.sml:74-131),
a premise triggers smart compilation when its head constant is
(a) fixpoint-registered (`fixpoint_group_of_const`, intro table
Refute_ModelFinder_HOL.sml:1160-1224) or (b) Horn-recognized
(§3). Then:

1. **Mode inference** over the SCC's intro triples: decreasing
   fixpoint over candidate modes (mode_inference.ML:470-546 shape),
   per-clause check (:373-426), five-criterion reordering
   (:313-349), Generator-premise insertion for missing variables
   (:400-423). First-order positive-only (§3).
2. **Compilation** per needed (relation, mode): a depth-fueled
   enumerator program in an internal CPS form mirroring
   `pos_bound_cps` (Quickcheck_Exhaustive.thy:674-690; clause =
   `single inp >>= case-match >>= premise-chain`, unioned —
   core:707-784, 959-1021 shape). Solution order is fixed at plan
   time (clause order + chosen premise order) — the three-substrate
   lockstep-determinism law holds by construction.
3. **Plan emission**: `Enum of {rel : term, mode : mode, ins : term
   list, outs : term list, cont : plan}` replaces the
   `default ()` Gen+Guard fallback (:80-81) for the affected
   premises; all-input modes stay plain `Guard`s; non-triggering
   premises unchanged. `optimise_equality`'s `Bind` (:83-98) and
   `Split` (:100-117) are subsumed for the affected prefix (they
   are the degenerate functional-mode cases).
4. **Substrate compilation** of `Enum`: NativeSML emits the
   recursive CPS function directly; Compute defines the fueled HOL
   function (fuel ⇒ structurally terminating) and EVALs it; cv
   `cv_auto_trans`'s the same function inside the snapshot/revert
   bracket (per-call definitions are already the cv substrate's
   covered pattern — the no-spurious-definitions invariant applies
   in full).

Counterexample flow unchanged: `Enum` binds plan variables; env
candidates go through `record_candidate` → certification — a buggy
enumerator costs completeness, never soundness (strictly better
than Isabelle's cheat-asserted generator equations, core:1207-1210).

### 5.2 Module

New `Refute_SmartGen.sml`: Horn recognizer + intro conversion, mode
datatype + inference, enumerator compilation to the internal CPS
form, per-(relation, mode) session cache. `Refute_QC.compile_plan`
consults it; the three substrates gain the `Enum` case.

## 6. Bounded-num quantifiers + λ gate

Per M5-D8 and §3: rewrite pass in `preprocess_forms` (after
`normalize`, Refute_Core.sml:872-874 slot), lemmas in
`refuteScript.sml`, recognizers via `numSyntax.dest_less/dest_leq`,
`pred_setSyntax.dest_in`/`dest_count`, `listSyntax.dest_mem`; λ
clause relaxed; anchors kept. The dominant idiom
`∀i. i < LENGTH l ⇒ P (EL i l)` (dependent bound) becomes testable —
the bound EVALs per candidate. Acceptance: the corpus sweep gate
(§12).

## 7. Deferred MF parity

### 7.1 lbtree / path

Upstream: `path_case` in pathScript.sml (definition via the rep
pair + two equations from constructor distinctness
stopped_at/pcons, pathScript.sml:55-88; `[compute]` equations;
TypeBase registration following llist commits 2c8f26411/c7ac62ae2/
64ee5d998). HolRefute: two `builtin_codatatypes` rows
(`lbtree`: `lbtree_case`, `Lf`/`Nd`, lbtreeScript.sml:162-164, 259;
`path`: `path_case`, `stopped_at`/`pcons`). Bisim axioms are
generated (HOL.sml:4012-4066) — no new theorems needed. Selftest:
clone the four llist layers (registration rejections, bisim
goldens, ExpectNone soundness corpus, solver-gated acceptance —
selftest.sml:416-519, 2444-2516, 11382-11400, 14117 patterns).

### 7.2 DB harvest

Per M5-D10 and §3. New `harvest_typedef`/`harvest_quotient` in
`Refute_ModelFinder_HOL`, called from the two driver guard sites
that currently degrade to Unknown; results registered through the
normal `register_*` calls (validation included). Test targets
(m5-mf-parity §2.7): typedefs `frac`/`hreal`/`fmap`(+`metric`),
quotients `rat`/`real`/`hrat`/`finite_set`; negative controls
`num`/`sum`/`llist` (must keep their existing classifications).

### 7.3 merge_type_vars

Per §3. Port of nitpick_hol.ML:2375-2394 at the
Refute_ModelFinder.sml:300-305 hook.

### 7.4 Frac / rat

Per M5-D11. Work items against the stub inventory
(m5-mf-parity §4.2, m5-implementation-state §3.4):

1. `refuteScript.sml` part 5: the ersatz operation suite over
   `frac` (ports of Nitpick.thy:122-194 — `norm_frac`, `frac`,
   `plus_frac`, `times_frac`, `uminus_frac`, `number_of_frac`,
   `inverse_frac`, `less_frac`, `less_eq_frac`, `of_frac`, plus
   `nat_gcd`/`nat_lcm`), all normalizing by construction.
2. `register_frac_type` + the `frac_registry` store (skeleton
   exists, never assigned) + ersatz-table merge
   (nitpick_hol.ML:606-617, 1955-1957, 1740-1745 ports); built-in
   registration list for `rat` (Rat.thy:1140-1154 analog over
   ratTheory's operations).
3. Nut producers for the frac Csts; the four raising Kodkod `to_r`
   cases (Refute_ModelFinder_Kodkod.sml:2261-2270) — the gcd/lcm/
   norm_frac tabulation machinery already exists (:387-446).
4. Model postprocessor: Frac atoms → `rat` numerals via `//`
   (§3); the **term-postprocessor registry** (PLAN §3.4, ML-level
   session-only) is created here — it does not exist at the tip.
5. The normalization-faithfulness note + ExpectNone rat corpus;
   default-on flip gated on green (M5-D11).

### 7.5 inv / O coverage

Per M5-D12 and §3: four test layers + the soundness comment + text
fixes. No production code change.

## 8. Front-end

- `Refute_Unused.sml` (§3 algorithm/interface), re-exported.
- `Refute.try_refute` (§3 protocol).
- `certify`/`quiet` config fields; `show_config` updates.
- Stale README/PLAN text refresh (§1).

## 9. Config surface changes

| Field | Sub-record | Default | Consumer |
|---|---|---|---|
| `certify` | qc | true | `record_candidate` cert gate (M5-D4) |
| `smart_generators` | qc | true | `compile_plan` trigger (D-M5-SG8) |
| `reorder_premises` | qc | true | mode inference (D-M5-SG5) |
| `allow_existentials` | qc | true | PNF-vs-plain selection (M5-D2) |
| `finite_functions` | qc | true | narrowing function finitization |
| `quiet` | common | false | scoped trace bracket (§3) |
| `merge_type_vars` | mf | false | pre-`make_context` hook (§7.3) |
| `depth` | qc | 10 | **becomes live**: Enum fuel (§3) |

`use_subtype`, `allow_function_inversion`: reserved, annotated (§3).
Backend registry gains `"narrowing"` (weight 40, default-active).

## 10. Deliverable file map

New:
- `src/HolRefute/Refute_Narrow.sml` — both engines, PNF
  normalization, shape derivation, backend registration.
- `src/HolRefute/Refute_SmartGen.sml` — Horn recognizer, mode
  inference, enumerator compilation, cache.
- `src/HolRefute/Refute_Unused.sml` — find_unused_assms analog.
- `Manual/Description/Refute.smd` + `help/Docfiles/Refute.*.smd`.

Modified:
- `src/coalgebras/pathScript.sml` — `path_case` + TypeBase (M5-D9).
- `src/HolRefute/Refute_Eval.sig`/`.sml` — `qc_problem`,
  `Narrowing`, `Enum`.
- `src/HolRefute/Refute_Eval{Compute,Cv,SML}.sml` — problem
  dispatch, `Enum` compilation, lazy-mode hook (SML).
- `src/HolRefute/Refute_Extract.sml` — lazy extraction mode.
- `src/HolRefute/Refute_QC.sml` — trigger integration, narrowing
  schedule reuse, certify gate.
- `src/HolRefute/Refute_Gen.sml` — shape derivation helpers.
- `src/HolRefute/Refute_Core.sml` — bounded-num rewrites, λ clause,
  `certify`/`quiet` fields, config printing.
- `src/HolRefute/Refute_Cert.sml` — `ground_and_certify`,
  `certify_case_tree`.
- `src/HolRefute/Refute.sig`/`.sml` — `try_refute`,
  `find_unused_assms`, `register_frac_type`, new config updaters.
- `src/HolRefute/Refute_ModelFinder_HOL.sml` — builtin rows,
  harvest, frac registry/ersatz merge.
- `src/HolRefute/Refute_ModelFinder.sml` — merge_type_vars hook,
  hint text.
- `src/HolRefute/Refute_ModelFinder_{Nut,Kodkod,Model}.sml` — frac
  producers/cases/postprocessor + registry.
- `src/HolRefute/Refute_ModelFinder_Mono.sml` — soundness comment
  only.
- `src/HolRefute/refuteScript.sml` — part 5: `ffun`/`cfun`,
  bounded-quantifier lemmas, frac ersatz suite.
- `src/HolRefute/selftest.sml`, `theory_tests/*`, `Holmakefile`
  (new `.uo` stanzas), `README`.
- `.agent-files/PLAN.md` §4 M5 bullet + §1.5 (this session);
  `Manual/Description/chapters.txt`, `libraries.smd`.

## 11. Testing

### 11.1 Narrowing

- Engine unit tests (JVM-free, always run): refinement/position
  algebra, three-valued connective tables (the `U∧X=X`/`U∨X=U`
  asymmetry pinned), tree update/refine goldens, `total` grounding.
- Ported needle set from Isabelle's narrowing examples: universal
  hits (partial values displayed with `_`), existential hits
  (case-tree display + replay-certified `cert`), `ffun`/`cfun`
  function counterexamples as `UPDATE` chains, recursion-under-
  function-type `Inapplicable`.
- Certification: under the default `certify = true`, every Genuine
  narrowing result carries `cert` (universal *and* existential);
  `certify := false` produces Genuine with `cert = NONE` and an
  "uncertified" report marker, still race-decisive — the
  QC-Genuine⇒cert invariant pin is explicitly conditional on the
  flag (`expect` machinery per M3-D6).
- Deviation pins: PNF potential-flag propagation (a stuck-eval
  existential hit is `Potential`, not genuine); no depth-100
  constant.

### 11.2 Smart generators

- Mode-inference units: mode assignment on a zoo of Hol_reln
  relations (linear, mutual, generator-insertion cases,
  HO-parameter degradation to Guard), reordering criteria.
- Horn recognizer units: `ALL_DISTINCT`/`SORTED`-class acceptance,
  non-Horn rejection (guards fall back).
- End-to-end: goals with relation premises where generate-then-test
  at the same size budget finds nothing but Enum does (the smart
  payoff pinned); three-way substrate conformance on Enum plans
  (M5-D6 gate); `theory_tests` hygiene regression: an Enum-bearing
  goal through cv leaves zero export footprint.

### 11.3 Bounded-num / λ gate

Per m5-frontend-polish §4.4: the M1-D3 anchors stay; new Genuine
pins for each pattern row incl. the dependent-bound idiom; a true
bounded statement under `ExpectNone`; preprocess unit tests
(`qc_gate = NONE` + exact rewritten `#goal`); **the sweep gate**:
the full level-2 selftest corpus re-run must show no
previously-passing goal newly stuck/noisy (whitelist fallback
triggers only if this fails).

### 11.4 MF parity

- lbtree/path: the four llist-pattern layers each (§7.1) +
  guard-order test for path's new TypeBase visibility.
- Harvest: positive targets and negative controls (§7.2), cache
  behavior (second goal over the same type does not rescan),
  Unknown message unchanged on miss.
- merge_type_vars: fused-scope end-to-end case + evals coverage +
  cert-side rf-instantiation compatibility.
- Frac: serializer/tabulation goldens, reconstruction goldens
  (`//` display), the ExpectNone rat soundness corpus (equality
  shapes included) — **gates the default-on flip**; binary-ints
  blocker pins.
- inv/O: the four layers (M5-D12).

### 11.5 Front-end and docs

- find_unused_assms on a fixture theory with known-droppable and
  known-needed assumptions + skipped-count reporting.
- try_refute: quiet (no output), deterministic across two runs,
  result protocol, whole-call budget honored.
- Docs build: polyscripter/AliasGen/smdpp gates green.

Every milestone-standard gate: selftest at `HOLSELFTESTLEVEL=2`,
`tools/h4pedant` clean,
`bin/build -t --seq=tools/sequences/upto-parallel` green.

## 12. Implementation order (bisectable, single PR)

1. **Bounded-num + λ gate** (independent; unlocks test idioms the
   later corpora use; sweep gate early).
2. **Front-end small items**: `certify`/`quiet` fields, `try_refute`,
   `Refute_Unused` (independent of 1).
3. **Seam widening**: `qc_problem` + mechanical `Plans` wrapping
   (all tests still green — pure refactor step).
4. **Smart generators**: `Refute_SmartGen`, `Enum`, three substrate
   cases, conformance + hygiene gates.
5. **Narrowing**: lazy extraction mode → engines → backend →
   replay certification → corpus.
6. **MF parity**: `path_case` upstream + registrations → harvest →
   merge_type_vars → Frac/rat (ExpectNone corpus last, decides the
   default) → inv/O coverage.
7. **Docs + text refresh** (README, PLAN §4, chapter, help docs).

Steps 1/2, 4, 5, 6 are mutually independent after 3; the order
above front-loads the highest-risk sweep gate (1) and keeps the
pure-refactor step (3) isolated for bisection.

## 13. Acceptance criteria (M5 exit)

1. Narrowing: ported needle set green; every Genuine carries
   `cert` (existential included); deviation pins green; backend
   races at weight 40 by default.
2. Smart generators: three-way conformance on Enum plans; hygiene
   regression green; the smart-payoff pin green; corpus reach probe
   recorded in the docs.
3. Bounded-num: all pattern rows pinned; sweep gate green (or
   whitelist fallback consciously landed and recorded).
4. MF parity: lbtree/path registered with llist-layer coverage;
   harvest targets + negative controls green; merge_type_vars
   end-to-end; rat ExpectNone corpus decides default-on (either
   outcome recorded in PLAN); inv/O four layers green.
5. find_unused_assms + try_refute tests green; docs build green.
6. Standard gates: level-2 selftest, h4pedant,
   upto-parallel build; `theory_tests` export-cleanliness
   (§0.1 hygiene invariant) green including the new cv enumerator
   coverage.
7. Stale-text corrections landed (PLAN §4 M5 bullet, README
   deferral list).

## 14. Risks and mitigations

- **PNF engine + replay certification complexity** (the two hardest
  new pieces, now both in scope): the replay prover's failure path
  is always `Potential` — soundness is never at risk, only the
  strength of the label; engines are strict transliterations of
  ~300 lines of Haskell with the thesis as executable spec; the
  ported needle set is the regression harness. If replay
  certification slips, the shippable fallback is exactly M5-D3's
  rejected-alternative (Potential-only existentials) — a documented
  cut line, not a redesign.
- **λ-relaxation noise**: the sweep gate catches it before merge;
  the combinator whitelist is the recorded fallback (M5-D8).
- **cv enumerator latency**: fueled functions are small and
  goal-local; `Auto` priorities unchanged (native preferred); the
  conformance suite runs at level 2 where wall time is budgeted.
- **Harvest false positives**: impossible by construction —
  candidates are validated by the existing registration checks;
  failures degrade to the unchanged Unknown path.
- **Frac unsoundness**: the ExpectNone corpus gates the default-on
  flip; until green, registration is opt-in and the encoding is
  exercised only deliberately.
- **Upstream pathScript change**: small and additive; dependent
  rebuild covered by the standard upto-parallel gate; TypeBase
  visibility interaction pinned by the guard-order test.
- **Scope volume** (six independent tracks): tracks 1/2/4/5/6 are
  independent after the seam step; any single track can slip to a
  follow-up without destabilizing the others — the file map and
  test suites are per-track.
