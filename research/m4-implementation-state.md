# M3 implementation state — ground truth for M4 (Nitpick depth) planning

Date: 2026-07-19.

**Method.** Full reads of `Refute_Core.sml`, `Refute_ModelFinder.sml`,
`Refute_ModelFinder_HOL.sml`, `Refute_ModelFinder_Scope.sml`,
`Refute_ModelFinder_Preproc.sml`, `Refute_ModelFinder_Model.sml`,
`Refute_ModelFinder_Util.sml`, `Refute_Cert.sml`, `Refute.sig`,
`Refute.sml`, `refuteScript.sml`, `refuteTableZooScript.sml`,
`Holmakefile`, `theory_tests/*`, `README`; targeted reads (signature +
all M4-relevant regions, located by exhaustive `M4`/stub greps) of
`Refute_Forl.sml`, `Refute_ForlSat.sml`, `Refute_ModelFinder_Nut.sml`,
`Refute_ModelFinder_Kodkod.sml`, `Refute_ModelFinder_Peephole.sml`,
`Refute_ModelFinder_Rep.sml`, `selftest.sml`; plus
`holrefute-selftest.log`.  Working tree is **clean** at commit
`5cdf70e2f` ("Document HolRefute Kodkodi setup") — M3 complete.  All
line numbers read directly from this tree.  Consumer claims ("zero M3
consumers") are grep-verified, including record-pattern destructuring
uses.  Supersedes `m3-integration-state.md` (the M2-tip baseline) for
M4 purposes.

All paths relative to `/home/lukasz/dev/HOL/worktrees/nitpick/`;
unqualified files live in `src/HolRefute/`.

M4 scope being planned against (PLAN.md:659-668, PLAN_M3.md:92-97):
monotonicity calculus, specialization, boxing/uncurrying, binary ints
(`bits`), inductive predicates (wf/unroll/star), codatatypes +
bisimulation, quotients, `need`/`whack`, incremental multi-model
(`max_potential`/`max_genuine` > 1), typedef support beyond TypeBase.

---

## Contents

1. [M4 stub inventory](#1-m4-stub-inventory)
2. [Registry shapes in Refute_ModelFinder_HOL](#2-registry-shapes)
3. [Deviations from PLAN_M3](#3-deviations-from-plan_m3)
4. [The mono partition as implemented](#4-mono-partition)
5. [Preprocessing as implemented](#5-preprocessing)
6. [The driver as implemented](#6-driver)
7. [Config record](#7-config-record)
8. [Test infrastructure](#8-test-infrastructure)
9. [refuteScript.sml part 3](#9-refutescriptsml-part-3)
10. [Build wiring and other load-bearing facts](#10-other-load-bearing-facts)

---

## 1. M4 stub inventory

Every site that raises, clamps, hard-wires, or dead-branches an M4
feature.  Grouped by module.

### 1.1 Config guards — the single choke point

`Refute_Core.m4_error field` raises
`HOL_ERR {origin_structure="Refute_Core", origin_function=
"validate_mf_config", message = field ^ ": not implemented until M4"}`
(Refute_Core.sml:500-502).  `validate_mf_config` (:504-530) checks,
against `default_mf_config`:

| field | guard | line |
|---|---|---|
| `specialize` | must equal default (`false`) | :507-508 |
| `box` | must equal default (`[(NONE, SOME false)]`) | :509 |
| `binary_ints` | must equal default (`SOME false`) | :510-511 |
| `bits` | must equal default (`[0]`) | :512 |
| `star_linear_preds` | must equal default (`false`) | :513-514 |
| `iter` | must be exactly `[(NONE, [0])]` | :515-517 |
| `bisim_depth` | must equal default (`[~1]`) | :518-519 |
| `finitize` | must equal default (`[]`) | :520-521 |
| `whack` | must be `[]` | :522 |
| `need` | must be `NONE` | :523 |
| `max_potential` | `> 1` raises | :524-525 |
| `max_genuine` | `> 1` raises | :526-527 |

Enforcement path: `upd_mf value = map_mf (fn _ => validate_mf_config
value)` (:629) and `update_mf update = map_mf (validate_mf_config o
change_mf update)` (:631) — **every** per-field mf updater
(`upd_card` … `upd_need`, :633-666) goes through validation, so a
config carrying a non-default M4 value cannot be constructed through
the public API at all (the raise happens at update time, not at run
time).  M4 unlocks a field by deleting its clause from
`validate_mf_config`; the selftest pins the guard for exactly three
representatives — `specialize`, `max_potential`, `max_genuine`
(`m4_guard_is_pinned`, selftest.sml:3923-3938) — so unlocking those
three also edits that list, while the other nine guards have no test
pin.

### 1.2 Driver (`Refute_ModelFinder.sml`)

- **Inductive predicates refused**: `inductive_predicate`
  (:106-114) scans the instance's `#original` for any constant with an
  entry in `IndDefLib.rule_induction_map ()` (keyed via
  `KNametab.lookup` on `MFH.const_key`); `inductive_reason` (:116-119)
  produces `"inductive predicate <c>: unsupported until M4"`.  Checked
  per instance in `run`'s `search` loop (:663-664) *before*
  `run_instance` — a goal touching an inductive predicate never enters
  the MF pipeline; the reason is accumulated and `all_none` is set
  false.  **M4 insertion point** for wf-check/unroll/star: replace this
  refusal with translation support (the coinductive analog would gate
  on the codatatype/coinductive registries, which don't exist as
  predicate registries — see §2).
- **Multi-model clamps**: `original_max_potential = if genuine_only
  then 0 else Int.min (1, Int.max (0, #max_potential mf))` and
  `original_max_genuine = Int.min (1, Int.max (0, #max_genuine mf))`
  (:291-295).  `solve_any_problem` computes `max_solutions =
  Int.min (1, max_potential + max_genuine)` (:359) — the second
  hard clamp.  Everything downstream is already multi-model-shaped:
  `take_at_most max_potential liberal` (:393-395), `take_at_most
  max_genuine conservative` (:445-447), the state tuple
  `(found_really_genuine, max_potential, max_genuine, donno)`
  threaded through `solve_any_problem`/`run_batch`/`run_batches`
  (:352-551), and `Refute_Forl.solve_any_problem` already emits
  `-solve-all` when `max_solutions > 1` (Refute_Forl.sml:1464,
  1487-1488).  M4's incremental path = removing the two `Int.min (1,
  …)` clamps (:293, 295, 359) plus the config guards (§1.1).
- **`unique_scope` shortcut**: when every `#card` row is a singleton,
  all types are treated as mono and the partition is skipped
  (:261-265) — Isabelle parity; the mono calculus only matters on
  multi-candidate card rows.
- **`deep_data_types`**: `unit` or selector-reached datatypes only
  (:152-163) — codatatypes would flow through the same function once
  the registry is populated (`MFH.is_data_type` already includes
  registered codatatypes, §2).

### 1.3 Scope (`Refute_ModelFinder_Scope.sml`)

- **Mono calculus stub**: `fun is_type_actually_monotonic _ = false`
  (:580-582), comment: "M3 has no monotonicity calculus.  Returning
  false is exactly Isabelle's timeout path at nitpick.ML:363 and is
  always sound."  Full seam in §4.
- **bits/bisim hard-wired**: `scope_from_descriptor` builds every
  scope with `bits = 0, bisim_depth = ~1` (:501-503).  The `scope`
  record carries both fields (:32-38) and
  `Refute_ModelFinder_Kodkod.assemble_problem_once` already branches
  on `bits` (`int_bounds = if bits = 0 then sequential_int_bounds …
  else pow_of_two_int_bounds bits main_j0`,
  Refute_ModelFinder_Kodkod.sml:2863-2865; universe minimum
  `main_j0 + bits + 1` at :2839-2841) — binary ints reconnect by
  making the scope enumerator produce `bits > 0` scopes.
- **`co` field is live but always false**: `data_type_spec.co` is set
  from `MFH.is_codatatype ty` (:459) inside
  `data_type_spec_from_scope_descriptor`, and `add_constr_spec` takes
  `acyclic = not co` (:486); with the codatatype registry empty
  (§2), `co = false` everywhere.
- **`pseudo_frees` deliberately absent** (comment :52-53).
- **Facto pairs**: `complete`/`concrete` are `bool * bool`
  (:25-26) with both components computed identically in M3
  (`pair_from_fun` over card-exactness, :466-477, including the two
  ported upstream FIXMEs at :470-472 and :506-507); the `finitize`
  machinery slots in via the `facto` boolean of
  `is_complete_type`/`is_concrete_type`/`is_exact_type` (:95-132).
- **Card-row repair bug-for-bug**:
  `repair_cards_assigns_wrt_boxing_etc` scans only `mono_types`
  (FIXME comment :506-507, ported per PLAN_M3 decision 27).

### 1.4 Preprocessing (`Refute_ModelFinder_Preproc.sml`)

- **`do_middle` = identity**: the only marker is the comment inside
  `preprocess_formulas`: "specialize=false, box=false, and
  binary_ints=false make the M3 do_middle pass exactly the identity"
  (:1353-1354).  There is **no** identity function to replace — M4
  inserts specialize/binarize/box as new passes between
  `axioms_for_term` (:1350-1352) and the two `do_tail` maps
  (:1355-1358).  Full pipeline in §5.
- **Axiom-side skolem depth `~1`** with the ported FIXME (:1192-1196).
- `mf_context.specialize`, `.binary_ints`, `.star_linear_preds`,
  `.needs`, `.boxes` are populated by `make_context` but have **zero
  consumers anywhere in M3** (grep-verified over projections and
  destructuring patterns) — pure M4 hooks (§2.2).

### 1.5 Kodkod translation (`Refute_ModelFinder_Kodkod.sml`)

- **`m4_translation location`** raises `MFU.NOT_SUPPORTED (location ^
  ": unreachable in M3 by the closure proof in m3-kodkod-translation
  section 6 / PLAN_M3 section 9")` (:1753-1756).  Call sites (all in
  `to_r` of `kodkod_formula_from_nut`):
  word `Num` (:2044-2047), word `Suc` (:2055-2059), word
  `Add`/`Subtract`/`Multiply`/`Divide` (:2062-2091), `Gcd` (:2093-2095),
  `Lcm` (:2096), `Fracs` (:2097-2098), `NormFrac` (:2099-2100), word
  `NatToInt` (:2102-2107), word `IntToNat` (:2126-2131), word `Less`
  (:2314-2320).  ("word" here = Nitpick's M4 binary-int datatype, not
  HOL4 words — comments at each site say so.)
- **`need` machinery ported, hard-wired empty**: `type need_values =
  (hol_type * (nut * int) list option) list` (:18-19 sig, :122);
  threaded through `bound_for_sel_rel` (:553-…), `sel_axioms_*`,
  `uniqueness_axioms_*`, `partition_axioms_*` (:1197-1327);
  `empty_need_values data_types = map (fn spec => (#typ spec, SOME []))`
  (:1329-1330); both production call sites use it —
  `declarative_axioms_for_data_types` (:1332-1338, with the PLAN_M3
  decision-31 comment) and `assemble_problem_once` (:2836-2838).  M4
  reinstates `need` by computing real need_values from `#needs` of the
  context and passing them at those two sites.
- **Codata dead branches**: `is_data_type_acyclic` requires
  `{co = false, deep = true}` (:491-493); `nfa_entry_for_data_type`
  returns `NONE` for `{co = true, ...}` (:850-851) — acyclicity NFA
  skips codatatypes by construction.  There is **no SUB/bisimilarity
  axiom generator anywhere** — M4 adds it (the M3 code has no
  `bisim` axiom emission; grep for `bisim` in this file matches only
  the `scope` record field threading).
- Dead upstream code `to_set_bool_op`/`kk_vect_set_bool_op` omitted
  with comment (:2889-2890).

### 1.6 Peephole (`Refute_ModelFinder_Peephole.sml`)

Reserved relation indices retained "for index/API stability", each
with a comment citing m3-kodkod-translation §6 / PLAN_M3 §9:
`unsigned_bit_word_sel_rel = (2, ~2)`, `signed_bit_word_sel_rel =
(2, ~3)` (:122-127), frac rels `gcd_rel = (3, ~11)`, `lcm_rel =
(3, ~12)`, `norm_frac_rel = (4, ~1)` (:139-144); bits-mode helper
`is_twos_complement_representable` (:162-166).  Live neighbours the
M4 code will share: `suc_rel = (2, ~4)`, `suc_rels_base = ~5` ("must
be the last of the binary series", :128-129), nat/int arith rels
(:130-138), `atom_for_int`/`int_for_atom`/`min/max_int_for_card`
(:150-160), `max_squeeze_card = 49` (:168).

### 1.7 Nut (`Refute_ModelFinder_Nut.sml`)

- The IR already contains every M4 constructor: `cst` includes
  `Gcd | Lcm | Fracs | NormFrac | NatToInt | IntToNat` (:20-23),
  `op1` includes `Converse | Closure` (:25-27), `op2` includes
  `Composition` (:29-31).  **`nut_from_term` never produces
  `Converse`/`Closure`/`Composition`** (grep: no production site) —
  relation constants (`relation$TC` etc.) are ordinary constants in
  M3 (PLAN_M3 minor decision 26); M4 keys them off `relationTheory`.
  The Kodkod-side `Closure` translation nevertheless exists and is
  golden-tested directly (`mf_kodkod_closure_golden`,
  selftest.sml:2596).
- `choose_reps` M4-dead branches, each commented with the closure
  proof: abs/rep-function and bisimulation branches absent from
  `choose_rep_for_const` (:788-792), word-selector branch absent from
  `choose_rep_for_selector` (:824-827), word/bit numerals in
  `choose_reps_in_nut` `Cst (Num …)` (:1041-1045), frac reps
  (:1060-1078), `Gcd`/`Lcm` rep rows retained "for M4 API stability"
  (:1085-1089), fixed bit-word selector IDs not used in renaming
  (:1490-1494).

### 1.8 ForlSat (`Refute_ForlSat.sml`)

`fun smart_sat_solver_name _ = "SAT4J"` (:155) — Isabelle's dynamic
smart selection is collapsed to the constant portable default; the
`incremental` bool argument is ignored.  The solver `static_list`
(:28-61) and per-artifact JNI gating
(`jni_library_exists`, :87-…; `MiniSat_JNI` requires `libminisat`,
etc., :56-61) are complete.  If M4's incremental multi-model wants
Isabelle's real smart choice (incremental ⇒ prefer an
`Incremental`-mode solver), this one-liner is the site.

### 1.9 `falsify` / find-model surface

`#falsify mf` (default `true`) is live in three places: the driver's
negation (`negated = if #falsify mf then mk_imp (original, F) else
original`, Refute_ModelFinder.sml:245-247), the certification
eligibility (`executable = … andalso #falsify mf`, :274-275), and
formatter wording ("model" vs "counterexample",
Refute_Core.sml:1152-1155 and :1188-1191).  No `find_model` entry
point exists (per PLAN_M3 minor decision 5 — undocumented until
wanted).

### 1.10 `whack` is more implemented than its guard suggests

`unfold_defs_in_term` already consumes `whacks`: a whacked subterm or
constant becomes `unknown_value` (Refute_ModelFinder_HOL.sml:1600,
1618, 1708-1710).  The only thing making `whack` an M4 feature is the
config guard (Refute_Core.sml:522).  M4 mainly needs tests, not
implementation, here.  (`need`, by contrast, needs the real
need-value computation, §1.5.)

### 1.11 `format`, `tac_timeout` — reserved despite being "M3-live"

`#format mf` has **no functional consumer** (grep: only `show_config`
Refute_Core.sml:997 and the updater-locality test) — the `format`
model-output transformation is unimplemented.  `#tac_timeout mf` is
copied into `mf_context.tac_timeout` (Refute_ModelFinder_HOL.sml:1772)
which has zero consumers — reserved for M4's wf termination tactic,
as PLAN_M3 §6 said.

---

## 2. Registry shapes

### 2.1 The four session registries (Refute_ModelFinder_HOL.sml)

Types at :211-218, refs at :220-225 (with the comment "M3 leaves
these session registries empty.  Their record shapes are the hooks
for M4; raw typedef harvesting is deliberately not attempted."):

```sml
type type_operator = {Thy : string, Tyop : string}
type ersatz = {original : kname, replacement : kname}     (* kname = KernelSig.kernelname *)
type codatatype_info =
  {tyop : type_operator, case_const : term, constructors : term list}
type quotient_info =
  {qty : hol_type, rty : hol_type, abs : term, rep : term,
   equiv_thm : thm, partial : bool}
type frac_info = {tyop : type_operator, ersatz : ersatz list}

val codatatype_registry = ref ([] : codatatype_info list)
val quotient_registry  = ref ([] : quotient_info list)
val frac_registry      = ref ([] : frac_info list)
val ersatz_registry    = ref ([] : ersatz list)
```

Registration API surface: **only ersatz has one** —
`register_ersatz : ersatz -> unit` (:920-927, replace-by-original
semantics) and `current_ersatz_table ()` (:929-933) merging
`builtin_ersatz = [{original = pred_set$CARD, replacement =
refute$card'}]` (:916-918).  The other three registries have **no
registration functions at all** — M4 must add
`register_codatatype`/`register_quotient`/`register_frac` (and decide
their exact argument shapes; the info records above are the stored
shapes).  **None of this is exported through `Refute.sig`** (verified:
Refute.sig:1-123 contains no MF registration entries; only
`register_backend`/`register_substrate`/`register_generator`/
`abstract_generator`).  `Refute_ModelFinder_HOL` is an *unascribed*
structure, so everything is technically reachable fully-qualified, but
the public facade work is all M4's.

### 2.2 Registry consumers already wired (all live, all seeing empty lists)

- `is_codatatype` (:789), `is_quot_type` (:791-797), `is_frac_type`
  (:799) — all via `has_type_operator` (:749-754).
- `is_data_type ty = not interpreted ∧ (raw_free_datatype ∨
  codatatype ∨ quot ∨ frac)` (:803-806) — registering a codatatype
  or quotient instantly makes it a data type for scope/translation.
- `registered_constructors` (:808-820, with type instantiation via
  `Type.match_type` on the constructor result type) feeds
  `uncached_data_type_constrs` (:822-831) which prefers registry
  constructors over TypeBase; `registered_constructor` (:844-848)
  extends `is_nonfree_constr` (:850-852).
- `case_names ()` appends codatatype case constants (:947-950).
- `Refute_ModelFinder_Scope.is_type_fundamentally_monotonic` excludes
  quot types (:576-578); `data_type_spec.co` (§1.3).

### 2.3 The `mf_context` record and its M4-reserved fields

`mf_context` (Refute_ModelFinder_HOL.sml:227-254): `max_bisim_depth`,
`boxes`, `wfs`, `user_axioms`, `debug`, `whacks`, `binary_ints`,
`destroy_constrs`, `specialize`, `star_linear_preds`, `total_consts`,
`needs`, `tac_timeout`, `evals`, `case_names`, `def_tables :
const_table * const_table` (unfold, fallback), `nondef_table`,
`nondefs`, `simp_table : const_table ref`, `psimp_table`,
`choice_spec_table`, `intro_table`, `ersatz_table`, `skolems :
(string * string list) list ref`, `special_funs : special_fun list
ref`, `wf_cache : wf_cache ref`, `constr_cache`.
(`const_table = term list KNametab.table`; `KNametab` is the
prekernel kernelname table, src/prekernel/KNametab.sml.)

Grep-verified **zero-consumer** fields (populated by `make_context`
:1753-1787, then never read): `max_bisim_depth`, `boxes`,
`binary_ints`, `specialize`, `star_linear_preds`, `needs`,
`tac_timeout`, `intro_table` (always `KNametab.empty`, :1781),
`special_funs` (always `ref []`), `wf_cache` (always `ref []`).
`whacks` is consumed (§1.10); `wfs` in the *context* is unused —
the driver reads `#wf mf` directly for the verdict
(Refute_ModelFinder.sml:279).  These are exactly the M4 hooks:
inductive predicates (`intro_table`, `wf_cache`), specialization
(`special_funs`), boxing (`boxes`), bisim (`max_bisim_depth`),
binary ints, star-linear, need.

Upstream's `ground_thm_table` and `unrolled_preds` deliberately
absent (comment :256-257).

---

## 3. Deviations from PLAN_M3

Things an M4 planner would get wrong by trusting PLAN_M3 verbatim.

1. **Naming module location**: `Refute_ModelFinder_Names` is a
   *sibling top-level structure* in the `Refute_ModelFinder_HOL.sml`
   file (lines 1-197), not nested "inside Refute_ModelFinder_HOL" as
   PLAN_M3 §8 says.  Same compilation unit; refer to it as
   `Refute_ModelFinder_Names` (locally aliased `MFN`).
2. **The naming module's collision/no-escape machinery is not wired
   into production.**  `rename_colliding_goal_vars` (:166-196),
   `assert_user_goal` (:145-151), `assert_no_reserved_in_theorem`
   (:155-161) exist and are unit-tested (selftest.sml:128-176) but
   have **no caller in the driver or pipeline** (grep: selftest
   only).  PLAN_M3 M3-D5 promised "a variant-renaming pass that
   renames colliding goal variables first" and "the reserved prefix
   is asserted absent from user goals at entry" — neither happens in
   `run_instance`.  In practice a user goal with a free variable
   literally named `refute$…` would flow through unrenamed.  M4
   should either wire these in or consciously re-defer.
3. **Certification protocol §3.8 lives in the Model module, not the
   driver.**  `Refute_ModelFinder_Model.certify` (:633-669)
   implements the whole protocol (marker replacement
   `replace_irrelevant` :568-589 → `certification_env` :591-598 →
   `certifiable` :600-601 → `Refute_Cert.certify` → the
   `Discarded`-on-sound telemetry :655-668 →
   `fallback_certainty sound genuine reasons` :628-631), returning
   `datatype verdict = Keep of counterexample | Drop` (:97).
   `genuine_means_genuine` (:603-607) and `try_again_reasons`
   (:609-610) also live there; the driver only assembles the inputs
   (`Refute_ModelFinder.reconstruct`, :318-350) and computes the
   authenticity reasons (`authenticity_reasons`, :124-140).  Note
   `merge_evals` (:622-626): certified EVAL values replace
   model-decoded eval values, falling back on stuck.
4. **Sound/unsound pair assembly is driver-side.**
   `Refute_ModelFinder_Kodkod.assemble_problem_pair` exists (:2886-2887)
   but the driver does not use it — `add_problem` folds over
   `flags = (max_genuine>0 → [false]) @ (max_potential>0 → [true])`
   (Refute_ModelFinder.sml:530-532, 482-503), producing sound first,
   unsound sibling adjacent, with the dedup against the immediately
   preceding problem (`KK.problems_equivalent`, :492-497).  The co_js
   pruning identifies the sound sibling as `index - 1` of an unsound
   UNSAT problem with an equivalent scope (:413-427).
5. **Extra test-support theory**: `refuteTableZooScript.sml` (79
   lines) — not in PLAN_M3 §4's file map.  Theory `refuteTableZoo`
   (ancestor `refute`) defining the table-zoo: `zoo_tree`,
   `zoo_record`, poly records, mutual datatypes (:7-27), a
   TotalDefn function `zoo_total` (:29-33), a raw
   `Prim_rec.new_recursive_definition` `zoo_height` (:35-41),
   `new_specification` constants `zoo_spec`/`zoo_raw_spec` (:43-56),
   mutual `zoo_even/zoo_odd` (:58-63), and a "last wins" pair of
   `refute_unfold` theorems (`zoo_override_old`/`_latest`, :65-79).
   M4 tests get their fixture constants here.
6. **Holmakefile gained explicit dependency lines** (contrary to
   PLAN_M3 §4 "No Holmakefile module-list changes needed"):
   `selftest.uo:` and `Refute_ModelFinder.uo:` dependency stanzas and
   `Refute.uo: Refute_ModelFinder.uo` (Holmakefile:8-25).  A new M4
   module (e.g. `Refute_ModelFinder_Mono.sml`) that the driver or
   selftest opens must be added to these lists.
7. **`decisive` exists twice**: the core race version
   (Refute_Core.sml:1215-1220, certainty-rank ≥ 2 or
   `abort_potential`) and a driver-local copy used for the
   cross-instance stop (Refute_ModelFinder.sml:633-642).  Keep them
   in sync if M4 changes race semantics.
8. **`mf_config` updaters use a different mechanism than `qc`**: one
   `datatype mf_update` with 34 constructors (Refute_Core.sml:532-566)
   plus a single `change_mf` record rebuild (:568-627), instead of the
   qc-style per-field record spelling.  Adding an mf field for M4
   touches: the `mf_config` type (:71-105), `default_mf_config`
   (:152-186), `mf_update` + `change_mf`, the `upd_*` line (:633-666),
   `validate_mf_config` if guarded, `show_config` (:975-1016),
   `Refute.sig`/`Refute.sml` (sig :85-122, sml :94-127), the
   `same_mf` equality used by the updater-locality test
   (selftest.sml:3843 region), and `mf_update_is_local`
   (selftest.sml:3897-3921).
9. **Expectation refinement landed exactly as planned**
   (Refute_Core.sml:46-53; `certainty_expectation` :1308-1310,
   `expectation_holds` :1320-1329 — note `ExpectCex` accepts any
   non-empty cex list, and a specific `ExpectGenuine` etc. is matched
   against the *best* certainty via `best_certainty` :1207-1213).
10. **`NoCounterexample` semantics**: per instance, MF returns
    `NoCounterexample` only when nothing was found *and* `skipped = 0`
    *and* `donno = 0` (Refute_ModelFinder.sml:594-605; `skipped > 0`
    ⇒ `Unknown ["scope limit reached after checking i of n scopes"]`).
    Across instances, `run` returns `NoCounterexample` only if
    *every* instance did (`all_none`, :652-682).  The formatter
    wording is the generalized "no counterexample found within the
    tested finite bounds" (Refute_Core.sml:1187-1192).
11. **`make_context` is per-instance**: `run_instance` calls
    `MFH.make_context` (Refute_ModelFinder.sml:248) which rebuilds all
    definitional tables from the whole theory ancestry
    (`make_tables`/`all_nondefs_of`,
    Refute_ModelFinder_HOL.sml:663-693, 1744-1751) on **every
    instance** of every run.  No caching.  A perf-relevant fact for
    M4 (the mono calculus and specialization add more per-run work on
    top of this).
12. **`live_userdefs` workaround** (Refute_ModelFinder_HOL.sml:586-596):
    DefnBase presentations are discovered through `Term.all_consts ()`
    rather than `current_userdefs` because bracketed tools can leave
    stale DefnBase entries whose constants no longer exist.  Comment
    cites "PLAN_M3 section 13.2".  Any M4 table changes must keep this.
13. **Skolemize handles `let`-bound skolems**: dependent skolems are
    introduced as `LET` bindings, not substitutions
    (Refute_ModelFinder_Preproc.sml:160-168) — Isabelle parity;
    display uses the `skolems` ref protocol (§5).

## 4. Mono partition

All in `Refute_ModelFinder_Scope.sml`:

```sml
fun is_number_type ty =                                       (* :571-574 *)
  MFH.is_integer_type ty orelse
  Option.isSome (MFH.numeric_type_card ty) orelse             (* fcp/index types *)
  Option.isSome (MFH.word_dimension ty)                       (* HOL4 words *)

fun is_type_fundamentally_monotonic ty =                      (* :576-578 *)
  (MFH.is_data_type ty andalso not (MFH.is_quot_type ty)) orelse
  is_number_type ty

fun is_type_actually_monotonic _ = false                      (* :580-582, THE STUB *)

fun mono_override monos ty = MFU.triple_lookup … monos ty     (* :585-587 *)

fun is_type_monotonic_with actually_monotonic monos ty =      (* :588-592 *)
  case mono_override monos ty of
      SOME (SOME value) => value
    | _ => is_type_fundamentally_monotonic ty orelse
           actually_monotonic ty

fun mono_partition_with actually_monotonic monos types = …    (* :597-599 *)
fun mono_partition monos types =
  mono_partition_with is_type_actually_monotonic monos types  (* :601-602 *)
```

**Drop-in contract**: the M4 calculus replaces the
`is_type_actually_monotonic : hol_type -> bool` argument of
`mono_partition_with`.  Two caveats for the M4 plan:

- The current stub's type takes only the `hol_type`.  Isabelle's
  calculus needs the formulas and context
  (`formulas_monotonic hol_ctxt binarize alpha_T (nondef_ts, def_ts)`)
  — so the driver call site
  (`MFS.mono_partition (#mono mf) all_types`,
  Refute_ModelFinder.sml:263-265) will switch to
  `mono_partition_with (calculus context nondef_ts def_ts) (#mono mf)
  all_types`, which the parameterized seam supports without touching
  the Scope module.  The `tac_timeout` budget for the calculus is
  already in the context (§2.3).
- The `mono` override semantics: `SOME (SOME b)` from
  `triple_lookup` (exact type match, then pattern match via
  `type_matches`, then `NONE` wildcard row — the default row is
  `[(NONE, NONE)]` meaning "no opinion") wins over both the
  fundamental check and the calculus (:588-592).  The scope module's
  consumers: `mono_types` become one shared block, `nonmono_types`
  one block each (`blocks_for_types`, :236-244), and only the mono
  list feeds `repair_cards_assigns_wrt_boxing_etc` (:549-553).

The seam is pinned by `mf_scope_mono_partition`
(selftest.sml:1329-1362), which asserts partition results for
defaults, overrides, patterns, and — crucially —
`mono_partition_with (fn _ => true)` promoting a tyvar
(:1342-1343, 1357): M4's calculus drop-in changes no test shape.
Scope enumeration counts (`mf_scope_enumeration_order`,
selftest.sml:1369-1395) pin `default_cards = 1..10`, `max_scopes =
5000` truncation (`truncated = 9641` for the 3-tyvar case), and cost
ordering — these change if M4 alters block structure.

## 5. Preprocessing

`Refute_ModelFinder_Preproc.preprocess_formulas context assumptions
negated` (:1342-1362):

```
negated |> MFH.unfold_defs_in_term context      (* HOL.sml:1596-1742 *)
        |> close_form                           (* :59-86, value vars only *)
        |> skolemize_term_and_more context max_skolem_depth   (* depth 3, :96-232 *)
 → axioms_for_term context assumptions prepared (* :1174-1318 *)
 (* M4 INSERT: specialize / binarize / box == Isabelle's do_middle;
    comment at :1353-1354 *)
 → map (do_tail context false destroy_constrs) nondefinitions
 → map (do_tail context true  destroy_constrs) definitions
 → returns (nondef_ts, def_ts, got_all_mono_user_axioms, no_poly_user_axioms)
```

`do_tail context def destroy_constrs` (:1320-1340):
`destroy_set_Collect` → (if destroy_constrs)
`pull_out_universal_constrs def` → `pull_out_existential_constrs` →
`destroy_pulled_out_constrs def destroy_constrs` → `curry_assms` →
`destroy_universal_equalities` → `destroy_existential_equalities` →
`simplify_constrs_and_sels` → `distribute_quantifiers` →
`push_quantifiers_inward` → `close_form`.

**Return tuple**: exactly 4 elements; `binarize` is *not* in the
tuple (dropped per PLAN_M3 §8 — always false in M3).  If M4's
binarize needs to report per-run binarization (Isabelle returns
`binarize` from `preprocess_formulas`), the tuple widens and the one
caller (Refute_ModelFinder.sml:249-251) changes.

**Skolem protocol**: skolems are reserved *variables*
`refute$sk<arity>@<serial>$<original>`
(`MFN.mk_skolem`/`skolem_prefix_for`,
Refute_ModelFinder_HOL.sml:57-60, 111-115); each registration pushes
`(generated_name, enclosing_names)` onto the context's `skolems` ref
(Refute_ModelFinder_Preproc.sml:150-159; `enclosing_names` = source
binder names outermost-first for model display).  Dependent skolems
become `LET`-bound applications (:160-168).  Positive-polarity
existentials only, up to `skolem_depth` enclosing universals,
disabled under higher-order binders
(`skolemizable andalso not (is_higher_order_type …)`, :132-136).
Model side: `MFNT.is_skolem_name` → the reconstruction's `skolems`
block (Refute_ModelFinder_Model.sml:510-512); non-opt rep rule keys
off `is_skolem_name` (Refute_ModelFinder_Nut.sml:791-792).

**axioms_for_term** (:1174-1318): definitional vs nondef assumption
split by `assumption_exclusively_defines_free` (:1130-1148); per
constant — descr (`@`/`safe_The`) → equational axioms as nondefs;
raw equational (simp/psimp) → `add_eq_axiom` (definitional iff
`is_constructor_pattern_formula`); choice-spec →
`choice_spec_props_for_const`; else `def_of_const` equational
or (unless `user_axioms = SOME false`) `nondef_props_for_const`.
`eval` axioms: `refute$eval<j> = term` as *definitional* axioms
(:1294-1306).  `user_axioms = SOME true` pulls all mono nondefs
(:1307-1312); `got_all_mono_user_axioms = (user_axioms = SOME true
orelse null mono_nondefs)`; `no_poly_user_axioms = null poly_nondefs`
(:1313-1317).  The M4 inductive-predicate branch inserts where
constants are classified (:1234-1257) — currently there is no intro
branch at all because the driver refuses upstream (§1.2), and
`intro_table` is empty (§2.3).

**Unfolding** (`MFH.unfold_defs_in_term`, HOL.sml:1596-1742):
numerals opaque (:1603), case constants unfolded via
`optimized_case_value` with scrutinee-first argument order
(:1628-1652), records via `optimized_record_get/update` (:1657-1675),
raw-equational and choice-spec constants left folded (:1676-1679),
def-table constants unfolded up to size thresholds 60 (bool, unless
`total_consts = SOME true`) / 20 (:1592-1594, 1688-1704), `LET` and
`literal_case` β-reduced (:1711-1721), `GSPEC` via `gspec_expansion`
(:1573-1590, raises `NOT_SUPPORTED` on odd types → MF `Unknown`),
ersatz replacement recursion (:1730-1738), whacks → `unknown`
(§1.10).  `unfold_max_depth = 255` (:1592).

## 6. Driver

`Refute_ModelFinder.sml`; backend record `{name = "kodkod", weight =
50, configured = Refute_Forl.is_configured, requires = AnyGoal,
run = run}` (:685-689); load-time `register_backends ()` (:691-693)
forced from `Refute.sml:27`.

**`run config instances`** (:644-683): `budget = max (0, timeout −
deadline_margin)` with `deadline_margin = 1.0` (:34, 646-648);
instances sorted ascending by `#card` (:649-650); `search` recursion:
deadline pre-check per instance (returns accumulated cexs or
`Unknown ["kodkod timed out"]`, :659-662); inductive refusal (§1.2);
`run_instance` outcomes — `Counterexample` accumulates and stops if
driver-`decisive` (:668-674), `NoCounterexample` keeps `all_none`,
`Unknown` accumulates reasons; terminal (:652-657):
cexs ⇒ `Counterexample`, all-none ⇒ `NoCounterexample`, else
`Unknown` (default reason "model search was inconclusive").

**`run_instance deadline started config instance`** (:240-631), in
order: negate per `falsify` (:245-247); `make_context mf evals`
(:248); `preprocess_formulas context [] negated` (:249-251) — note
the assumptions argument is `[]`: instance assumptions are already
folded into `#original` by core preprocessing; nut conversion
(`nut_from_term context Eq` / `DefEq`, :252-253);
`add_free_and_const_names` fold (:254-257); sel/nonsel partition by
`MFN.is_sel o nickname_of` (:258-259); `ground_types` (:65-95 —
descends fun/pair/set argument positions, constructor argument types
for datatypes); `unique_scope` (:261-263); `mono_partition` (:263-265);
`deep_data_types` (:266); `all_scopes` → `(skipped, scopes)`
(:267-268); `batch_size` (`debug ⇒ 1`, else `max 1`, :269-270);
`batches = MFU.chunk_list batch_size scopes` (:271);
`actual_solver` (:272 via :165-169); `executable = qc_gate is NONE ∧
falsify` (:274-275); `genuine_formula`/`genuine_reasons` (:276-282).

State refs (:283-290): `generated_problems`, `generated_scopes`,
`checked_problems`, `counterexamples`, `kodkod_calls`,
`met_potential`, `last_donno`, `error_reasons`.

**`solve_any_problem state first_time problems`** (:352-480):
`max_solutions = min (1, max_potential + max_genuine)` (:359);
deadline check + `kodkod_calls` increment (:367-368);
`KK.solve_any_problem debug overlord deadline max_threads
max_solutions raw_problems` (:370-371); outcomes —
- `Normal ([], unsat, warning)`: record checked, print warning at
  trace 1 (:372-378);
- `Normal (sat, unsat, warning)`: partition liberal (unsound) vs
  conservative (sound) by metadata (:384-387); if only liberal:
  reconstruct up to `max_potential`, decrement counters, compute
  `co_indices` (sound sibling of unsound-UNSAT at same scope,
  :413-427), drop solved/bye indices via `MFU.filter_out_indices`,
  filter out unsound problems once `max_potential ≤ 0`, recurse
  (:389-441); if any conservative: reconstruct up to `max_genuine`;
  recurse (sound-only) only when `first_time` (:443-468);
- `TimedOut unsat`: record checked, raise `Timeout.TIMEOUT` (:470-472);
- `Error (message, unsat)`: record checked, `add_error ("Kodkod
  error: " ^ message)`, `donno + 1`, continue (:473-478).

**Verdict** (`finish`, :590-614): `donno > 0 ∧ max_genuine > 0` ⇒
`Unknown ("model search was inconclusive after checking i of n
scopes" :: errors)`; untouched budgets ⇒ `skipped > 0` ?
`Unknown ["scope limit reached …"]` : `NoCounterexample`; cexs empty
⇒ `Unknown ("no usable model was reconstructed …" :: errors)`; else
`Counterexample (rev cexs)`.  `TIMEOUT` handler (:620-630):
`met_potential > 0 ∧ cexs ≠ []` ⇒ `Counterexample`, else
`Unknown ["kodkod timed out after checking …"]`.

**Stats** (`stats`, :564-574; installed by `finalize`/`replace_stats`
:576-584, 234-238): `msec`, `card` (instance index), `scopes`,
`scopes_skipped`, `scopes_checked` (fully-checked scope count via
generated-vs-checked problem accounting :553-562), `problems`,
`batches`, `kodkod_calls`, `donno`, `met_potential`.  Pinned by
`mf_driver_smoke` (selftest.sml:3587-3610).  `substrate = "kodkod"`,
`scope = SOME card_assigns` in `make_base` (:311-316).

**Deadline threading**: driver deadline = `started + (timeout − 1.0)`
(:646-648); `check_deadline` before each problem build (:486) and
each Kodkod call (:367); Kodkodi gets
`remaining − 250 ms` as `-max-msecs`
(Refute_Forl.sml:1441, 1462-1463, 1486); unsound `delay` setting =
`min (200 ms, 2% of remaining)` (:32-33, 48-52 → `assembly_params.
unsound_delay`, :191).  `Refute_Core.run_backend`'s `Timeout.apply
(#timeout cfg)` remains the backstop (Refute_Core.sml:1255-1262).

**Where M4 features touch the driver**: multi-model — the two clamps
(§1.2) and the `take_at_most` sites; need/whack — `make_context`
passes `#need`/`#whack` into the context already (:1766, 1771 of
HOL.sml); finitize — enters via scope facto pairs (§1.3) and
`exact_totality` (:142-144) which drives `effective_total_consts`
(:179-180); bisim — `max_bisim_depth` is computed in `make_context`
(HOL.sml:1758) and otherwise unused; the codata verdict conjunct
(`codatatypes_ok`) is fixed `true` in reconstruction
(Refute_ModelFinder_Model.sml:562) and never consulted by `certify` —
M4 must add the post-hoc bisimilarity recheck *and* thread
`codatatypes_ok` into the verdict.

**Kodkod bridge facts M4 inherits** (Refute_Forl.sml): launcher
`HOL4_KODKODI_EXEC` override / component + java argv (:1350-1367);
`is_configured` lazy memoized `Synchronized.var`, presence-only,
Unix-only (:1299-1323); temp files `kodkodi<pid>_<n>.{kki,out,err}`
in `$TMPDIR`/`/tmp`, overlord ⇒ cwd + stable names + keep (:1369-1392,
1474-1481); child via `/bin/sh -c "cd <dir> && exec <launcher> …
< in > out 2> err"` under `Thread_Attributes.uninterruptible` with
SIGTERM+reap on interrupt (:1422-1439, 1492-1498); exit codes 0 ⇒
`Normal`, 2 ⇒ `TimedOut`, 130 ⇒ `Exn.interrupt`, else `Error`
(:1513-1520); stderr surfaced as HOL_WARNING at trace ≥ 2 (:1507-1512);
single-slot outcome cache keyed `(max_solutions, problems)`, clean
`Normal` only, disabled by debug/overlord (:1527-1574);
trivially-true/false short-circuits before submission (:1446-1460).

## 7. Config record

### 7.1 `mf_config` — full record with defaults

Type Refute_Core.sml:71-105, defaults :152-186:

| field | type | default |
|---|---|---|
| `card` | `(hol_type option * int list) list` | `[(NONE, [1..10])]` |
| `max` | `(term option * int list) list` | `[(NONE, [~1])]` |
| `mono` | `(hol_type option * bool option) list` | `[(NONE, NONE)]` |
| `wf` | `(term option * bool option) list` | `[(NONE, NONE)]` |
| `sat_solver` | `string` | `"smart"` |
| `batch_size` | `int` | `50` |
| `falsify` | `bool` | `true` |
| `user_axioms` | `bool option` | `NONE` |
| `destroy_constrs` | `bool` | `true` |
| `total_consts` | `bool option` | `NONE` |
| `peephole_optim` | `bool` | `true` |
| `datatype_sym_break` | `int` | `5` |
| `kodkod_sym_break` | `int` | `15` |
| `max_potential` | `int` | `1` (guard > 1) |
| `max_genuine` | `int` | `1` (guard > 1) |
| `atoms` | `(hol_type option * string list) list` | `[(NONE, [])]` |
| `format` | `(term option * int list) list` | `[(NONE, [1])]` (no consumer, §1.11) |
| `show_types` | `bool` | `false` |
| `show_skolems` | `bool` | `true` |
| `show_consts` | `bool` | `false` |
| `debug` | `bool` | `false` |
| `overlord` | `bool` | `false` |
| `max_threads` | `int` | `0` (0 = omit `-max-threads`) |
| `tac_timeout` | `real` | `0.5` (no consumer, §1.11) |
| `specialize` | `bool` | `false` (guarded) |
| `box` | `(hol_type option * bool option) list` | `[(NONE, SOME false)]` (guarded) |
| `binary_ints` | `bool option` | `SOME false` (guarded) |
| `bits` | `int list` | `[0]` (guarded) |
| `star_linear_preds` | `bool` | `false` (guarded) |
| `iter` | `(term option * int list) list` | `[(NONE, [0])]` (guarded) |
| `bisim_depth` | `int list` | `[~1]` (guarded) |
| `finitize` | `(hol_type option * bool option) list` | `[]` (guarded) |
| `whack` | `term list` | `[]` (guarded) |
| `need` | `term list option` | `NONE` (guarded) |

Updater mechanism and the full add-a-field cost: §3 item 8.
`upd_batch_size` is a plain int — the "smart" batch size is realized
as default 50 with debug ⇒ 1 in the driver
(Refute_ModelFinder.sml:269-270), not as an option type.

### 7.2 Front-end as landed (the M3-D1/D2 restructure)

- `instance = {original, goal, qc_gate : string list option, evals,
  card, size_matters}` (Refute_Core.sml:121-127).
- `datatype requirement = ExecutableGoal | AnyGoal` (:129); `backend`
  has `requires` (:131-136).
- `preprocess` (:838-883): assumption folding + per-tyvar rf
  monomorphization on `original`; QC normalization/expansion and the
  executability verdict computed per instance into `goal`/`qc_gate`
  (:847-874).  Never returns `NotExecutable` — gating moved to
  `refute_problem` (:1338-1398): `selected` backends filtered by
  `meets_requirement` (:1303-1306); excluded-QC reasons logged at
  trace 2 and merged into terminal `Unknown` (:1350-1356, 1379-1387).
- Race: `decisive` = non-empty cex list with certainty rank ≥ 2
  (`QuasiGenuine`), or `abort_potential` (:1215-1220);
  non-decisive results merged via `best_counterexample_result`
  (rank, then *lower* backend weight wins ties, :1222-1242);
  `has_no_counterexample` still beats residual `Unknown`s (:1244-1248,
  1376-1377).
- `expectation` seven-way (:46-53); `check_expect` (:1331-1336)
  against best certainty.
- `Refute.nitpick tm` preset = `upd_backends (SOME ["kodkod"])`
  (Refute.sml:43-45); load-time forcing of
  `Refute_ModelFinder.register_backends ()` (Refute.sml:27).

## 8. Test infrastructure

### 8.1 selftest.sml (7608 lines) — MF sections and gates

`selftest_level` from `HOLSELFTESTLEVEL` (default 1, :25-31);
`diemode := Remember erc` (:22-23).  MF-relevant layout:

- **Always run (level 1, JVM-free)** — the entire MF unit battery:
  naming module (:88-190), table zoo/tables/precedence (:191-322,
  using `refuteTableZooTheory` fixtures and a shared
  `mf_hol_context` built once at :191-192), recognizers/selectors/
  records/case-order/builtins (:323-634), preproc goldens
  (destroy/skolem/unfold/pipeline-shape/axioms/quantifiers,
  :635-1263), cardinality/scope/mono/enumeration/offsets
  (:1264-1498), rep arithmetic/ordering/fixed-scope (:1499-1637),
  kodkod bounds/tables/acyclicity/sym-break (:1638-1992), nut
  goldens/reps/unsound switches/Triad/renaming (:1993-2276), model
  rep-goldens/atoms/datatype/structured/certifiability/protocol
  (:2277-2507), kodkod translation goldens incl. `Closure`
  (:2508-2706), assembly goldens + `TOO_LARGE` recovery
  (:2707-2787), peephole (:2788-2930), **FORL serializer goldens**
  byte-comparing against `tests/*.kki` with a constant injected
  header (:2931-3104; `golden_matches` reads
  `OS.Path.concat ("tests", name)` :3088-3089 — cwd-dependent, the
  wrapper runs from `src/HolRefute`), **transcript parser tests**
  over `tests/kodkodi-*.std{out,err}` (:3106-3182).
- **Gated on `Refute_Forl.is_configured ()` only (still level 1!)**
  — "Refute live Kodkodi bridge" (:3184-3665): solver-surface pin
  (MiniSat_JNI present, Lingeling/CryptoMiniSat absent, smart =
  SAT4J, :3252-3259), MiniSat SAT/UNSAT preflight (:3261-3274),
  three-solution incremental (:3276-…), batching/short-circuit/
  reindex/cache, the 22 rep-conversion round-trips
  (`conversion_round_trips`, :3580-3585), `mf_translation_end_to_end`,
  and `mf_driver_smoke` (:3587-3610, pins all ten stat keys and a
  certified Genuine).  Skip notice at :3612-3614.
- Level-1 core pins: `mf_update_is_local` (:3897-3921),
  `m4_guard_is_pinned` (:3923-3938), registry order (:3940-3973),
  formatter snapshots incl. the full MF model formatter
  (`mf_formatter_snapshot`, :4012-…), genuine-decisive racing with
  stub backends (an MF-potential stub must not beat a QC-genuine
  stub, :4054-4213), expectation acceptance table (:4201-4213),
  qc_gate reason merging + AnyGoal stub delivery (:5004-5160),
  `kodkod_registration_pin`/`nitpick_preset_pin`/
  `kodkod_not_configured_pin` (:7342-7347).
- **Level 2 + configured (requires MiniSat_JNI or fails)**:
  `run_mf_acceptance` (:7585-7600) — 19 `mf_acceptance_cases`
  (:7427-7505: HD/TL/REVERSE/tree/record/set/function/TotalDefn/
  DefnBase/nat/int with `ExpectGenuine`+`MfCertSome`, two
  Genuine-with-`cert = NONE` cases (raw DefnBase equation, choice
  spec), `ExpectPotential` essentially-existential, two `ExpectNone`
  theorems, two `ExpectUnknown` inductive refusals) run under
  MiniSat_JNI, then the 4 `sat4j_smoke` cases repeat under SAT4J.
  Config: `card 1..6, batch 8, timeout 30, max_threads 1, sequential`
  (`mf_acceptance_config`, :7364-7372).  Hard-raises if MiniSat_JNI
  is not configured (:7591-7592) — the level-2 gate assumes the
  prepared ARM64 host.
- **Level 2 + configured**: `run_mf_task20_suites` (:7574-7583) —
  5 QC-vs-MF differential cases (:7509-7554, agreement on cex
  *existence* only; `Unknown` from either side is a hard failure via
  `conclusive_counterexample` :7525-7533) + MF soundness corpus
  (`ExpectNone` on true theorems, :7557-7566).
- **Level 2 + configured**: Kodkodi interrupt/JVM-orphan smoke
  (:3658-3664, PID-scanning via `ps`, :3305-3360).
- Level-2-only QC suites unchanged from M2 (cv synthesis :5950,
  native benchmark :6206, cv conformance :6470, conformance matrix +
  corpus families :7080-7119).

**Where M4 tests slot in**: new JVM-free unit sections go before the
serializer goldens block (house pattern: `fun mf_<area>_… ()` +
`require_msg (check_result …)`); new gated end-to-end pins into the
live-bridge `local` block (level-1-when-configured) or, if expensive,
into the level-2 acceptance corpus by appending
`mf_acceptance_case` rows (the record has `unknown_reason` and
`cert_pin` fields ready for refusal/cert pinning).  A new expectation
kind is not needed — all five Nitpick verdicts are already
expressible.

### 8.2 tests/ (checked-in data)

`tests/`: `forl-layout.kki`, `forl-expressions.kki`, `forl-multi.kki`,
`mf-kodkod-translation.kki` (serializer goldens);
`kodkodi-{sat,unsat,batch,timeout,error}.stdout` +
`kodkodi-{timeout,error}.stderr` (parser transcripts).  Declared as
prerequisites of `holrefute-selftest.log` (Holmakefile:44-55).  New
M4 goldens (e.g. bisim axioms, binary-int problems) follow this
pattern; remember h4pedant applies to the tree — existing `.kki`
files are pedant-clean.

### 8.3 theory_tests/

Four scripts (Holmakefile: `CLINE_OPTIONS = --no_prereqs`,
`INCLUDES = ..`, `HOLHEAP = ../refuteheap`): the M2 cv pair plus the
M3 MF pair — `refuteMfCleanScript.sml` runs `Refute.refute` with
`backends = SOME ["kodkod"]`, `card [1,2]`, `ExpectGenuine` on
`(b : bool)` when configured (skip-print otherwise) and asserts the
kodkod/kodkod cex shape (:7-28);
`refuteMfCleanCheckScript.sml` asserts zero types/constants/bindings
exported by the parent (:5-21).  Driven at `HOLSELFTESTLEVEL ≥ 2`
under POLY (parent Holmakefile:57-67).

## 9. refuteScript.sml part 3

Theory `refute`, **Ancestors `real sorting words` unchanged**
(refuteScript.sml:1-3), pinned by `cv_ancestry_is_separate`
(selftest.sml:76-86).  Part-3 content:

- `new_constant`s: `unknown : 'a`, `is_unknown : 'a -> bool`,
  `safe_The : ('a -> bool) -> 'a` (:46-48) — deliberately **no
  defining equations** (comment :42-45: "asserting is_unknown unknown
  would add logical content that the source Nitpick theory does not
  have").
- `card'_def`: `card' (s : 'a set) = if FINITE s then LENGTH (@xs.
  set xs = s ∧ ALL_DISTINCT xs) else 0` (:50-56) — the CARD ersatz
  target (`builtin_ersatz`, §2.1).
- Theorem-set members: `Eps_psimp[refute_psimp]` (:58-62),
  `one_case_unfold[refute_unfold]` (:64-68),
  `num_case_unfold[refute_unfold]` (:70-74),
  `list_size_simp[refute_simp]` (:76-82).
- `ThmSetData.export_list` for the three sets (:19-21; also exported
  library-side, Refute_Core.sml:6-13, consumed by `make_tables` via
  `raw_theorem_set_props`, Refute_ModelFinder_HOL.sml:652-674).

**Selftest pins the exact set contents** (`check_theorem_set`,
selftest.sml:57-72): `refute_simp = [list_size_simp]`, `refute_psimp
= [Eps_psimp]`, `refute_unfold = [one_case_unfold, num_case_unfold]`
— every M4 addition to these sets (FunBox/PairBox lemmas, bisim
unfolds, Frac simps, …) must extend these expected lists.  PLAN §3.4's
M4 theory scaffolding (funbox/pairbox datatypes, `word` over bit
typedecls, `bisim_iterator`, `refute_bisim`/`refute_bisim_max`,
`Quot`, ersatz `wf'`/`sum'`/`fold_graph'`/`wfrec'`, Frac machinery) is
verified absent — part 3 shipped exactly the M3 subset.  New
ancestors (e.g. if Frac needs `rat`) would extend Holmakefile
INCLUDES, the `Ancestors` line, `refuteheap` deps, and the pinned
ancestry test; note the cv-free-ancestry constraint still binds.

## 10. Other load-bearing facts

- **Build wiring**: Holmakefile explicit `.uo` dependency stanzas
  (§3 item 6).  `selftest.exe` = shell wrapper running
  `bin/hol --gcthreads=1 run --holstate=refuteheap selftest`
  (Holmakefile:28-34); `refuteheap` built from `bin/hol.state` +
  bossLib/wordsLib/sorting/real/cv_transLib/cv_std/refuteTheory
  (:79-97) — `refuteTableZooTheory` is a selftest.exe dependency but
  *not* in the heap (loaded via `.uo` at run time).  `.gitignore`
  covers `refuteheap` only.  Nothing outside HolRefute INCLUDEs it;
  tree entry is the POLY-only line in
  `src/parallel_builds/core/Holmakefile` (per CLAUDE.md, the
  `upto-parallel` sequence never reaches this directory — validate
  with `HOLSELFTESTLEVEL=2 Holmake` here, tree-level with
  `bin/build -F`).
- **holrefute-selftest.log** (158 KB, written by the last
  `HOLSELFTESTLEVEL=2 Holmake` on the prepared host): full level-2
  run green — 308 OK lines including the complete MF acceptance
  corpus under MiniSat_JNI, the SAT4J smoke subset, all 5
  differentials, 4 MF soundness cases, and interrupt cleanup.  The
  log also shows the trace-1 potential-then-certified retry output
  format (tail of log).  No per-suite timings are recorded in the
  log; the native benchmark line prints a tests/sec rate
  (selftest.sml:6198).
- **`Refute_Cert` unchanged in interface** since M2 apart from the
  `counterexample.model` field passthrough (Refute_Cert.sml:51-60);
  still `CBV_CONV` with the global compset only (:15), still no cv
  fallback; `Certified`/`Potential`/`Discarded` (:4-7);
  `closure_of` re-closes from `original` (:41-49).  MF calls it only
  through `Refute_ModelFinder_Model.certify` (§3 item 3).
- **`counterexample` gained a `model : model_report option` field**
  since M2 (`model_report = {skolems, consts, types}`,
  Refute_Core.sml:20-34) — formatter gates its blocks on
  `show_types`/`show_skolems`/`show_consts` (:1137-1146).  Any code
  constructing counterexample records (M4 tests included) must fill
  it.
- **Marker vocabulary** (Refute_ModelFinder_Names): `?` unknown
  (:123), `…` + ASCII `...` unrepresented (:124-125), `_` irrelevant
  (:126), fake atoms `a1, a2, …` (:128-132); formatter unescapes
  `$?`/`$...` (Refute_Core.sml:1076-1093).  Certification copy
  replaces `K _` bases with `ARB` (`replace_irrelevant`,
  Refute_ModelFinder_Model.sml:568-589); env must be closed and
  marker-free (`certification_env`, :591-598).
- **`Refute_ModelFinder_Util`** (:1-353) carries the polarity type,
  the five exceptions (`ARG/BAD/TOO_SMALL/TOO_LARGE/NOT_SUPPORTED/
  SAME`), `reasonable_power` (max exponent 16384),
  `double_lookup`/`triple_lookup`, `chunk_list`,
  `filter_out_indices`, `all_combinations`, `all_permutations` — M4
  modules should keep using these rather than re-porting.
- **Atom/int codecs live in Peephole** (§1.6) and are shared by
  Model (`MFP.int_for_atom`, Refute_ModelFinder_Model.sml:380).
- **Exceptions to `Unknown`**: any exception from a backend's `run`
  (including `MFU.NOT_SUPPORTED` from `m4_translation` or
  `gspec_expansion`, and `TOO_LARGE`) is caught by
  `Refute_Core.run_backend` and turned into
  `Unknown ["kodkod: " ^ exn message]` (Refute_Core.sml:1255-1268) —
  M4 stubs are *safe* to hit at run time today, they just degrade to
  Unknown with the closure-proof citation in the reason string.
- **Where assemble drops scopes**: `assemble_problem` maps
  `TOO_LARGE`/`TOO_SMALL` to `NONE` after the `with_arity_retry`
  ladder (Refute_ModelFinder_Kodkod.sml:2880-2884) — counted as
  `donno` ("unknown") in `add_problem`
  (Refute_ModelFinder.sml:489-490).
