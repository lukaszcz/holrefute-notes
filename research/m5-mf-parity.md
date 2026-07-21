# M5 research: deferred model-finder parity items

Scope: the five deferred parity items of PLAN.md §4 (M5 bullet,
PLAN.md:705-711): (a) register `lbtree`/`path` as codatatypes,
(b) harvest quotient/typedef registrations from theory databases
(M4-D9 follow-up), (c) `merge_type_vars`, (d) the Frac/ersatz
representation for `rat`, (e) revisiting the monotonicity handling of
`relation$inv` and `relation$O`.

Sources: current implementation `src/HolRefute/` (M4 complete,
HEAD b751e4f3f); Isabelle snapshots `.agent-files/source/*.ML` and
the Isabelle2025-2 distro (`~/.local/opt/Isabelle2025-2`); HOL4
sources in this repo. Line citations were verified against these.
Prior reports treated as verified: m4-codata-quot-typedef.md,
m4-mono.md, m4-implementation-state.md (one correction to m4-codata
is flagged in §2.4).

## Contents

1. (a) lbtree and path
2. (b) DB harvest for typedefs and quotients
3. (c) merge_type_vars
4. (d) Frac/ersatz representation for rat
5. (e) Monotonicity of relation inverse and composition

---

## 1. (a) `lbtree` and `path` as codatatypes

### 1.1 The existing registration API and builtin table

- Registration record: `codatatype_info = {tyop : type_operator,
  case_const : term, constructors : term list}`
  (Refute_ModelFinder_HOL.sml:359-360); session-level ML state, never
  extends the theory (:369-371).
- `register_codatatype` (HOL.sml:2061-2136) validates: non-empty
  constructor list (:2064-2066), case/constructors are constants
  (:2067-2070), distinct (:2071-2074), constructor result type has
  the registered operator (:2075-2081), not an interpreted type
  (:2082-2085), no clash with quotient/typedef/frac registries
  (:2086-2093), type args are distinct tyvars (:2094, 2026-2038),
  and the case constant's shape: `#domains = #constructors + 1`,
  first domain is the codatatype, each branch type matches its
  constructor's curried argument types (:2108-2128). No theorems are
  taken — the registration is declarative/trusted, exactly like
  Isabelle's `register_codatatype` (nitpick_hol.ML:628-655 store;
  the m4-codata report §1.1 covers this).
- Builtins (HOL.sml:1973-1981), materialized lazily per available
  ancestor theory (`theory_is_available`, :1950-1952;
  `builtin_codatatype_info`, :1957-1968; cache :1983-2002):

      llist   : llist_CASE,  [LNIL, LCONS]        (:1974-1975)
      ltree   : ltree_CASE,  [Branch]             (:1976-1977)
      itree   : itree_CASE,  [Ret, Div, Vis]      (:1978-1979)
      itreeTau: itree_CASE,  [Ret, Tau, Vis]      (:1980-1981)

  All four are built from constant *names* resolved via
  `prim_mk_const` (:1954-1955), not from theorems. Explicit
  registrations shadow builtins (`codatatype_for`, :2008-2011).
- Downstream consumption: `registered_constructors` (HOL.sml:
  3078-3095) instantiates the stored constructors at the query type;
  `data_type_constrs` falls back to TypeBase only when no
  registration exists (:3097-3106). `case_const` is consumed in
  exactly one place: `case_names ()` appends
  `(case-constant key, #constructors)` for registered codatatypes
  (:3441-3442) so the nut layer recognizes `llist_CASE`-style terms.
  Bisimulation axioms are *generated* from the constructor list —
  `codatatype_bisim_axioms` (HOL.sml:4012-4066) builds selector
  comparisons + a case function via `optimized_case_def`; no
  bisimulation/corecursion theorems from the source theory are
  needed.

### 1.2 `lbtree` assets (src/coalgebras/lbtreeScript.sml)

- `'a lbtree`, manual coalgebra: `is_lbtree` predicate over the rep
  type `bool list -> 'a option` (lbtreeScript.sml:26),
  `new_type_definition ("lbtree", ...)` (:40),
  `define_new_type_bijections` giving `lbtree_abs`/`lbtree_rep`
  (:42).
- Constructors: `Lf : 'a lbtree` (`Lf_def`, :162) and
  `Nd : 'a -> 'a lbtree -> 'a lbtree -> 'a lbtree` (`Nd_def`, :164).
- Case constant exists: `lbtree_case : 'b -> ('a -> 'a lbtree ->
  'a lbtree -> 'b) -> 'a lbtree -> 'b` (`lbtree_case_def`, :259;
  rewrite `lbtree_case_thm`, :266).
- Theorems: `lbtree_cases` (:168, `!t. t = Lf \/ ?a t1 t2. t = Nd a
  t1 t2`), `Lf_NOT_Nd[simp]` (:177), `Nd_11[simp]` (:185),
  corecursion `lbtree_ue_Axiom` (:195, unique existence `?!g`),
  `lbtree_bisimulation` (:280), `lbtree_strong_bisimulation` (:335),
  `finite` via Hol_reln (:430).
- NOT TypeBase-registered: no `TypeBase.export`, no
  `Overload "case"` anywhere in the file (verified by grep). This
  does not block `register_codatatype` (which never consults
  TypeBase for codatatypes), but it does mean `lbtree` is invisible
  to `TypeBase.fetch`-based fallbacks.

Conclusion: `lbtree` fits the existing API as-is. The builtin-table
entry is one line:

    {Thy = "lbtree", Tyop = "lbtree", case_name = "lbtree_case",
     constructor_names = ["Lf", "Nd"]}

(note the case constant is lower-case `lbtree_case`, unlike
`llist_CASE`). The `Nd` recursive arguments are direct `'a lbtree`
occurrences, so SUB's bisimulation comparison recurses structurally —
no `Vis`-style function-typed continuation caveat (cf. the comment at
HOL.sml:1970-1972).

### 1.3 `path` assets (src/coalgebras/pathScript.sml)

- `('a,'b) path`, `new_type_definition` (pathScript.sml:9) over the
  rep type `'a # ('b # 'a) llist` (:11) — first state plus a lazy
  list of (label, state) pairs; bijections `toPath`/`fromPath`
  (:14).
- Constructors: `stopped_at : 'a -> ('a,'b) path`
  (`stopped_at_def`, :55) and
  `pcons : 'a -> 'b -> ('a,'b) path -> ('a,'b) path`
  (`pcons_def`, :57).
- Theorems: `path_cases` (:82), `stopped_at_11[simp]` (:62),
  `pcons_11[simp]` (:68), `stopped_at_not_pcons[simp]` (:76),
  corecursion `path_Axiom` (:405, plain `?g`, not `?!`),
  `path_bisimulation` (:145), `finite_def` (:113) via `LFINITE`.
- Selectors exist (`first` :53, `tail` :272, `first_label` :283)
  but there is NO case constant (`path_case` does not exist —
  verified by grep) and NO TypeBase registration.

Obstruction: `register_codatatype` requires a case *constant*
(HOL.sml:2067-2070, 2108-2128), and the builtin descriptor requires a
`case_name` resolvable by `prim_mk_const` (:1964). `path` has none.
Since registrations must never extend the theory (HOL.sml:369-370;
MEMORY "no spurious definitions"), the model finder cannot define one
at registration time. Two viable resolutions:

1. Upstream HOL change: add `path_case` (and ideally a
   TypeBase.export mirroring llistScript.sml:3234-3256) to
   pathScript.sml. Matches how llist/ltree/itree earned their builtin
   entries; benefits all HOL users; pattern precedent is
   `lbtree_case_def` (lbtreeScript.sml:259).
2. Make `case_const` optional (`term option`) in `codatatype_info`.
   Sound: its only consumer is the `case_names` table
   (HOL.sml:3441-3442), and goals cannot mention a case constant that
   does not exist; everything else (constructors, SUB axioms, bisim
   axioms, model display) is constructor-driven.

The `path` type args are two distinct tyvars, so `distinct_types`
passes; `pcons`'s recursive argument is a direct `('a,'b) path`, so
bisimulation recursion is structural.

### 1.4 Selftest coverage (mirror the llist pattern)

Existing llist-keyed coverage to clone:
- Registration unit tests incl. rejection shapes:
  `mf_codatatype_registrations` (selftest.sml:416-519) — duplicate
  constructors, wrong case type, variable constructors, cross-theory
  constructor, empty list.
- Bisim-axiom goldens: `mf_codatatype_bisim_axiom_goldens`
  (selftest.sml:2444-2516).
- Soundness corpus (ExpectNone over MF): constructor injectivity,
  distinctness, bisimulation equality
  (`mf_mutual_soundness_corpus`, selftest.sml:11382-11400 — the
  three llist entries at :11394-11400).
- Solver-gated acceptance: `mf_codatatype_acceptance`
  (selftest.sml:14117, invoked :14321).

For `lbtree`: same four layers, plus a branching-specific genuine
case (e.g. `t = Nd a t t ==> t = Lf` refutable at small scope) and a
bisim-equality true theorem with two-sided recursion. For `path`:
distinctness/injectivity corpus entries with the two-tyvar type
instantiated at small ground types, and a bisim case exercising the
label component. Note the Holmakefile ancestry: lbtreeTheory and
pathTheory must be reachable from the selftest heap
(`refuteheap` parents; llist already is via existing tests).

### 1.5 Open questions / owner decisions

- Q1 (owner): resolve the `path` case-constant obstruction —
  upstream `path_case` + TypeBase entry (option 1) vs optional
  `case_const` in the registry (option 2). Option 1 is more
  HOL4-faithful and matches the existing builtin pattern; option 2
  avoids touching src/coalgebras but leaves `path` a registry
  special case.
- Q2 (owner): builtin-table entries vs documented user
  registrations. llist/ltree/itree/itreeTau are builtins
  (HOL.sml:1973-1981); PLAN.md:705-706 says "register `lbtree` and
  `path`", which reads as extending the builtin table. Recommend
  builtin (consistent; theory-availability-gated so no new
  dependencies).
- Q3: should lbtree also gain a TypeBase entry upstream while we are
  in the file? Not required by the MF; `raw_free_datatype`
  (HOL.sml:2049-2053) would then see constructors and the
  registration-clash guards (:2263, :2401) start treating it as a
  free datatype — verify guard order if this is done (codatatype
  builtin registration must win; `is_data_type`, HOL.sml:3069-3072).

---

## 2. (b) DB harvest for typedef and quotient registrations

### 2.1 `register_typedef` today (M4-D9)

- Decision M4-D9 (PLAN.md:95; PLAN_M4.md:83): API + detection guard;
  "DB-pattern harvest recorded as an M5 follow-up"; harvest-now was
  rejected as "heuristic, needs its own validation".
- Record: `typedef_info = {ty, rty, abs, rep, pred,
  inverse_axioms, univ}` (HOL.sml:364-366); registry :373.
- `register_typedef {ty, abs, rep, absrep_thm}` (HOL.sml:2381-2430):
  validates types/constants (:2384-2396), classification clashes
  (:2397-2404), parses the bijections theorem via `parse_absrep`
  (:2316-2379) expecting exactly
  `(!a. ABS (REP a) = a) /\ (!r. P r <=> REP (ABS r) = r)`
  (extracting `pred` as `\r. P r`, the closed inverse axioms, and
  the `univ` flag for trivial predicates, :2363-2376), and — key for
  harvesting — cross-checks the parsed predicate against the
  kernel-recorded `<Tyop>_TY_DEF` theorem via `raw_typedef_data`
  (:2294-2314; `DB.fetch Thy (Tyop ^ "_TY_DEF")` :2297, shape
  `?rep. TYPE_DEFINITION P rep` :2298-2305) at :2405-2420. A
  candidate that passes registration is therefore *verified against
  the kernel's own record*, not trusted.
- Detection guard: `unregistered_typedef_type` (HOL.sml:3305-3321)
  recognizes any constant of type `rty -> ty` or `ty -> rty` where
  `ty` has a `<Tyop>_TY_DEF` matching `rty` and no registration/
  classification; `first_unregistered_typedef` (:3323-3329) scans
  terms; `unregistered_typedef_reason` (:3331-3335) produces the
  `Unknown` reason string. Driver checks it twice: on the whole
  preprocessed problem (Refute_ModelFinder.sml:314-320) and on the
  surface goals per batch (:903-906, applied :941-944). Exported as
  `Refute.register_typedef` (Refute.sig:63-64, Refute.sml:70).

### 2.2 `register_quotient` today

- Record `quotient_info = {qty, rty, abs, rep, equiv_thm, partial}`
  (HOL.sml:361-363). `register_quotient` (:2244-2292) accepts the
  equivalence theorem in either of two shapes:
  - total extensionality `!x y. R x y <=> (R x = R y)`
    (`dest_total_equivalence`, :2166-2194) => `partial = false`;
  - a bare `QUOTIENT R abs rep` theorem
    (`dest_bare_quotient`, :2196-2209, head
    `quotient$QUOTIENT`) => `partial = true`, with abs/rep
    cross-checked against the theorem (:2211-2231).
  The theorem shape, not the caller's `partial` field, is
  authoritative (comment :2279-2282): a bare QUOTIENT theorem
  defaults to the sound partial encoding.

This second shape is exactly what the quotient package persists
(§2.4), so quotient harvest needs no new parsing machinery.

### 2.3 What HOL4 records for raw typedefs

- `Theory.new_type_definition (name, witness)`
  (src/postkernel/Theory.sml:1325, body
  `located_new_type_definition0` :1312-1320) calls the kernel
  primitive and unconditionally saves the result as
  `<name>_TY_DEF` via `gen_store_definition` (:1317). Statement
  shape built by `prim_type_definition`
  (src/thm/std-thm.ML:1319-1346, conclusion at :1345):
  `?rep. TYPE_DEFINITION P rep`. `TYPE_DEFINITION` is defined in
  boolScript.sml:161-165 and registered with the kernel (:166).
  So *every* typedef — including every one made indirectly by the
  Datatype and quotient packages — leaves this theorem, whether or
  not bijections were ever defined.
- `Drule.define_new_type_bijections {name, ABS, REP, tyax}`
  (src/1/Drule.sml:2289-2310) runs a constant specification
  (:2300-2301, with a `notuserdef` attribute) producing
  `(!a. ABS (REP a) = a) /\ (!r. P r <=> (REP (ABS r) = r))`
  under the *caller-chosen* theorem name. There is NO name
  convention in practice: `frac_tybij` (fracScript.sml:31-35),
  `sum_ISO_DEF` (sumScript.sml:89-93), `hreal_tybij`
  (hrealScript.sml:329-330), `metric_tybij` (metricScript.sml:
  94-96), `llist_absrep` (llistScript.sml:66-70).
- TypeBase records nothing usable: `mk_nondatatype_info` takes only
  `{nchotomy, induction, size, encode}`
  (src/1/TypeBasePure.sig:44-49); the datatype record (:18-35) has
  no abs/rep fields either, and plain typedefs are not auto-entered.

Harvest consequence: the pair (type operator, predicate P, rep type)
is *completely and soundly* recoverable by name (`DB.fetch thy
(tyop ^ "_TY_DEF")` — already exactly what `raw_typedef_data` does,
HOL.sml:2297). The abs/rep constants and the bijections theorem are
*not* name-recoverable; a harvester must scan the theory's theorems
for conclusions matching the `parse_absrep` shape whose predicate
matches the `_TY_DEF`'s P (the same alpha-check `register_typedef`
already performs at :2412-2418). That scan is heuristic in discovery
but sound in acceptance: any hit that passes `register_typedef`'s
existing validation is correct by construction. Types whose script
never called `define_new_type_bijections` (or proved only derived
one-one/onto forms) are simply not harvestable — the M4-D9 guard
keeps degrading them to `Unknown`, which is the correct fallback.

### 2.4 What HOL4 records for quotients

- `define_quotient_type tyname abs rep equiv`
  (src/quotient/src/quotient.sml:737-744, delegating to
  `define_partial_quotient_type` :279) persists, per type:
  1. `<tyname>_TY_DEF` (internal `new_type_definition`, :358);
  2. `<tyname>_bijections` (class-level
     `define_new_type_bijections`, :369-373);
  3. `<tyname>_ABS_REP_CLASS` (`save_thm`, :396-400);
  4. `<tyname>_QUOTIENT` = `|- QUOTIENT R abs rep`
     (`save_thm(tyname^"_QUOTIENT", QUOTIENT_thm)`, :602-606).
  `QUOTIENT` is quotientScript.sml:65-69 (partial-equivalence form).
- The batch/legacy entry points also produce it:
  `define_quotient_types_full`/`_rule` route each type through
  `define_quotient_type name (name^"_ABS") (name^"_REP") equiv`
  (quotient.sml:3454), and `define_equivalence_type`
  (:3643-3653) is a wrapper over `define_quotient_types_full`.
  Verified against built theories: `rat_QUOTIENT`
  (src/rational/.hol/objs/ratTheory.sml:88, announced at
  ratScript.sml:174), `real_QUOTIENT` and `real_ABS_def`/
  `real_REP_def` (src/real/.hol/objs/realaxTheory.sml:46-49), and
  `hrat_QUOTIENT` (hratTheory.sml:40-41).
  **Correction to m4-codata §4.5**: that report claimed "`real` does
  not go through the quotient package at all" based on a
  `define_quotient` grep; in fact realaxScript.sml:29 calls
  `quotient.define_equivalence_type {name = "real", equiv =
  TREAL_EQ_EQUIV, ...}` and `real_QUOTIENT` exists. Same for `int`
  (integerScript.sml:493) and `hrat` (hratScript.sml:341).
- No ML-level per-type registry exists; the package's ThmSetData
  sets (quotient.sml:3542-3579) hold lifting rules for type
  *operators*, not defined quotient types (m4-codata §4.5, still
  correct on this point).
- Totality is NOT recoverable from stored output (the equivalence
  theorem is not saved; m4-codata §4.5) — but `register_quotient`'s
  bare-QUOTIENT path already defaults to the sound `partial = true`
  encoding (HOL.sml:2279-2285), whose only cost is one redundant,
  derivable axiom for total quotients.

Harvest consequence: quotient harvest is *name-and-shape complete*
for package-defined quotients: enumerate saved theorems whose
conclusion is `QUOTIENT R abs rep` with `abs : rty -> qty`, `qty` a
proper type operator applied to distinct tyvars, and feed each
directly to `register_quotient` (its `dest_bare_quotient` +
validation does the rest). The `<tyname>_QUOTIENT` name is a
reliable convention (quotient.sml:606) but shape-matching via
`DB.match`/`DB.theorems` is safer than name matching alone.

### 2.5 What Isabelle does

`typedef_info` (nitpick_hol.ML:573-595): for frac types it
fabricates a synthetic record (:574-580); otherwise it calls
`Typedef.get_info ctxt s` (:581) and repackages
`{abs_type, rep_type, Abs_name, Rep_name, prop_of_Rep,
Abs_inverse, Rep_inverse}` (:588-594). Isabelle's typedef package
maintains that complete indexed registry as theory data, so Nitpick
"harvests" every typedef automatically with zero heuristics;
`is_raw_typedef = is_some oo typedef_info` (:596). Quotients: Lifting
/`Quotient_Info.lookup_quotients` analogously (m4-codata §2.1).
The HOL4-faithful analog is NOT to build a shadow registry but to
reconstruct the same fields from what Theory/DB persist —
`<tyop>_TY_DEF` (complete) + bijections-shape scan (typedefs), and
`QUOTIENT`-shape scan (quotients) — validated through the existing
`register_*` checkers so no unverified data enters the registries.

### 2.6 Harvest design assessment

- Soundness: fully sound — every harvested candidate passes the same
  validation as a manual registration, including the `_TY_DEF`
  cross-check (typedefs) and the abs/rep/QUOTIENT agreement check
  (quotients). A bad scan hit is rejected, not mis-registered.
- Completeness: quotients — complete for all quotient-package types.
  Typedefs — complete for (ty, P); abs/rep found only where a
  bijections-shaped theorem was saved. Known gaps by construction:
  types with derived-only bijection forms; also do NOT harvest types
  with an existing classification (codatatype/datatype/quotient/
  frac) — the registration guards (:2397-2404) enforce this order,
  so harvest must run classification checks first (e.g. `frac` is a
  legit typedef target, but `rat` must be seen as a quotient, and
  `llist`/`lbtree`/`path` as codatatypes even though all have
  `_TY_DEF`s).
- Trigger point: the natural hook is the existing guard path —
  when `unregistered_typedef_reason` fires (ModelFinder.sml:318,
  903), attempt harvest for that specific type before degrading to
  `Unknown`; plus an eager `harvest_registrations ()` entry point.
  Per-type, on-demand harvest keeps DB scans bounded (only the
  offending type's home theory + ancestry need scanning).

### 2.7 Concrete distribution targets for harvest tests

Raw typedefs (commonly built, `<tyop>_TY_DEF` + bijections present):
- `frac` — fracScript.sml:24-29 (`\f:int#int. 0 < SND f`),
  bijections `frac_tybij` :31-35 (abs_frac/rep_frac). Prime target:
  nontrivial predicate, monomorphic.
- `hreal` — hrealScript.sml:322-330 (`hreal_tybij`, abs `hreal`,
  rep `cut`); `metric` — metricScript.sml:78, 94-96.
- `fmap` — finite_mapScript.sml:84; `cart`/`finite_image` —
  fcpScript.sml:171/:43 (note: tyvar-argument types; `cart`'s args
  are distinct tyvars, fine for `validate_registered_type`).
- Negative controls: `num` (numScript.sml:60) — interpreted, must
  not harvest; `sum`/`prod`/`option`/`one` (sumScript.sml:78,
  pairScript.sml:42, optionScript.sml:33, oneScript.sml:58) —
  TypeBase datatypes, classification guard must win; `llist`
  (llistScript.sml:64) — codatatype builtin must win.

Quotients:
- `rat` — ratScript.sml:174-176 (`rat_QUOTIENT`, abs_rat/rep_rat
  over `frac`, relation `RAT_EQUIV`). Interacts with item (d): once
  frac-type registration exists, `rat` must classify as frac, not
  quotient — order matters.
- `real` — realaxScript.sml:29-51 (`real_QUOTIENT`, real_ABS/
  real_REP over `treal`); `hrat` — hratScript.sml:341; `int` —
  integerScript.sml:493. These have deep rep-type chains (real's
  rty involves `hreal` involving `hrat -> bool`) — good "harvest
  succeeds but scope explodes honestly" tests.
- `finite_set` — src/pred_set/src/more_theories/
  finite_setScript.sml:56 (`define_quotient_types`); boss regression
  `quotient_testScript.sml:16,28,37` (mod3 etc.) for theory_tests.

(`state_transformer` is not a typedef: it is a type abbreviation —
no `_TY_DEF`; `sptree` is a TypeBase datatype. Neither is a harvest
target; both make good negative controls if cheap.)

### 2.8 Open questions / owner decisions

- Q1 (owner): harvest trigger — lazy (guard-path, per offending
  type, recommended) vs eager whole-ancestry scan vs both (an
  explicit `Refute.harvest_registrations ()` plus the lazy path).
- Q2 (owner): should lazy harvest results be cached in the session
  registries (they are `ref`s; yes, via the normal `register_*`
  calls) and should a failed harvest cache a negative result to
  avoid rescanning per goal?
- Q3: bijections-theorem discovery — scan `DB.theorems thy` of the
  type's home theory only, or full ancestry? Home theory covers all
  distribution cases found; ancestry-wide scans are expensive.
  Recommend home theory + the theories of the abs/rep constants if
  different, with the guard's `Unknown` message unchanged on miss.
- Q4: quotient discovery by name (`<tyname>_QUOTIENT`) or by shape?
  Recommend shape-matching within the home theory with the name as a
  fast path; name-only would silently miss renamed saves.

---

## 3. (c) `merge_type_vars`

### 3.1 The Isabelle implementation

- Option: default `false` (nitpick_commands.ML:50), negated alias
  `dont_merge_type_vars` (:81), parsed :242, threaded :277;
  params field nitpick.ML:33/:116.
- Table construction: `merged_type_var_table_for_terms thy ts`
  (nitpick_hol.ML:2375-2386): collect all TFrees `(name, sort)` of
  the terms, sort by name (:2384-2385), then fold `add`: a tyvar's
  sort is looked up modulo `Sign.subsort` (:2379); if some table
  entry's sort is a subsort of it, keep the table; otherwise drop
  entries whose sorts it subsumes and add `(S, s)` (:2380-2383).
  Result: one canonical tyvar name per subsort-equivalence cluster —
  the alphabetically first name wins because the fold sees names in
  sorted order.
- Application: `merge_type_vars_in_term thy merge_type_vars table`
  (nitpick_hol.ML:2388-2394) maps every `TFree (_, S)` to the
  canonical `(name, sort)` of the first table entry whose sort is a
  subsort of S; identity when the flag is off.
- Hook: nitpick.ML:255-262 — the table is computed over
  `conj_ts = neg_t :: def_assm_ts @ nondef_assm_ts @ evals @ needs`
  (:257) and the merge applied to all five components (:261-266)
  *before* `hol_context` construction and preprocessing. Purpose
  advertised at the skipped-scope warning (nitpick.ML:889-894):
  "Consider using \"mono\" or \"merge_type_vars\" to prevent this"
  — fewer distinct tyvars = fewer scope blocks = fewer skipped
  scopes.

### 3.2 HOL4 semantics without sorts

HOL4 type variables carry no sorts, so the subsort relation
degenerates to equality of the trivial sort: *all* tyvars fall into
one cluster and the table has exactly one entry — the
alphabetically first tyvar occurring in the goal + assumptions +
evals. `merge_type_vars = true` in HOL4 therefore means: substitute
every type variable in the MF problem by that single tyvar (via
`Type.type_subst`/`Term.inst` over the instance's terms). This is
the faithful specialization, not a deviation — mono.ML itself is
sort-free (m4-mono §12.2) and the Isabelle behavior on an all-
default-sort goal is identical.

### 3.3 Hook point and M4-D1 interaction

- Post-M4, the MF backend consumes the pre-monomorphization
  polymorphic goal (M4-D1, PLAN.md:87; PLAN_M4.md:75, §4 :382-431):
  tyvars become ground scope types with card rows, fused per the
  mono calculus, displayed as fake atoms `a1, a2, ...`
  (Refute_ModelFinder_HOL.sml:221-223;
  Refute_ModelFinder_Model.sml:1626, 1653), and certification
  rf-instantiates fake atoms (PLAN_M4 §4.3; sound for pure tyvars by
  cardinality transfer).
- Faithful hook: in the kodkod backend's per-instance entry, right
  where Isabelle does it — after `prepare_instance_input` and before
  `make_context` (Refute_ModelFinder.sml:300-305): merge tyvars in
  `original` and `eval_terms`, then negate. Everything downstream
  (`ground_types` :332-333, scope blocks, fake atoms, cert) then
  sees one tyvar with no further changes. The option slots into
  `mf_config` (Refute_Core.sml:71-105) with default `false` and an
  updater (the `upd_*` batch mechanism, m4-impl §3 item 8).
- Interaction notes:
  - Scope: with N tyvars merged to one, the tyvar contributes one
    block instead of N (`mono_partition_with` consumers,
    ModelFinder.sml:383-386; blocks per m4-impl §4). Tyvars are
    never fundamentally monotonic (PLAN_M4:411-414), so today each
    unmerged tyvar can only be fused by a calculus success; merging
    is the blunt instrument for when the calculus fails.
  - The skipped-scopes surface: our driver reports only
    "scope limit reached" (ModelFinder.sml:819-821); parity suggests
    extending the message to mention `mono`/`merge_type_vars` as
    nitpick.ML:889-894 does. (PLAN_M4:967 already notes the
    `skipped` warning.)
  - QC backends are unaffected: they receive rf-monomorphized
    instances (`MonoInstances`), and the merge is MF-local, so the
    option belongs to `mf_config`, not the shared config.

### 3.4 Soundness

Merging tyvars is a type instantiation of the (universally
type-quantified) negated conjecture: any model of the merged problem
yields a countermodel of an instance of the original goal, hence a
genuine countermodel of the polymorphic goal. Certification is
unchanged: the merged goal's fake atoms rf-instantiate exactly as in
the single-tyvar M4-D1 path. The converse direction (a countermodel
lost by merging, e.g. one requiring |'a| <> |'b|) is the documented
trade-off — completeness only, matching Isabelle.

### 3.5 Open questions / owner decisions

- Q1 (owner): option name/spelling in `mf_config` and the negative
  alias story (we have no `dont_*` aliases elsewhere — follow the
  existing option surface conventions).
- Q2: canonical-name choice. Isabelle keeps a user-visible tyvar
  name (alphabetically first). Same here (display shows `'a` fake
  atoms); no reserved-prefix name needed since the merged variable
  is still a plain goal tyvar.
- Q3: apply merge to `evals`/`needs` analogs — our instance carries
  `evals` (Refute_Core.sml:121-127); merge must cover them for
  parity (nitpick.ML:257, 265).
- Q4: add the parity hint to the "scope limit reached" reason once
  the option exists (ModelFinder.sml:819-821). Low-risk, recommend
  yes.

---

## 4. (d) The Frac/ersatz representation for `rat`

### 4.1 Isabelle machinery (verified end to end)

Nitpick.thy scaffolding (distro `src/HOL/Nitpick.thy`, identical to
the snapshot):
- `nat_gcd`/`nat_lcm` (Nitpick.thy:122-128).
- Exact constant set (:139-194): `Frac = (\(a,b). b > 0 /\
  coprime a b)` (:139-140); uninterpreted `Abs_Frac : int * int =>
  'a` / `Rep_Frac : 'a => int * int` (:143-144); `zero_frac`
  (:146-147), `one_frac` (:149-150), `num = fst o Rep_Frac`
  (:152-153), `denom = snd o Rep_Frac` (:155-156), `norm_frac`
  (:158-164: sign-normalize, zero => (0,1), else divide by gcd),
  `frac a b = Abs_Frac (norm_frac a b)` (:168-169), `plus_frac`
  (:171-173, lcm-based, `[nitpick_simp]`), `times_frac` (:175-176),
  `uminus_frac` (:178-179), `number_of_frac` (:181-182),
  `inverse_frac` (:184-185), `less_frac` (:187-188),
  `less_eq_frac` (:190-191), `of_frac = of_int (num q) / of_int
  (denom q)` (:193-194). All hidden behind `Nitpick.` (:230-242).
- `number_of_frac` exists but is referenced by neither registration
  block (see below).

nitpick_hol.ML:
- Store: `Data` slot `frac_types : (string * (string * string)
  list) list` (:287-289); `register_frac_type` (sig :141-148, impl
  :606-617), `unregister_frac_type` = register with `[]` (:619-626).
- `is_frac_type` — nullary tyops in the store (:517-519);
  `typedef_info` fabricates the synthetic typedef record
  `rep_type = int * int`, `Abs_Frac`/`Rep_Frac`,
  `prop_of_Rep = Rep_Frac x : Collect Frac` (:573-580); frac types
  get the single constructor `Abs_name` (:972-976); `Frac` and
  `norm_frac` are built-in consts of arity 0 (:391-392).
- Ersatz substitution: `ersatz_table ctxt` appends every frac
  type's association list to the global ersatz table (:1955-1957);
  `unfold_defs_in_term.do_const` rewrites any table hit `s ->
  s'` in place, same type (:1740-1745). So `plus_rat` etc. become
  `Nitpick.plus_frac`, whose `[nitpick_simp]` equations reduce to
  `num`/`denom`/`frac`/`norm_frac` over `int * int`.
- Model reconstruction: `frac_from_term_pair T t1 t2` (:471-477):
  `0/_ -> 0`, `n/1 -> n`, else `n1 / n2`.

Registration sites:
- Rat.thy:1140-1154: `register_frac_type rat [(Abs_Rat, Abs_Frac),
  (zero_rat, zero_frac), (one_rat, one_frac), (plus_rat,
  plus_frac), (times_rat, times_frac), (uminus_rat, uminus_frac),
  (inverse_rat, inverse_frac), (less_rat, less_frac),
  (less_eq_rat, less_eq_frac), (of_rat, of_frac)]`.
- Real.thy:1773-1783: same minus the `Abs_Rat` and `of_rat` rows.

Nut/Kodkod/model plumbing:
- nut_from_term: `Frac -> Cst (Fracs, T, Any)`, `norm_frac ->
  Cst (NormFrac, T, Any)` (nitpick_nut.ML:589-591); rep choice:
  `Fracs` gets `best_non_opt_set_rep_for_type`, `NormFrac` gets
  `Func (R1, Func (R1, Opt (Struct [R1, R1])))` (:851-856).
- Kodkod: reference impl `isa_norm_frac` (nitpick_kodkod.ML:
  220-223); tabulated into `norm_frac_rel` via
  `tabulate_int_op2_2` (:260-262); `to_r`: `Cst NormFrac -> Rel
  norm_frac_rel`, `Cst Fracs -> kk_project_seq (Rel norm_frac_rel)
  2 2` (range projection = the normalized pairs), degenerate rep ->
  `None` (:1014-1017). `norm_frac_rel = (4, ~1)`
  (nitpick_peephole.ML:41, 125).
- Model: in `term_for_atom`'s constructor branch, `Abs_Frac`
  applied to the reconstructed `(t1, t2)` pair becomes
  `frac_from_term_pair (body_type T) t1 t2`
  (nitpick_model.ML:583-594).
- Preproc: `may_use_binary_ints` blocks binary ints when
  `Abs_Frac/Rep_Frac/nat_gcd/nat_lcm/Frac/norm_frac` occur
  (nitpick_preproc.ML:37-51); constructor/selector cancellation
  handles `Rep_Frac (Abs_Frac t)` (:1050-1055).

### 4.2 HolRefute inventory: implemented vs raising

Implemented (M3/M4 landed, currently unreachable):
- Nut `Cst` constructors `Fracs`/`NormFrac` and `Gcd`/`Lcm` exist
  with string forms (Refute_ModelFinder_Nut.sml:22, 105, 146-149)
  and rep-choice cases mirroring Isabelle exactly
  (:1128-1140, commented "M4-only frac path; unreachable").
- Peephole reserves `gcd_rel = (3,~11)`, `lcm_rel = (3,~12)`,
  `norm_frac_rel = (4,~1)` (Refute_ModelFinder_Peephole.sml:47,
  134-138).
- Kodkod has the full reference arithmetic — `isa_gcd`/`isa_lcm`
  (Refute_ModelFinder_Kodkod.sml:379-385), `isa_norm_frac`
  (:387-392) — and the tabulation cases for `gcd_rel`, `lcm_rel`,
  `norm_frac_rel` (:438-446).
- Preproc `binary_int_blockers` already names the planned constants:
  `frac$abs_frac, frac$rep_frac, gcd$gcd, gcd$lcm, refute$nat_gcd,
  refute$nat_lcm, refute$Frac, refute$norm_frac`
  (Refute_ModelFinder_Preproc.sml:109-111).
- HOL.sml has the registry skeleton: `frac_info = {tyop, ersatz}`
  (:367), `frac_registry` (:374), `is_frac_type` (:3067), frac
  clash-guards in all three `register_*` functions (:2090, 2262,
  2400), and `is_data_type` includes frac types (:3069-3072).
- Generic ersatz exists and is exported: `register_ersatz`
  (HOL.sml:3411-3418; Refute.sig:65-67), builtin
  `CARD -> refute$card'` (:3407-3409), consumed via
  `current_ersatz_table` (:3420-3424) into the context's
  `ersatz_table` (mf_context :403).

Missing (raises or absent):
- Kodkod `to_r` raises `m4_translation` for `Gcd`/`Lcm`
  (Kodkod.sml:2261-2266) and `Fracs`/`NormFrac` (:2267-2270) — the
  only Kodkod gap is these four cases (the Isabelle bodies are
  three lines, §4.1).
- No `register_frac_type`: `frac_registry` has no writer, no
  `Refute.sig` export (sig :55-67 lacks it), and
  `current_ersatz_table` does not merge frac association lists
  (unlike nitpick_hol.ML:1955-1957).
- No term-level producers: nothing maps any constant to
  `Cst Fracs/NormFrac/Gcd/Lcm` in `nut_from_term`, because the
  ersatz target constants do not exist.
- refuteTheory Part 3 (refuteScript.sml:42-129) ships only
  `unknown`, `is_unknown`, `safe_The` (:46-48), `card'` (:50-56),
  and unfold/simp lemmas — none of `Frac`, `norm_frac`, `nat_gcd`,
  `nat_lcm`, or the `*_frac` operation suite that
  `binary_int_blockers` anticipates. This is the "§3.4 Frac
  scaffolding" gap: an entire Nitpick.thy:122-194 analog is absent.
- Model side: no `Abs_Frac`-style reconstruction, no
  `frac_from_term_pair` analog (grep over Model.sml: no frac
  references).
- HOL.sml `typedef_info`-style fabrication for frac types (Isabelle
  :573-580) is absent: `typedef_for_type` (:3027-3047) consults only
  the explicit registry, and `registered_constructors` (:3078-3095)
  has no frac branch — a registered frac type currently classifies
  as a data type (:3069-3072) with *no* constructors, which would
  break downstream; the synthetic single-constructor view must be
  added alongside registration.

### 4.3 HOL4 `rat` and `real`

- `frac`: raw typedef over `int # int` with predicate
  `\f. 0 < SND f` (fracScript.sml:24-29), bijections
  `abs_frac`/`rep_frac` (`frac_tybij`, :31-35). Note: NOT the
  coprime-normalized carrier — Isabelle's `Frac` predicate demands
  `b > 0 /\ coprime a b`; HOL4's `frac` only `0 < b`.
- `rat`: quotient of `frac` by `RAT_EQUIV`
  (ratScript.sml:174-176, saved `rat_QUOTIENT`; abs_rat/rep_rat).
  Operations: `rat_0`/`rat_1` (:205-207), `rat_ainv` (:211),
  `rat_minv` (:213), `rat_add` (:217), `rat_sub` (:220), `rat_mul`
  (:223), `rat_div` (:226), `rat_les` (:231), `rat_leq` (:235),
  numerals via `rat_of_num` (:248) + `add_numeral_form (#"q",
  SOME "rat_of_num")` (:250), standard overloads (:268-279).
- `real`: equivalence-type quotient over `treal` (pairs of
  `hreal`), realaxScript.sml:29-51; `hreal` a typedef of Dedekind
  cuts (hrealScript.sml:322-330). Like Isabelle, direct
  quotient/typedef treatment is hopeless for a model finder; the
  frac ersatz is the only plausible route, and Real.thy's ersatz
  list (§4.1) is the template. PLAN.md:707-708 scopes M5 to `rat`
  only ("which remains unregistered by default until then") —
  `Refute_Gen.sml:120` (`named_quotient_types = ["real", "rat"]`)
  is the QC-side acknowledgment of both.

### 4.4 What the HOL4 port needs (shape, per the stubs)

1. refuteTheory Part 3 extension (the anticipated names,
   Preproc.sml:109-111): `refute$nat_gcd`, `refute$nat_lcm`
   (matching Nitpick.thy:122-128), `refute$Frac : int # int ->
   bool`, `refute$norm_frac : int -> int -> int # int`, plus the
   operation suite (`zero_frac/one_frac/num/denom/frac/plus_frac/
   times_frac/uminus_frac/inverse_frac/less_frac/less_eq_frac/
   of_frac` analogs) defined over `frac$abs_frac`/`frac$rep_frac`
   (the blocker list shows the intent to reuse fracTheory's
   bijections as the `Abs_Frac`/`Rep_Frac` pair rather than adding
   uninterpreted constants). Deviation to decide: Isabelle's
   `Abs_Frac/Rep_Frac` are *uninterpreted* and polymorphic; HOL4's
   `abs_frac/rep_frac` are the concrete `frac` bijections with the
   weaker `0 < SND` carrier, so either (i) restate the suite on a
   refute-owned pair of uninterpreted constants (faithful), or
   (ii) target `frac` itself and register `rat` as
   quotient-of-frac + frac-as-frac-type (hybrid, uses the M4
   quotient machinery instead of the ersatz route). Isabelle's
   design deliberately bypasses the quotient: one atom per
   *normalized* pair, no equivalence classes.
2. `register_frac_type {tyop, ersatz}` in HOL.sml writing
   `frac_registry` (record already defined, :367), a `Refute.sig`
   export, merging of frac ersatz lists into
   `current_ersatz_table` (:3420-3424, mirroring
   nitpick_hol.ML:1955-1957), and the synthetic
   typedef/constructor view for frac types
   (`registered_constructors`/`typedef_for_type` branches,
   mirroring nitpick_hol.ML:573-580, 972-976).
3. Nut producers for `refute$Frac -> Cst Fracs` and
   `refute$norm_frac -> Cst NormFrac` (and `gcd$gcd`/`gcd$lcm` ->
   `Gcd`/`Lcm`) in `nut_from_term`, mirroring
   nitpick_nut.ML:589-593; built-in const rows for them
   (HOL.sml:581-614 currently lacks all four).
4. Kodkod `to_r` cases replacing the four `m4_translation` raises
   (Kodkod.sml:2261-2270) with the three-line Isabelle bodies
   (tabulation already present, :438-446).
5. Model postprocessor: `Abs_Frac`-branch + `frac_from_term_pair`
   analog producing `rat` literals — `&n`, `rat_ainv (&n)`, or
   `rat_div` terms via `rat_of_num` numeral syntax
   (ratScript.sml:248-250).
6. The rat ersatz list itself (the `register_frac_type` invocation,
   default-off per PLAN.md:707-708 — an opt-in `Refute` call, not a
   theory-load side effect): map `rat_add/rat_sub/rat_mul/rat_div/
   rat_ainv/rat_minv/rat_les/rat_leq/rat_0/rat_1/rat_of_num`
   following Rat.thy:1144-1153 (`rat_sub`/`rat_div` have no
   Isabelle counterpart rows — Isabelle unfolds minus/divide to
   plus/inverse first; either add `sub_frac`/`div_frac` equations
   or unfold via `refute_unfold` lemmas `rat_sub_addainv`
   (ratScript.sml:220 area) style).
7. Certification interaction (no Isabelle counterpart): a Genuine
   rat countermodel must certify by computeLib evaluation of the
   instantiated goal — rat literals are computable (`ratLib`
   simpsets), but `Refute_Cert`'s substrate must handle `rat`
   ground terms; if not, frac-typed counterexamples degrade to
   Potential. This is the genuinely new soundness surface vs
   Isabelle and needs its own tests.

### 4.5 Open questions / owner decisions

- Q1 (owner): carrier design — faithful uninterpreted
  `Abs_Frac/Rep_Frac` pair in refuteTheory vs reuse of
  `frac$abs_frac/rep_frac` (as the blocker list anticipates) vs the
  quotient-hybrid. The blocker list (Preproc.sml:109-111) suggests
  reuse was already the working plan; note the carrier-predicate
  mismatch (`0 < SND` vs normalized) means `frac`-atoms would not
  be 1-1 with rationals unless the ersatz operations keep values
  normalized (they do — every result goes through
  `norm_frac`/`frac`, only `uminus_frac`-style shortcuts preserve
  normalization by construction, cf. Nitpick.thy:178-179).
- Q2 (owner): `rat` registration ships default-off (explicit
  `Refute.register_frac_type_rat ()`-style call) per PLAN.md:708,
  or flips to default-on once the acceptance sweep passes? Isabelle
  is default-on. Recommend default-on at end of M5 iff the
  soundness corpus (true rat theorems, ExpectNone) is green,
  else keep opt-in.
- Q3: `real` in M5 or deferred? PLAN scopes `rat`; the Real.thy
  ersatz list is a copy-paste once rat works, but certification of
  real literals (non-computable in general) is a real blocker —
  recommend explicit deferral note.
- Q4: numeral display — `frac_from_term_pair` returns `n1 / n2`;
  HOL4 target should probably be `//` (`rat_cons`,
  ratScript.sml:279) or `rat_div` of numerals — pick one for the
  Model postprocessor and pin with goldens.
- Q5: `binary_ints` interplay — the blockers force unary ints
  whenever frac constants occur (Preproc.sml:109-121); the driver
  warning (ModelFinder.sml:338-344) already names "rationals" —
  no work, but the M5 tests should pin it.

---

## 5. (e) Monotonicity of `relation$inv` and `relation$O`

### 5.1 Origin, and what the item can still mean

- PLAN.md:709-711: "Revisit monotonicity handling of relation
  inverse and composition (`inv` and `O`), promoting them only
  after dedicated soundness and scope-fusion coverage."
- History: m4-mono §14 Q4 (m4-mono.md:1037-1047) recommended
  option (a) — relation constants stay unfolded in M4, built-in
  mtypes "as a follow-up keyed to decision 26's M4 note". PLAN_M4
  minor decision 2 (:102-110) adopted that ("`inv`/`O`/`Id` stay
  unfolded in M4 — follow-up keyed to their built-in promotion").
  But PLAN_M4 minor decision 15 (:176-185) then promoted them
  anyway: "`relation$inv`/`relation$O` promotion (Converse/
  Composition are ported and reachable) is done in the same commit
  — free precision, small recognizer cost".
- Current state — the promotion HAS landed, in all three layers:
  - Built-in consts: `relation$TC`, `relation$inv`, `relation$O`
    (Refute_ModelFinder_HOL.sml:599-601) — so preprocessing does
    not unfold them.
  - Nut producers: `inv` -> `Op1 (Converse, ...)`
    (Refute_ModelFinder_Nut.sml:685-688), `O` ->
    `Op2 (Composition, ...)` with the argument-order note "HOL4's
    R1 O R2 applies R2 first" (:690-695).
  - Kodkod translation: Converse (Refute_ModelFinder_Kodkod.sml:
    2339), Composition (:2529-2602).
  - Mono calculus: dispatch (Refute_ModelFinder_Mono.sml:
    1214-1219) to `do_converse` (:1083-1093) and `do_composition`
    (:1095-1108), both built on `relation_mtype` (:1071-1081).
  So the M5 item as literally written ("promoting them only
  after...") is stale in tense: they are promoted; the *coverage
  they were conditioned on* is what M5 owes. Neither review_M4.md
  (F1-F5/C1-C4 — none touch inv/O) nor M4_ACCEPTANCE_SWEEP.md
  mentions them; no soundness doubt was recorded post-landing. The
  item's origin is the PLAN_M4 decision-2 follow-up clause carried
  into PLAN.md §4 before decision 15 landed them early — OPEN
  whether the owner intended a *demotion* until coverage exists or
  (more consistent with decision 15) coverage-only. Recommend
  coverage-only.

### 5.2 What Isabelle does (the ported source)

nitpick_mono.ML `consider_general_equals`/`do_term` constant table:
- `converse` (nitpick_mono.ML:871-879): fresh mono variable x;
  mtype `(ab-set)^x =>Gen (ba-set)^x` where
  `mtype_for_set x T = MFun (mtype_for (pseudo_domain_type T),
  V x, bool_M)`; constraint `V x <> New`.
- `trancl` (:880): `do_fragile_set_operation`.
- `relcomp` (:881-889): fresh x shared across all three set types,
  `(bc)^x =>Gen (ab)^x =>Gen (ac)^x`, `V x <> New` — the paper's
  composition example (m4-mono.md:497-498, paper:724-729).
- `Id` (:869-870): `mtype_for (elem_type T) =>Gen bool`. NOT
  ported: HOL4 keeps no `Id` built-in (`relation$I`?) — the M4
  decision promoted only `inv`/`O` alongside `TC`; `Id` has no nut
  builtin, so mono correctly leaves it to unfolding (mono and
  translation must agree on unfolding, PLAN_M4:108, m4-mono:
  1043-1046).

### 5.3 The curried adaptation — the actual proof obligation

Isabelle's relations are `('a * 'b) set`: one arrow, one annotation
`V x` on the pair domain. HOL4's are curried `'a -> 'b -> bool`:
`relation_mtype` (Mono.sml:1071-1081) produces
`MFun (M_dom, V x, MFun (M_rng, V x, bool_M))` — the *same*
variable on *both* arrows. This is the natural image of the
set-typed rule under currying (a pair-set membership test consumes
both components under one annotation), and it is at least as
constrained as Isabelle's single-arrow version; extra constraints
can only flip verdicts from monotonic to nonmonotonic, which is the
safe direction (same argument as m4-mono §14 Q6, m4-mono.md:
1056-1062). But this equivalence ("curried double-annotation ==
pair-set single-annotation, for the calculus's soundness theorem")
was asserted in the M4 port, not argued against Def 6.3 of the
paper or tested behaviorally. That argument is the "dedicated
soundness" item: either (i) a short written argument in the code
comment citing the paper's constraint semantics for MFun chains, or
(ii) at minimum differential tests showing the port and upstream
agree on the paper's worked examples (the Mono_Nits suite covers 68
assertions, selftest.sml:2350-2356, but those are Isabelle's
generic corpus, not inv/O-specific).

### 5.4 Where mono verdicts bite, and existing vs missing coverage

Consumers of a mono verdict (Refute_ModelFinder.sml):
- Scope fusion: `mono_partition_with is_type_actually_monotonic`
  (:383-386) — mono types share one scope block; a wrong
  "monotonic" verdict skips asymmetric cardinality combinations =
  completeness loss (models remain certified, so no unsound Genuine
  can escape; the exposure is missed countermodels and spurious
  Potential noise via finitization).
- Finitization: `is_type_kind_of_monotonic` (:377-381) feeds
  `finitizable_data_types` (:407-410) — mis-finitization makes
  problems unsound (Potential-only), again cert-guarded.

Existing coverage (unit-level only):
- Mono mtype shapes + nonempty constraints for TC/inv/O:
  `mono_relation_builtin_mtypes` (selftest.sml:2357-2404).
- Nut producer shapes for inv/O/TC/RTC-unfold
  (selftest.sml:1942-1982, 1528-1530).
- Kodkod Converse/Composition translation goldens (M3-era; per
  PLAN_M4:180-183 "translation already ported and golden-tested").
- Generic partition seam: `mf_scope_mono_partition`
  (selftest.sml:1329-1362 per m4-impl §4) — but with
  `fn _ => true`, not the real calculus on relational formulas.

Missing — the concrete M5 deliverable:
1. Calculus-level: `formulas_monotonic` invocations on goals where
   the verdict is *decided by* `do_converse`/`do_composition` —
   positive (paper composition example: mono) and negative (a
   formula where the `V x <> New` constraint forces
   nonmonotonicity), asserted against Isabelle's verdicts on the
   same formulas (extend the Mono_Nits-style table).
2. Scope-fusion end-to-end: an inv/O goal where the calculus fuses
   a tyvar block, pinning (i) the partition
   (`mono_partition_with` with the real calculus), (ii) that a
   countermodel is still found at the fused scope, and (iii) a
   control goal whose countermodel needs asymmetric cards with the
   relation constants present — guarding against over-fusion.
3. Soundness corpus: ExpectNone entries — true theorems over
   `inv`/`O` (e.g. `inv (inv R) = R`, associativity of `O`,
   `inv (R O S) = inv S O inv R` instances at small types) run
   through MF; any Genuine fails the build (the
   `mf_mutual_soundness_corpus` pattern, selftest.sml:11380-11400).
4. Genuine-side: refutable inv/O goals (e.g. `R O S = S O R`,
   `inv R = R`) with certified Genuine expectations, covering the
   argument-order deviation (Nut.sml:692-694) — an order bug would
   produce wrong (uncertifiable) witnesses, visible as Potential
   pollution.

### 5.5 Open questions / owner decisions

- Q1 (owner): interpret the PLAN item as coverage-only (keep the
  landed promotion, add §5.4's four test layers) vs demote-first
  (drop HOL.sml:600-601 + Mono dispatch until tests exist).
  Recommend coverage-only: demotion would also have to touch nut/
  Kodkod goldens, and no defect is on record.
- Q2: write down (code comment in Mono.sml near
  `relation_mtype`) the curried-adaptation soundness argument
  (§5.3), citing the paper section the M4 port relied on — or
  decide the differential tests suffice.
- Q3: `Id` — leave unfolded permanently (no nut builtin, PLAN_M4:
  108) or promote alongside for parity with nitpick_mono.ML:869-870?
  Leaving unfolded is self-consistent; promotion would require a
  nut/Kodkod `Id` builtin that M4 never planned. Recommend leave,
  and note it in the parity table.
