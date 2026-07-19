# M4 driver research: incremental multi-model, `need`, `whack`, `total_consts`, and remaining driver deltas

*Date: 2026-07-19.*

*Method: direct line-by-line reads of the stable Isabelle2025-2
snapshots `.agent-files/source/nitpick.ML` (multi-model core 240–608,
609–935 re-read in full), `kodkod.ML` (860–1092 in full),
`kodkod_sat.ML` (all 99 lines), `nitpick_hol.ML` (whack/total_consts
region 1650–1770 plus targeted greps), `nitpick_preproc.ML`
(1236–1290), `nitpick_kodkod.ML` (320–424, 1515–1614, 1737–1898),
`nitpick_nut.ML` (455–695 targeted), `nitpick_scope.ML` (105–145),
`nitpick_model.ML` (895–925 targeted); the Kodkodi 1.5.7 component
itself (`$HOME/.local/opt/Isabelle2025-2/contrib/kodkodi-1.5.7`:
`manual/kodkodi.tex` 127–172, `src/Kodkodi.java` 60–240,
`src/Kodkodi.g` 685–795) for the `-solve-all`/`-max-solutions` ground
truth; and, on the HOL4 side, full reads of
`src/HolRefute/Refute_ModelFinder.sml` (695 lines) and targeted reads
of `Refute_Forl.sml`, `Refute_ForlSat.sml`, `Refute_Core.sml`,
`Refute_ModelFinder_{HOL,Kodkod,Nut,Scope,Model}.sml`. Baselines
treated as verified: `m3-driver.md`, `m3-forl-kodkod.md`,
`m3-kodkod-translation.md`, `m3-scope-rep-nut.md`, PLAN.md §2.2/§4,
PLAN_M3.md §3 decisions 2 and 31. All line references are exact
against these copies; anything not verified is explicitly flagged.*

## Table of contents

1. [Incremental multi-model search](#1-incremental-multi-model-search)
2. [`need`](#2-need)
3. [`whack`](#3-whack)
4. [`total_consts`](#4-total_consts)
5. [Remaining driver odds and ends for M4](#5-remaining-driver-odds-and-ends-for-m4)
6. [Current-implementation gap map](#6-current-implementation-gap-map)
7. [Open design questions](#7-open-design-questions)

---

## 1. Incremental multi-model search

### 1.1 Driver-side gating: `incremental` and solver forcing

`nitpick.ML`:

- `incremental = Int.max (max_potential, max_genuine) >= 2` (426).
- Solver forcing (427–438): a user-chosen solver that is not in
  `Kodkod_SAT.configured_sat_solvers true` while `incremental` is
  replaced by `"SAT4J"` with the warning `An incremental SAT solver
  is required: "SAT4J" will be used instead of <solver>` (432–434);
  `sat_solver = "smart"` resolves via
  `Kodkod_SAT.smart_sat_solver_name incremental` (438). Verbose
  print of the configured (incremental) solvers (439–447).
- `original_max_potential`/`original_max_genuine` are saved before
  the batch loop (267–268) purely so the terminal verdict can detect
  "found nothing at all" / "found only potential" (903–916).

### 1.2 The counters through `solve_any_problem` (690–784), exact

State 4-tuple `(found_really_genuine, max_potential, max_genuine,
donno)`; both maxes clamped `>= 0` on entry (694–695);

```
max_solutions = max_potential + max_genuine
                |> not incremental ? Integer.min 1          (698–699)
```

so with maxes > 1 a single Kodkodi invocation is asked for up to
`maxP + maxG` models *total across the batch* (§1.7 verifies that
`-max-solutions` is a global budget). `max_solutions <= 0` returns
immediately (701–702).

Case analysis on `KK.solve_any_problem … max_solutions` (704–783):

- `Normal ([], unsat_js, s)` (706–708): all checked problems UNSAT;
  counters unchanged; caller proceeds to next batch.
- `Normal (sat_ps, unsat_js, s)` (709–777): `sat_ps` is an
  `(index, raw_bound list) list` in output order and **may contain
  the same problem index several times** — one entry per
  `---OUTCOME---`/`---INSTANCE---` block that `-solve-all` produced
  for that problem (§1.6). Partition into `lib_ps` (unsound) /
  `con_ps` (sound) by `#unsound o snd o nth problems o fst`
  (711–712); UNSATs and sat-*unsound* indices are marked checked
  (714) in both branches.
  - **No sound model** (`null con_ps`, 716–753): print
    `take max_potential lib_ps` as potential models (718–721; the
    `filter ((= SOME true) o snd)` promotion filter is dead —
    verified in m3-driver Q4). Counter arithmetic (724–727):
    `num_genuine = 0` always, `max_genuine` unchanged,
    `max_potential -= length lib_ps` — note the decrement uses the
    **full** `lib_ps` length, not the `take`n prefix, so a Kodkodi
    over-delivery (more unsound models than `max_potential`) drives
    the counter negative; the entry clamp (694) restores 0 on the
    recursion. If `max_genuine <= 0`, done (729–730). Otherwise
    `co_js` pruning (§1.3), drop
    `bye_js = sat indices ∪ unsat_js ∪ co_js` (743–746), drop *all*
    unsound problems if `max_potential <= 0` (747–748), recurse with
    `first_time = false` (750–751). This branch recurses without a
    `first_time` limit — it keeps re-solving the shrinking batch
    until sound models appear, everything is UNSAT, or the genuine
    budget dies.
  - **Some sound model** (754–777): print `take max_genuine con_ps`
    as (quasi-)genuine (756–758); `max_genuine -= length
    genuine_codes` (759) — here the decrement *is* by the taken
    prefix; `found_really_genuine ||= exists fst genuine_codes`
    (760–761). Then `if max_genuine <= 0 orelse not first_time`
    return `(found_really_genuine, 0, max_genuine, donno)` (763–764)
    — sound-model harvesting is limited to **two rounds per batch**
    (the initial call plus one recursion). Otherwise drop
    sat + unsat + *all* unsound problems, force
    `max_potential := 0`, recurse `first_time = false` (766–775):
    once any genuine model exists, potential hunting in the batch is
    abandoned for good.
- `TimedOut unsat_js` (778–779): mark checked, raise
  `Timeout.TIMEOUT` (caught at 930–932: `potential` if
  `met_potential > 0` else `unknown`).
- `Error (s, unsat_js)` (780–783): mark checked, `donno + 1`.

Where the extra models actually come from: within one invocation a
problem yields multiple `sat_ps` entries (SAT-level enumeration,
§1.6–1.7); across recursions only *other problems of the same batch*
are re-solved (every recursion removes all sat indices from
`problems`, 743–746, 767–770 — a SAT problem is never resubmitted);
across batches `run_batches` continues while `max_genuine > 0` (923).

### 1.3 Interplay with sound/unsound pairs and `co_js` when maxes > 1

- Problem generation per scope stays gated by the *live* counters
  (`run_batch`, 823–825): sound problem iff `max_genuine > 0`,
  unsound iff `max_potential > 0`, sound immediately before its
  unsound sibling; `rev problems` (857) restores adjacency at
  indices (j, j+1). With both maxes > 1 this is unchanged — there
  are still at most two problems per scope; the multiplicity lives
  entirely in `max_solutions`.
- `co_js` (732–748): for each UNSAT index `u`, if the *preceding*
  problem has a `scopes_equivalent` scope, it is the sound sibling
  of an UNSAT unsound problem and is dropped unsolved ("most
  probably can't be satisfied themselves", comment 733–735). With
  maxes > 1 this fires on every liberal-branch recursion, so a batch
  whose unsound halves die early sheds the sound halves without
  solving them, exactly as in the single-model case.
- Asymmetric budget exhaustion: `max_potential` hitting 0 while
  `max_genuine > 0` drops all unsound problems from the batch
  (747–748) and, per §1.2, later batches simply stop generating
  unsound problems (825). Conversely `max_genuine` hitting 0 ends
  the entire search — `run_batches` discards the remaining batches
  (`if max_genuine > 0 then batches else []`, 923); leftover
  potential budget never keeps the search alive.
- After the first genuine model, `max_potential := 0` (773) — the
  potential budget is only spendable *before* any genuine model
  exists.

### 1.4 Termination

Each recursion of `solve_any_problem` strictly shrinks `problems`:
`bye_js` always contains every sat and unsat index of the call, and
the recursion is only reached when `sat_ps <> []`. Base cases:
`max_solutions <= 0` (701), `Normal ([], …)` (706), the branch
returns at 729–730 / 763–764, `TimedOut`/`Error`. The batch loop is
bounded by `length batches`; `check_deadline` fires per generated
problem (813) and Kodkodi receives the remaining wall-clock
(§1.6/kodkod.ML:980–987), so the deadline bounds everything else.

### 1.5 How multiple models are reported

Upstream *streams*: each model is printed immediately by
`print_and_check_model` (610–689) as it is harvested — "Nitpick
found a [potentially spurious | | quasi genuine] counterexample for
<scope>:" (633–644) — and only the final outcome *code* is a single
value (`genuine`/`quasi_genuine` when any sound model was printed,
per `found_really_genuine`, 917–920; `potential` when only unsound
ones were, 908–916). There is no aggregation, no deduplication of
models across scopes, and no per-model return value (the second
component of `print_and_check_model`'s result is always `NONE`, 688).
The HOL4 M3 driver already deviates by *accumulating*
`counterexamples : counterexample list` and returning them all in
one `Counterexample` outcome (Refute_ModelFinder.sml:286, 344–349,
593–611) — the natural multi-model report shape; nothing structural
changes for M4 beyond the counters.

### 1.6 `kodkod.ML`: `solve_all`, reindexing, output format

`uncached_solve_any_problem` (kodkod.ML:962–1057):

- `solve_all = max_solutions > 1` (983); command line always passes
  `-max-solutions <max_solutions>` and adds `-solve-all` iff
  `solve_all` (1016–1017). One `.kki`, one invocation for the whole
  batch (992–995, 1013–1021).
- Trivially-false problems are pre-filtered into `triv_js`
  (968–971); a formula-`True` problem short-circuits the batch to
  itself (964–966). `reindex = fst o nth indexed_problems` (972)
  maps Kodkodi's 1-based `*** PROBLEM k` positions (k−1 after
  parsing, 943–945) back to original batch indices, applied to both
  sat pairs and unsat lists (1040); `js = triv_js @ nontriv_js`
  (1041).
- Parser (899–949): `read_next_problems` splits on
  `"*** PROBLEM "` (899, 936–947); within a problem section
  `read_next_outcomes` (915–934) **loops**, consuming every
  `---OUTCOME---` block until the next problem marker (guard
  917–919); each `…SATISFIABLE` outcome reads the following
  `---INSTANCE---` section (928–929, 907–913) and conses
  `(j, instance)` — so `n` solutions of one problem appear as `n`
  repetitions of the OUTCOME/INSTANCE pair under a single PROBLEM
  header, and as `n` entries with equal index in `Normal`'s sat
  list. UNSATISFIABLE appends `j` to the unsat list (926–927); an
  unknown outcome raises `SYNTAX` (930–932).
- Cache: single slot keyed on `(max_solutions, problems)` with
  `problems_equivalent` (1059–1088) — `max_solutions` is part of the
  key, so flipping maxes between runs cannot serve a stale
  single-model outcome.

### 1.7 Kodkodi ground truth: `-solve-all` / `-max-solutions`

Verified in the component (kodkodi-1.5.7):

- Manual (`manual/kodkodi.tex:127–129, 170–172`): `-solve-all`
  "Output all solutions for each problem"; `-max-solutions`
  "Maximum number of solutions to generate (default: ∞)".
- `src/Kodkodi.java:215–217, 233–239`: defaults
  `solveAll = false`, `maxSolutions = Integer.MAX_VALUE`.
- `src/Kodkodi.g:691–731`: per problem, when `solveAll`, Kodkodi
  calls **`solver.solveAll(formula, bounds)`** — Kodkod's
  incremental solution iterator — and collects up to a *local* copy
  `k = maxSolutions` of SAT solutions (697–707). The exclusion of
  already-found models therefore happens **inside Kodkod at the SAT
  level** (the solution iterator of an incremental SAT solver);
  nothing at the `.kki`/formula level excludes previous models, and
  the ML side never adds blocking constraints.
- `src/Kodkodi.g:723–731, 774–791`: the shared `maxSolutions` field
  is additionally decremented per emitted SAT solution under
  `synchronized` — the budget is **global across all problems of
  the input**; when it reaches 0, `exit` is set, output stops after
  the current solution, the configured per-problem `delay` is slept
  once more, and the process exits with code 0. This is why
  nitpick's `max_solutions = maxP + maxG` per invocation is the
  right total: the batch run ends as soon as that many models were
  printed, no matter how they distribute over problems.
- Consequence verified against §1.2: `take max_potential`/
  `take max_genuine` on the ML side are still necessary — Kodkodi's
  budget is solution-global, but a batch can return, say, 3 unsound
  models when only 2 potential slots remain.

### 1.8 The incremental-SAT requirement — which solvers

`kodkod_sat.ML`: `datatype mode = Batch | Incremental` (22).
`static_list` (34–51) marks as `Incremental`: `SAT4J` (47),
`SAT4J_Light` (48), `MiniSat_JNI` (51); as `Batch`:
`Lingeling_JNI` (49), `CryptoMiniSat_JNI` (50). Gating
(`dynamic_entry_for_info`, 64–74): Java/JNI internal solvers are
excluded when `incremental andalso mode = Batch` (65, 67); JNI
additionally requires `KODKODI_JAVA_LIBRARY_PATH` (68–69); **every
external solver is excluded outright when incremental**
(`dynamic_entry_for_info _ true _ = NONE`, 74). So the
incremental-capable set is exactly {SAT4J, SAT4J_Light, MiniSat_JNI}
— *not* SAT4J only; the claim "incremental SAT (SAT4J)" in PLAN §2.2
item 6 is the default, not the whole set. `configured_sat_solvers` /
`smart_sat_solver_name` are `map fst`/`fst o hd` of
`dynamic_list Time.zeroTime incremental` (76–80) — smart picks the
*first configured entry in static_list order*, which under
`incremental = true` is always SAT4J (externals gone, the two batch
JNIs gone, SAT4J is the first survivor at position 8).

### 1.9 What the M3 HOL4 implementation already handles

The **bridge is complete** for multi-model:

- `Refute_Forl.uncached_solve_any_problem` (Refute_Forl.sml:
  1443–1525): `solve_all = max_solutions > 1` (1464), argv
  `-solve-all` iff solve_all plus `-max-solutions` always
  (1485–1491), trivially-false prefilter + `True` short-circuit
  (1446–1460), `reindex` applied to solutions and unsat lists
  (1461, 1502–1504), exit codes 0/2/130 (1514–1520), child kill on
  the exception path (1425–1435).
- Parser (1125–1200): `read_next_outcomes` loops per problem
  exactly like upstream (1145–1168) — repeated OUTCOME/INSTANCE
  blocks for one problem already parse into repeated `(index,
  instance)` pairs. Verified against upstream 915–934: same guard,
  same suffix tests.
- Cache keyed on `(max_solutions, problems)`
  (1527–1574) — multi-model-safe.
- `Refute_ForlSat`: `mode = Batch | Incremental` with the same five
  internal entries (10, 54–61; `MiniSat_JNI` gated on the
  `libminisat` artifact per M3-D7); `dynamic_entry` excludes
  batch-mode solvers and all externals under `incremental`
  (127–147); `configured_sat_solvers incremental` works (152–153).
  **Gap**: `smart_sat_solver_name _ = "SAT4J"` is hardwired and
  ignores its argument (155) — upstream is first-configured-entry
  (§1.8); see Q1.

The **driver is degenerate by design** (PLAN_M3 §3 decision 2):

- `original_max_potential`/`original_max_genuine` clamped via
  `Int.min (1, …)` (Refute_ModelFinder.sml:291–295), and
  `genuine_only` maps to `max_potential = 0` (292).
- `max_solutions = Int.min (1, max_potential + max_genuine)`
  (359) — the unconditional M3 form of upstream's
  `not incremental ? Integer.min 1` (699).
- No `incremental` value is computed anywhere; `actual_solver`
  always resolves smart as non-incremental
  (Refute_ModelFinder.sml:165–169) and never forces/warns.
- Config guard: `max_potential`/`max_genuine` > 1 raise
  `"not implemented until M4"` (Refute_Core.sml:524–527,
  `validate_mf_config`), pinned by selftest.sml:3926–3927.
- Everything else of the multi-model shape is already live and
  exercised at maxes = 1: sound/unsound pair generation gated on the
  counters (529–531), `co_js` (413–427, with two extra safety
  guards vs upstream: index bounds and an explicit
  `#unsound` check on the UNSAT member), `bye` dropping + unsound
  filtering (428–436), the two-round `first_time` guard (454),
  batch continuation on `max_genuine > 0` (550), the verdict
  tetrachotomy (595–611), timeout-with-potential (619–630).
- One deviation that becomes *load-bearing* at maxes > 1: the HOL4
  driver certifies each reconstructed model inline (§3.8 of
  PLAN_M3; Refute_ModelFinder.sml:318–350), and in the
  liberal-only branch **certified unsound models count against
  `max_genuine`, uncertified ones against `max_potential`**
  (396–403) — the live replacement for upstream's dead promotion
  filter (718–727). With maxes > 1, genuine_count can exceed 0
  here, unlike upstream where it is provably always 0. The
  accounting shape matches upstream's
  (`max_genuine - num_genuine` / `max_potential - (n - num_genuine)`,
  725–727) so lifting the clamps requires no restructuring, but the
  branch semantics must be re-derived for tests (a certified
  potential model can now terminate the genuine search).
- Deviation/bug: in the sound-SAT branch the HOL4 driver never
  calls `update_checked` (444–468), whereas upstream marks
  `unsat_js @ map fst lib_ps` checked in *both* branches (714).
  Cost: `scopes_checked` under-counts in the excipit-style
  accounting when a batch mixes sound hits with UNSATs. Cheap fix
  while touching this code for M4.

**M4 to-do list for (a), complete:**
1. Drop the two `m4_error` guards (Refute_Core.sml:524–527).
2. Remove the driver clamps (Refute_ModelFinder.sml:291–295 →
   upstream 267–268 semantics; 359 → `not incremental ?  min 1`).
3. Compute `incremental` (426) and port solver forcing + the
   verbose configured-solvers print (427–447); fix
   `smart_sat_solver_name` (Q1).
4. Hoist `update_checked` to cover the sound branch (714).
5. Selftest: a three-solution incremental corpus case (the JNI
   preflight already solves a 3-solution problem raw —
   PLAN_M3 §13.2; now an end-to-end `max_genuine = 3` case with
   distinct reported bindings, plus a `max_potential > 1` case on
   an essentially-existential goal).

## 2. `need`

### 2.1 Option surface and threading into `hol_ctxt`

`need` parses as a raw term list
(`lookup_term_list_option_polymorphic "need"`,
nitpick_commands.ML:248, accepted via 99); `needs : term list option`
in params and `hol_ctxt` (nitpick.ML:39, 122; nitpick_hol.ML:29,
261). The terms the user supplies are **ground constructor values**
of datatypes in the goal ("needed values"): only subterms of the
form constructor-applied-to-needed-values are consumed downstream
(§2.4); anything else is silently inert. `NONE` (the default) means
no needed-value reasoning at all — upstream has a placeholder
`(* FIXME: Implement inference. *)` for the `NONE` case
(nitpick_preproc.ML:1283), i.e. automatic inference of needed values
was planned and never built.

Driver threading (nitpick.ML): need terms join `conj_ts`
(256, rebuilt 266 after `merge_type_vars` maps over them, 265), so
they participate in free-variable collection (`real_frees`, 298),
the schematic-tyvar rejection (299–300), and monomorphization
context generally.

### 2.2 Preprocessing of need terms

`preprocess_formulas` (nitpick_preproc.ML:1279–1283):

```
val need_ts =
  case needs of
    SOME needs =>
    needs |> map (unfold_defs_in_term hol_ctxt #> do_middle false)
  | NONE => []
```

i.e. need terms get definition unfolding and the *middle* passes
(binarize/uncurry/box, 1261–1264) but **not** `do_tail` — crucially
not `destroy_pulled_out_constrs`, so constructor applications
survive into the nut layer where `nut_from_term`'s `do_construct`
turns a saturated constructor into
`Construct (sel ConstNames, T, Any, args)` (nitpick_nut.ML:463–470).
They are returned as the third component `need_ts` (1287).

### 2.3 Driver per-scope threading

- `need_us = need_ts |> map (nut_from_term hol_ctxt Eq)` (331);
  included in `add_free_and_const_names` (332–333), so selector
  relations for datatypes mentioned *only* in need terms exist.
- Per scope (problem_for_scope): rep choice
  `choose_reps_in_nut scope unsound rep_table false` over need_us
  (497–498), renaming to `FreeRel`s (512) — after which the
  `Construct` nuts have `FreeRel` selector heads, the shape §2.4
  matches on. The need nuts are *not* part of the emitted formula
  (513–515 builds it from nondef/def only); they exist solely to be
  interrogated by the bounds/axioms code:
- `need_vals = map (fn dtype => (typ, needed_values_for_data_type
  need_us ofs dtype)) data_types` (536–539); `bound_for_sel_rel ctxt
  debug need_vals data_types` (540–541);
  `declarative_axioms_for_data_types hol_ctxt binarize need_us
  need_vals datatype_sym_break bits ofs kk rel_table data_types`
  (542–544).

### 2.4 `needed_values_for_data_type` — pinning values to atoms

nitpick_kodkod.ML:1559–1590. Type
`need_vals : (typ * (nut * int) list option) list` per scope. For
one datatype spec `{typ, card, constrs}`: fold over the need nuts;
for each sub-nut `Construct (FreeRel …sel s… :: _, T, _, us)` with
`T = typ`, recurse into arguments first (bottom-up), then allocate
the next free atom index `j ∈ [delta, delta+epsilon)` of that
constructor's block from the `loose` pool, recording
`(u, j0 + j)` in `fixed` (1563–1586). Deduplication is by nut
equality via `AList.lookup … fixed u` (1568–1569). Result
`SOME fixed` (in discovery order, 1589) or **`NONE` when the
constructor's atom range is exhausted** — more needed values of one
constructor than `epsilon - delta` slots (1579–1583).

So: each user-supplied ground constructor value (and every
constructor sub-value of it) is assigned a *fixed, concrete atom* of
its datatype's universe — an exact partial instance welded into the
scope before solving.

### 2.5 Bound tightening (`bound_for_sel_rel`, 338–422)

With `T1_need_vals = needed_values need_vals T1` (346; `[]` when the
option is off — `needed_values` defaults NONE→`these`→`[]`, 328–329):

- `complete_need_vals = (length T1_need_vals = card)` (351) — every
  atom of the type is a pinned needed value;
  `all_values_are_needed` is the same test per dtype (331–332).
- `my_need_vals` = the pinned values built by *this* selector's
  constructor, split from `other_need_vals` by `is_sel_of_constr x`
  (334–336, 352–353).
- `exact_bound_for_perhaps_needy_atom j` (356–371): if atom `j` is a
  pinned value of this constructor, and its `n`-th argument is
  itself a pinned value of the selector's range type, the selector's
  tuple set at `j` collapses to the **exact singleton**
  `TupleAtomSeq (1, arg_j)` — the strongest effect: sel edges of
  needed values become constants, not search space.
- `bound_tuples upper` (383–398): with no need values, the plain
  upper bound (constructor block × range upper bound) and empty
  lower bound as before; with need values, the tuple set is built
  atom-by-atom over `my_need_vals` (when complete) or the whole
  block minus `other_need_vals`' atoms (395–396 — atoms pinned to
  *other* constructors are excluded from this constructor's
  discriminator/selector bounds entirely), each via
  `tuple_perhaps_needy_atom` (375–382) which uses the exact
  singleton where known, else the rep upper bound (or `TupleSet []`
  in lower-bound mode).
- Bound emission (400–419): discriminators of a dtype whose values
  are all needed lose their lower-bound slack — `[bound_tuples
  true]` without the leading `TupleSet []` (404–407), i.e. the
  discriminator becomes **exactly bounded**; a constructor that is
  complete-need but contributes none of the values gets
  `[TupleSet []]` — statically empty (400–402); selector relations
  keep the acyclicity cycle-breaking alternative for self-recursive
  types (409–417) unchanged.

### 2.6 Axioms

`declarative_axioms_for_data_types` (1881–1895) adds, per scope:

- `needed_value_axioms_for_data_type` (1592–1595, called 1890): for
  each `(T, SOME fixed)`, one Kodkod equation per pinned value —
  `atom_equation_for_nut ofs kk (u, j)` (1550–1557) translates
  `DefEq (RelReg dummy, u)` and rewrites the LHS to `KK.Atom j`,
  yielding `Atom j = <encoding of u>`; nat-like datatypes skip
  (1594, their values are already fixed by the tabulated encoding).
  For `(T, NONE)` — pinning failed, §2.4 — the axiom list is
  **`[KK.False]`** (1592): the scope is made unsatisfiable rather
  than raising; the enumeration moves on to larger cards. This is
  `need`'s only "failure" behavior; there is no user-facing error
  for malformed need terms anywhere (non-constructor terms simply
  never match `aux`'s pattern, 1563/1587).
- Datatype sym-break exclusion: `sym_break_axioms_for_data_types`
  filters out any dtype that occurs in a needed value
  (`is_data_type_in_needed_value`, 1737–1739, applied 1754–1756) —
  symmetry breaking would contradict the fixed atom assignments.
- SUA shortcuts when *all* values of a dtype are needed
  (`all_values_are_needed`): selector axioms are emitted as direct
  per-atom function constraints (1780–1783), uniqueness axioms are
  dropped (1842–1843), partition axioms are dropped (1862–1863) —
  the pinned equations subsume them.
- Porting hazard note: `sel_axioms_for_data_type` (1821–1824)
  declares its parameters in the order `… kk rel_table need_vals`
  but its caller (1874) and callee (1792) use `… kk need_vals
  rel_table` — a double swap that cancels out. Verified consistent;
  port with sane names.

### 2.7 Display / model interaction / errors

`nitpick_model.ML` only carries `needs` through the `hol_ctxt`
re-pack for the fake printing context (904–921); reconstruction does
not treat needed values specially — they surface as ordinary atoms
(now guaranteed present in the subterm-closed universe). No
error path exists (§2.6); the practical semantics is "make these
values representable and force them into the model's universe".

### 2.8 M3 state and the M4 gap

Per PLAN_M3 §3 decision 31, the hooks were ported with
`need_us = []` hard-wired, and this is exactly what the code does:

- `Refute_ModelFinder_Kodkod.sml` has the full `need_values` type
  (122), `needed_values`/`all_values_are_needed` (509–516), and a
  **complete port of the `bound_for_sel_rel` machinery** including
  `exact_bound_for_needy_atom`, complete/other splitting, and the
  emission variants (553–661) — verified branch-for-branch against
  upstream 338–422.
- The SUA shortcut branches exist in the axiom helpers
  (sel: 1216–1221; uniqueness: 1279; partition: 1301).
- But `declarative_axioms_for_data_types` (1332–1344) takes **no
  need arguments**: it builds `need_values = empty_need_values
  data_types` internally (1329–1330, all `SOME []`, with the
  decision-31 comment at 1335–1336), and `assemble_problem_once`
  likewise uses `empty_need_values` for the sel bounds
  (2835–2837). `assembly_params` (2748–2760) has no
  `need_us` field.
- **Missing entirely** (grep-verified): the pinning function
  (`needed_values_for_data_type`), `atom_equation_for_nut`,
  `needed_value_axioms_for_data_type`, and the sym-break
  `is_data_type_in_needed_value` filter (the HOL4
  `sym_break_axioms_for_data_types`, 1174–1191, has the card/arity
  filters but no need filter).
- Driver: need terms are not preprocessed (`MFP.preprocess_formulas`
  returns a 4-tuple without `need_ts`,
  Refute_ModelFinder.sml:249–251), not nut-converted, not in the
  name extraction (254–257). Config field `need : term list option`
  exists with updater (Refute_Core.sml:105, 186, 627) but `SOME _`
  raises the M4 guard (523).
- Nut prerequisite verified present: `do_construct` exists and
  fires for saturated constructor heads
  (Refute_ModelFinder_Nut.sml:513, 702–703).

**M4 to-do list for (b), complete:** preproc returns `need_ts`
(unfold + do_middle only); driver converts (`Eq`), includes in name
extraction, choose_reps + rename per scope; add `need_us`/`need_vals`
to `assembly_params` and thread into `bound_for_sel_rel` (replace the
`empty_need_values` at 2835) and `declarative_axioms_for_data_types`;
port `needed_values_for_data_type` + `atom_equation_for_nut` +
`needed_value_axioms_for_data_type` + the sym-break need filter;
drop the config guard; tests (a pinned-value model, a
`KK.False`-overflow scope, sym-break suppression).

## 3. `whack`

### 3.1 Semantics — verified

`whack` is a term list (nitpick_commands.ML:241, key accepted 99),
`whacks` in `hol_ctxt` (nitpick.ML:32, 285; nitpick_hol.ML:23, 255).
Its **entire implementation** is two match sites inside
`unfold_defs_in_term` (nitpick_hol.ML:1662–1731 + 1740–1745):

- `do_const` (1740–1742): a constant whose head matches a whack
  entry is replaced by
  `Const (unknown, fastype_of1 (Ts, t))` where `t` is the **whole
  application** — the constant and all its arguments vanish and the
  application is replaced by `unknown` at the application's type.
- the `do_term` catch-all (1728–1731): reached only for `Free`/`Var`
  atoms (Const/Bound/Abs/comb are matched earlier, 1719–1727) —
  a whacked free variable becomes `unknown` at its type.

So the answer to "replaces terms with unknown?" is **yes, but only
terms whose *head* is a constant, and atomic frees/vars** — a whack
entry that is itself a compound application can never match (the
traversal never tests a full application against the list; the
`aconv` fallback in `term_match` is unreachable for applications).
Matching is `term_match thy` (nitpick_hol.ML:466–469):
constants via `const_match` = name + **type-instance** match
(polymorphic whack entries hit all instances), frees via
shortest-name + type-instance, everything else `aconv`.

`unknown` is Nitpick.thy's unspecified constant; its nut is
`Cst (Unknown, T, Any)` (nitpick_nut.ML:583).

### 3.2 Verdict interplay — verified: no degradation

`whacks` appears **nowhere** in the genuineness formula (628–631) or
the "Try again with" table (655–666) — grep-verified: the only
`whack` sites in nitpick.ML are the record fields (32, 115, 207,
285). Soundness is preserved structurally, not by verdict
downgrade: `Cst Unknown` participates in the three-valued layer —
at boolean under a polarity rep it becomes
`False` at `Pos` / `True` at `Neg` (nitpick_nut.ML:741), i.e. a
formula containing a whacked subterm only counts as satisfied in the
sound problem when its truth does not depend on the whacked part
(Kleene semantics; same mechanism as `Op1 Finite`'s conservative
treatment, m3-kodkod-translation). A model of the sound problem is
still a genuine countermodel of the original — hence no
`genuine_means_genuine` conjunct. There is also no warning when a
whack matched; the only observable difference is `unknown` values in
the model display.

Effect on certification (HOL4-specific): a whacked goal usually
reconstructs bindings fine, but the *instantiated goal* still
contains the original constant (whacking happens during unfolding,
not in the user's term), so EVAL-certification remains meaningful
and is the stronger check.

### 3.3 M3 state and the M4 gap

Already implemented, guarded off:

- `mf_context` carries `whacks` (Refute_ModelFinder_HOL.sml:233,
  populated from `#whack mf` at 1765). `unfold` checks it at both
  upstream-corresponding sites: atoms (1618) and constants (1708–
  1710, replacing the full application with
  `unknown_value (type_of (list_mk_comb (constant, arguments)))` —
  same whole-application semantics as upstream 1741–1742).
  `unknown_value` (1113) builds the reserved `unknown` element.
- Deviation: matching is `Term.aconv` (1600) — exact term identity —
  not upstream's type-instance `term_match`. Since MF goals are
  monomorphic post-front-end, instance matching only matters for
  whacking a polymorphic constant across *different* instances in
  one goal; see Q3.
- Config: `whack : term list` field + updater exist
  (Refute_Core.sml:104, 185, 626); non-empty raises the M4 guard
  (522).

**M4 to-do list for (c), complete:** decide the matching relation
(Q3), delete the guard, add tests (whacked constant produces a model
with `unknown`; verdict stays Genuine-eligible; whacked-free-var
case). No verdict or hint work — upstream has none.

## 4. `total_consts`

### 4.1 Full semantics — the three consumers

`total_consts : bool option` (smart = NONE; nitpick_commands.ML:55,
247; negation `partial_consts`, 86).

1. **Rep choice** (the main effect). Per scope,
   `effective_total_consts = case total_consts of SOME b => b
   | NONE => forall (is_exact_type data_types true) all_Ts`
   (nitpick.ML:465–468) — "smart" resolves to *true* exactly when
   every ground type of the problem is exact in this scope, where
   `is_exact_type = is_complete_type andf is_concrete_type`
   (nitpick_scope.ML:129–130, definitions 110–128: completeness/
   concreteness through fun/prod/set structure down to the per-dtype
   `complete`/`concrete` facto pairs, integer-like types never
   complete). The flag reaches
   `choose_reps_for_consts scope effective_total_consts` (481) →
   `choose_rep_for_const` (nitpick_nut.ML:653–677): `total_consts
   orelse is_skolem_name v orelse bisim-const` selects
   `best_non_opt_set_rep_for_type` (661–665) — constants get
   **total (non-Opt) representations**, i.e. the encoding asserts
   every constant is defined everywhere, instead of the default
   `best_opt_set_rep_for_type` (671) three-valued partiality.
   There is no "ground-total table" — the smart answer is this
   per-scope exactness test, nothing is cached or tabulated.
2. **Unfolding heuristic**: `def_inline_threshold` — boolean-valued
   constants inline at threshold 60 rather than 20 only while
   `total_consts <> SOME true` (nitpick_hol.ML:1655–1660,
   1748–1753), because forcing totality blunts the polarity
   analysis inlining exists to serve (comment 1655–1658).
3. **Verdict**: the *raw option*, not the per-scope effective value,
   enters `genuine_means_genuine` — `total_consts <> SOME true`
   (nitpick.ML:630) — and the hint table:
   `"total_consts" set to "smart" or "false"` (663–664). A smart
   resolution to true (all types exact) does **not** degrade the
   verdict — total reps are sound when the types are exact.

### 4.2 M3 state — complete; what remains

All three consumers are implemented:
`effective_total_consts` with the same smart rule
(Refute_ModelFinder.sml:178–179 via `exact_totality` 142–143 over
`MFS.is_exact_type … true`); rep choice
(Refute_ModelFinder_Nut.sml:786–814, total ⇒ non-opt); inline
threshold (Refute_ModelFinder_HOL.sml:1593–1594, 1692–1695); verdict
conjunct (Refute_ModelFinder_Model.sml:603–607) and hint
(Refute_ModelFinder.sml:135–137). Config: option + updater + smart
default (Refute_Core.sml).

**Remaining for M4** (indirect only): the facto pair
(`complete`/`concrete` as `bool * bool`, PLAN_M3 §3 decision 27)
currently has both components equal; when finitization lands,
`is_exact_type … true` starts consulting the finitized component, so
the smart totality answer silently strengthens — no code change in
the total_consts sites themselves, but the M4 finitize tests must
cover smart-total under finitized types. Also
`choose_rep_for_const`'s bisim-constant disjunct
(nitpick_nut.ML:662–665) is absent from the HOL4 port (no bisim in
M3) and must be added with codatatypes. Nothing else remains;
`total_consts` is *not* an M4 item beyond these touchpoints.

## 5. Remaining driver odds and ends for M4

### 5.1 `binary_ints`: there is NO re-run mechanism — verified

Searched nitpick.ML exhaustively for retry/re-run logic: none
exists. The binarize decision is made **once, inside
`preprocess_formulas`** (nitpick_preproc.ML:1250–1256): `SOME false`
⇒ false; otherwise binarize iff *all* formulas pass
`may_use_binary_ints` (no `Suc`/`gcd`/`lcm`/rat/real and, on the
def side, no unguarded recursion patterns — 37–50) **and**
(`binary_ints = SOME true` or some formula
`should_use_binary_ints` — a literal beyond ±3
(`binary_int_threshold = 3`, 35) or an arithmetic operator, 52–60).
The result is returned in the 6-tuple (1287–1288) and the only
"retry"-flavored artifact is a verbose *warning* when the user
forced `binary_ints = SOME true` but nat/int still appear in
`all_Ts` (i.e. binarize came back false): "The option "binary_ints"
will be ignored because of the presence of rationals, reals, "Suc",
"gcd", or "lcm" in the problem" (nitpick.ML:387–394). Any memory of
an "if …  then re-run with binary_ints" mechanism is false for this
source; nothing needs porting beyond the flag plumbing.

`binarize` threading the M4 driver must add (all sites verified):
`formulas_monotonic hol_ctxt binarize T` (361),
`ground_types_in_terms hol_ctxt binarize` (385), datatype axioms
(543), the `problem_for_scope` TOO_LARGE retry record (575),
`all_scopes` (887), plus the sym-break/sel helpers'
binarize params in nitpick_kodkod (1743, 1881 — dropped from M3
signatures per PLAN_M3 §9 and must be restored or kept dropped
consistently). Bits plumbing already present in HOL4:
`bit_width = if bits = 0 then 16 else bits + 1`
(Refute_ModelFinder_Kodkod.sml:142, upstream 521),
`sequential_int_bounds`/`pow_of_two_int_bounds` (239–242,
2869–2870, upstream 564–565). **Missing**: `check_bits`
(upstream nitpick.ML:558 → Nitpick_Kodkod.check_bits) — grep
finds no HOL4 analog; needed the moment `bits > 0` is reachable.

### 5.2 Monotonicity calculus hookup

`is_type_actually_monotonic T = Timeout.apply tac_timeout
(formulas_monotonic hol_ctxt binarize T) (nondef_ts, def_ts)
handle TIMEOUT => false` (nitpick.ML:360–363); consumed by
`is_type_monotonic` (368–373, after `unique_scope` and the user
override) and by `is_type_kind_of_monotonic` (364–367 — override
`SOME false` wins, otherwise the calculus *without* the fundamental
shortcut), which the *finitization* classification uses (376–381).
HOL4 slot prepared: `is_type_actually_monotonic _ = false`
(Refute_ModelFinder_Scope.sml:582) with `mono_partition_with`
parameterized over it (588–601) — M4 drops
`Refute_ModelFinder_Mono.formulas_monotonic` in and adds
`is_type_kind_of_monotonic`. Also port the verbose monotonicity
message (343–355, 396–404). `tac_timeout` already in `mf_context`
(Refute_ModelFinder_HOL.sml:240, 1772).

### 5.3 Finitization classification and its verdict conjunct

Driver-level additions (nitpick.ML): `sound_finitizes = none_true
finitizes` (336); deep/shallow split — `is_data_type_deep` (382–384:
unit, nat, word, or has a selector domain; HOL4 analog exists at
Refute_ModelFinder.sml:152–163), `finitizable_dataTs` (405–412:
non-finite deep types explicitly `finitize := true`; non-finite
shallow types by option or `is_type_kind_of_monotonic`), the verbose
message (413–418), and the extra `all_scopes` argument (886–889;
HOL4 `all_scopes` currently takes neither `finitizable_dataTs` nor
`iters/bitss/bisim_depths` — Refute_ModelFinder_Scope.sml:549–554,
signature extension required). Verdict: the currently-vacuous
conjunct `sound_finitizes` (nitpick.ML:630) becomes live, and the
`genuine_means_genuine` record (Refute_ModelFinder_Model.sml:
603–607) + driver assembly (Refute_ModelFinder.sml:276–280) must
gain it, with the hint `"finitize" set to "smart" or "false"`
(upstream 661–662) added to `authenticity_reasons`
(Refute_ModelFinder.sml:124–140).

### 5.4 Inductive predicates

Driver changes when the M4 translation lands: delete the M3 refusal
(`inductive_predicate`/`inductive_reason`,
Refute_ModelFinder.sml:106–119, consulted per instance at 663–664);
pass `iters_assigns` into scope enumeration (upstream 887; new
`all_scopes` arg); port the verbose `print_wf` dump of the wf cache
(nitpick.ML:307–317). The cache plumbing already exists:
`wf_cache : (term * (bool * bool)) list ref` in `mf_context`
(Refute_ModelFinder_HOL.sml:210, 253, fresh per `make_context`,
1785), `wfs` overrides + `tac_timeout` threaded (1772). The `iter`
config guard (`[(NONE,[0])]` else raise,
Refute_Core.sml:515–517) goes.

### 5.5 Codatatypes / bisimulation

Driver-level: `max_bisim_depth = fold Integer.max bisim_depths ~1`
(nitpick.ML:269) into the context; `bisim_depths` scope rows (887);
the `bisim`/`bisim_iterator_max` disjunct in `choose_rep_for_const`
(nitpick_nut.ML:662–665); and — the one *structural* change —
`codatatypes_ok` must become **per-model**: upstream computes
`genuine_means_genuine` inside `print_and_check_model` from the
`reconstruct_hol_model` result (622–631), whereas the M3 driver
precomputes `genuine_formula` once per instance
(Refute_ModelFinder.sml:276–280) and ignores the `codatatypes_ok`
field that `MFM.reconstruct` already returns (hardwired `true`,
Refute_ModelFinder_Model.sml:22, 562; `certify` takes the
precomputed boolean, 634–641). M4 must move the conjunction to the
reconstruction site (per PLAN_M3 §3 decision 32's record, the field
is already in place) and add the `"bisim_depth" set to a nonnegative
value` hint (upstream 665–666).

### 5.6 `merge_type_vars` — confirmed dropped

Upstream 257–265 merges TFrees of the same sort before analysis; the
option also appears in the `skipped`-scopes advice string (890–894).
HOL4's front end monomorphizes (M3-D1), the option was dropped
(m3-driver §5 item 6), and the HOL4 skip warning
(Refute_ModelFinder / scope layer) correctly omits the
`merge_type_vars` suggestion. Nothing to do in M4.

### 5.7 The complete "Try again with …" hint table and M4 delta

Upstream table (nitpick.ML:653–679; printed only for sound models
with `genuine = true` and not `genuine_means_genuine`; with
polymorphic axioms present the single message at 676–679 replaces
the list):

| failing conjunct | hint (verbatim value) | M3 HOL4 | M4 |
|---|---|---|---|
| `not got_all_mono_user_axioms` | `"user_axioms" set to "true"` (657–658) | present (Refute_ModelFinder.sml:131–132) | — |
| `not (none_true wfs)` | `"wf" set to "smart" or "false"` (659–660) | present (133–134) | — |
| `not sound_finitizes` | `"finitize" set to "smart" or "false"` (661–662) | absent | add with §5.3 |
| `total_consts = SOME true` | `"total_consts" set to "smart" or "false"` (663–664) | present (135–137) | — |
| `not codatatypes_ok` | `"bisim_depth" set to a nonnegative value` (665–666) | absent | add with §5.5 |

Wording: upstream `Try again with <s1> and <s2> to confirm that the
counterexample is genuine` (671–675); HOL4 prefixes each option with
"Try again with " individually (`try_again_reasons`,
Refute_ModelFinder_Model.sml:609–610) — cosmetic deviation, keep.
The polymorphic-axioms message maps to the single reason at
Refute_ModelFinder.sml:126–127.

### 5.8 `expect` — complete in M3

M3-D6 refined `expectation` to
`NoExpectation | ExpectNone | ExpectUnknown | ExpectCex |
ExpectGenuine | ExpectQuasiGenuine | ExpectPotential`
(Refute_Core.sml:46–53), checked in `check_expect` (1331–1336)
against the best certainty — a faithful superset of Nitpick's
five-way string assert (nitpick.ML:967–968). Nothing remains for M4
except using the finer values in the ported `Nitpick_Examples`
corpus (`nitpick.ML` outcome ↔ expectation mapping is total:
genuine→ExpectGenuine, quasi_genuine→ExpectQuasiGenuine,
potential→ExpectPotential, none→ExpectNone, unknown→ExpectUnknown).

### 5.9 Also confirmed: specialization's driver surface

`specialize` (M4 per M3-D3) has *no* driver-visible surface beyond
the preproc call and the `special_funs` cache in the context
(nitpick.ML:294, preproc call at 1248 with
`specialize_consts_in_term hol_ctxt false 0`) — no verdict input,
no hint. Boxing likewise (do_middle, 1263–1264). Both are preproc
milestones, not driver ones; listed here only to close the sweep.

## 6. Current-implementation gap map

Grep basis: `grep -rn "M4" src/HolRefute/*.sml`, the
`validate_mf_config` guard block, and the reads in §§1–5. Sites a
driver/bridge change must touch, by feature:

**(a) multi-model**

| site | current behavior | M4 change |
|---|---|---|
| `Refute_Core.sml:524–527` | `max_potential`/`max_genuine` > 1 raise `m4_error` | delete |
| `Refute_ModelFinder.sml:291–295` | maxes clamped to ≤1 (`Int.min (1, …)`); `genuine_only` ⇒ maxP 0 | keep genuine_only rule; drop clamps |
| `Refute_ModelFinder.sml:359` | `max_solutions = Int.min (1, maxP + maxG)` | `not incremental ? min 1` (699) |
| `Refute_ModelFinder.sml:165–169` | `actual_solver` ignores incrementality; no forcing/warning | port 426–447 |
| `Refute_ForlSat.sml:155` | `smart_sat_solver_name _ = "SAT4J"` hardwired | Q1 |
| `Refute_ModelFinder.sml:444–468` | no `update_checked` in the sound-SAT branch (upstream 714 covers both) | hoist |
| `Refute_ModelFinder.sml:393–403` | inline certification promotes unsound models to Genuine (live, unlike upstream's dead filter) | re-derive branch tests at maxes > 1; Q6 |
| `Refute_Forl.sml` (1443–1525, 1125–1200, 1527–1574) | complete: -solve-all, -max-solutions, multi-instance parse, reindex, cache keyed on max_solutions | none |

**(b) need**

| site | current behavior | M4 change |
|---|---|---|
| `Refute_Core.sml:523` | `SOME _` raises | delete |
| `Refute_ModelFinder_Preproc` (return tuple, cf. Refute_ModelFinder.sml:249–251) | no `need_ts` | add unfold+do_middle path (preproc 1279–1283) |
| `Refute_ModelFinder.sml:252–257` | need nuts absent from conversion/name extraction | add (nitpick.ML:331–333) |
| `Refute_ModelFinder_Kodkod.sml:2748–2760, 2835–2837` | `assembly_params` lacks need; `empty_need_values` used for sel bounds | thread real `need_us`/`need_vals` |
| `Refute_ModelFinder_Kodkod.sml:1329–1344` | `declarative_axioms_for_data_types` builds empty need internally | add args; add `needed_value_axioms` call (1890) |
| missing | `needed_values_for_data_type`, `atom_equation_for_nut`, `needed_value_axioms_for_data_type`, sym-break need filter | port (1550–1595, 1737–1756) |
| `Refute_ModelFinder_Kodkod.sml:553–661` | full `bound_for_sel_rel` need machinery already ported | none |

**(c) whack**

| site | current behavior | M4 change |
|---|---|---|
| `Refute_Core.sml:522` | non-empty raises | delete |
| `Refute_ModelFinder_HOL.sml:1600, 1618, 1708–1710` | both replacement sites implemented; matching by `aconv` | Q3 (matching relation); tests |
| verdict | correctly unaffected (upstream parity) | none |

**(d) total_consts** — complete (§4.2); only the facto-pair
strengthening and the bisim rep disjunct arrive via other features.

**(e) driver odds and ends**

| site | current behavior | M4 change |
|---|---|---|
| `Refute_ModelFinder_Scope.sml:582` | mono calculus stubbed `false` | plug `Refute_ModelFinder_Mono`; add `is_type_kind_of_monotonic` |
| `Refute_ModelFinder_Scope.sml:549–569` | `all_scopes context cards maxes mono nonmono deep` — no iters/bitss/bisim/finitizable args | extend signature (887–889) |
| `Refute_ModelFinder.sml:276–280` + `Refute_ModelFinder_Model.sml:603–607` | `genuine_means_genuine` per instance; no `sound_finitizes`/`codatatypes_ok` conjuncts; reconstruction's `codatatypes_ok` ignored | per-model formula; add both conjuncts + both hints |
| `Refute_ModelFinder.sml:106–119, 663–664` | inductive predicates refused | remove with M4 translation; add `print_wf` |
| `Refute_Core.sml:507–521` | guards: specialize/box/binary_ints/bits/star_linear_preds/iter/bisim_depth/finitize | delete per feature as each lands |
| missing | `check_bits` (upstream 558) | port when bits reachable |
| binary_ints | no re-run mechanism to port (verified §5.1); decision in preproc + ignore-warning | port preproc decision + warning (387–394, 1250–1256) |

## 7. Open design questions

**Q1 — `smart_sat_solver_name` semantics.**
Current: hardwired `"SAT4J"` ignoring the incremental flag
(Refute_ForlSat.sml:155). Upstream: first configured entry of
`static_list` in order (kodkod_sat.ML:80) — non-incremental smart
prefers a configured external CryptoMiniSat/MiniSat over SAT4J;
incremental smart always resolves to SAT4J (§1.8). Options:
(a) keep hardwired SAT4J for both modes (predictable, portable;
deviates when externals/JNI are configured — on the prepared ARM64
host, `MiniSat_JNI` is configured and faster);
(b) port upstream first-configured order, `smart_sat_solver_name
incremental = hd (dynamic_list …)` (parity; environment-dependent
selection). Recommendation: (b) — it is a 3-line change, restores
parity, and the M3 acceptance already runs `MiniSat_JNI` explicitly,
showing the environment sensitivity is wanted; incremental smart
still lands on SAT4J, so multi-model defaults stay portable.

**Q2 — Global vs per-instance model budgets.** Upstream has one
goal; the HOL4 driver iterates monomorphic instances
(`run` sorts by card and folds, Refute_ModelFinder.sml:644–683),
passing fresh `original_max_*` into each `run_instance`
(291–295). With maxes > 1, `max_genuine = 3` could return up to
3 × #instances models. Options: (a) per-instance budgets (current
shape; more models than asked); (b) thread the remaining budget
through the instance fold (global semantics closest to "give me N
counterexamples"); (c) per-instance but stop at the first instance
that yields any decisive model (current `decisive` check already
stops there — so in practice (a) ≈ (c) unless every instance is
potential-only). Recommendation: (b) — thread the counters through
`search`; it is the only reading under which the user-facing
`max_genuine` is honored exactly, and it degenerates to today's
behavior at maxes = 1.

**Q3 — whack matching relation.** Upstream `term_match` matches
constants by name + type instance (polymorphic whack), frees by
shortest-name + instance; HOL4 uses `Term.aconv`
(Refute_ModelFinder_HOL.sml:1600). Post-monomorphization a goal can
still contain *several distinct instances* of one polymorphic
constant; `aconv` whacks only the exact instance supplied. Options:
(a) keep `aconv` (simple; user must whack each instance);
(b) `Term.match_term`-based instance matching for consts/frees
(upstream parity). Recommendation: (b) restricted to constants
(match by {Thy,Name} + type instance-of) — matches upstream
behavior users of the Isabelle option expect, and the const-key
infrastructure (`const_key`/`same_key`) already exists.

**Q4 — per-model `genuine_means_genuine` restructuring (codata).**
The M3 shape precomputes the verdict boolean per instance
(Refute_ModelFinder.sml:276–280); codata needs the
`codatatypes_ok` conjunct from each reconstruction (§5.5). Options:
(a) pass the four static conjuncts into `MFM.certify` and let it
conjoin `#codatatypes_ok reconstruction` (minimal diff — certify
already receives the reconstruction); (b) restructure to a
`verdict_inputs` record evaluated per model in the driver.
Recommendation: (a); the static part stays precomputed, the dynamic
conjunct joins where the data already flows.

**Q5 — potential-slot accounting on Kodkodi over-delivery.**
Upstream decrements `max_potential` by the *full* `lib_ps` length
while printing only the `take`n prefix (719, 726–727) — unprinted
models silently consume budget (then clamp). Port bug-for-bug or
decrement by the printed count? Recommendation: port bug-for-bug
with a comment citing this report (§1.2) — the difference is only
observable with `max_potential > 1` under over-delivery inside one
batch, and diverging makes the excipit "could not find any better"
accounting drift from upstream corpus expectations.

**Q6 — certification-driven promotion vs the sound-branch
`max_potential := 0` rule.** Upstream kills potential hunting once
a genuine model exists (766–775). In HOL4, a *certified unsound*
model already is Genuine (§1.9). At maxes > 1 the liberal branch can
therefore fill `max_genuine` by itself; should the driver then also
drop unsound problems (as if the sound branch had fired), or keep
harvesting potential slots? Options: (a) treat certified-liberal
exactly like the sound branch once `genuine_count > 0` (zero
`max_potential`, drop unsound) — consistent with upstream's "stop
hunting potential once genuine exists"; (b) keep the current
symmetric accounting (liberal models keep flowing while either
budget lasts). Recommendation: (a) for parity of *spirit*; it also
avoids reporting a weaker Potential model after a stronger Genuine
one is in hand.

**Q7 — `need` inference (`NONE` case).** Upstream leaves a FIXME
(preproc 1283): with `needs = NONE` no needed values are inferred.
Options: (a) parity — implement nothing, `need` is opt-in;
(b) infer ground constructor terms occurring in the goal as needed
values (the natural reading of the FIXME). Recommendation: (a);
inference changes model shapes for every datatype goal, is
unvalidatable against upstream behavior, and can be revisited after
the M4 corpus is green.

**Q8 — batch-global `-max-solutions` and per-scope fairness.** With
`maxP + maxG` as a *global* budget over a 50-scope batch (§1.7),
`-solve-all` can spend the whole budget enumerating models of the
first SAT problem (smallest scope), starving larger scopes in the
same invocation. Upstream accepts this (the recursion then re-solves
the shrunken batch). No deviation is recommended — flagged here only
so the M4 selftest for `max_genuine > 1` does not assume model
diversity *across scopes* within one batch.
