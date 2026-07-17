# Nitpick driver (`nitpick.ML`) + option surface (`nitpick_commands.ML`) — implementation-grade research for `Refute_ModelFinder.sml` (M3)

*Date: 2026-07-16.*

*Method: complete line-by-line read of the stable source snapshots
`.agent-files/source/nitpick.ML` (999 lines) and
`.agent-files/source/nitpick_commands.ML` (382 lines), with targeted
verification reads of `.agent-files/source/nitpick_hol.ML` (wf cache /
termination tactics, lines 2099–2165), `.agent-files/source/kodkod.ML`
(outcome type and `solve_any_problem`, lines 155–171, 300–306,
960–1090), and `.agent-files/source/nitpick_util.ML` (lines 51–52,
232–233). HOL4 side: complete read of
`src/HolRefute/Refute_Core.sml` (895 lines). Baseline treated as
verified: `.agent-files/research/nitpick-implementation.md`,
`.agent-files/research/kodkod-try-integration.md`, PLAN.md §2.2/§3.1/§4.
All line references are exact against these copies. Anything not
verified against source is explicitly marked "unverified".*

## Table of contents

1. [Driver control flow](#1-driver-control-flow)
   - 1.1 Entry points and timeout wrapper
   - 1.2 Goal setup (negation, assumptions, tables)
   - 1.3 Preprocess call and its driver-visible outputs
   - 1.4 Well-foundedness per constant (tactic + cache)
   - 1.5 Monotonicity / finitization classification (M4-mark)
   - 1.6 SAT solver selection and `incremental`
   - 1.7 Scope enumeration
   - 1.8 `problem_for_scope` — sound vs unsound problems
   - 1.9 `run_batch` — problem generation and emission order
   - 1.10 `solve_any_problem` — the Kodkod batch loop, exact logic
   - 1.11 `run_batches` — batch loop and terminal verdict
   - 1.12 Timeout distribution and interrupt handling
   - 1.13 Full driver pseudocode
2. [The verdict](#2-the-verdict)
3. [Complete option table](#3-complete-option-table)
4. [Statistics / timing](#4-statistics--timing)
5. [PIDE/Isar-specific machinery to drop](#5-pideisar-specific-machinery-to-drop)
6. [How `expect` works](#6-how-expect-works)
7. [M3 vs M4 split for driver features](#7-m3-vs-m4-split-for-driver-features)
8. [Open design questions (owner-decision candidates)](#8-open-design-questions-owner-decision-candidates)
9. [HOL4 integration sketch — the Refute_Core seam](#9-hol4-integration-sketch--the-refute_core-seam)

---

## 1. Driver control flow

### 1.1 Entry points and timeout wrapper

Three layers (`nitpick.ML`):

- `pick_nits_in_subgoal` (984–997): Isar-only. Pulls the goal from
  `Proof.state`, counts premises, extracts subgoal `i`'s params
  (`Logic.goal_params`), collects context assumptions
  (`Assumption.all_assms_of`, 994), and splits off "fixed-frees"
  equations `Free = Const` as a substitution `subst`
  (`extract_fixed_frees`, 977–982; `is_fixed_equation` 972–975).
  All of this is PIDE plumbing we drop (§5); our front end supplies
  goal + assumptions directly.
- `pick_nits_in_term` (940–970): the timeout/exception wrapper.
  - `deadline = Timeout.end_time timeout` (948) — an *absolute* time.
  - Runs the core under `Timeout.apply (timeout + timeout_bonus)`
    (950) where `timeout_bonus = seconds 1.0` (938) — the outer
    physical timeout is 1 s more than the deadline so the core's own
    deadline logic gets first shot ("Give the inner timeout a
    chance", 937).
  - Exception → outcome mapping (953–965): `TOO_LARGE`/`TOO_SMALL` →
    print "Limit reached: …", outcome `unknown`; `Kodkod.SYNTAX` →
    "Malformed Kodkodi output: …", `unknown`; `Timeout.TIMEOUT` →
    "Nitpick ran out of time", `unknown`.
  - `expect` check (967–968): see §6.
- `pick_them_nits_in_term deadline state params mode i n step subst
  def_assm_ts nondef_assm_ts orig_t` (199–935): the ~740-line core,
  detailed below. It receives the absolute `deadline`.

`check_deadline ()` (231–236): raises `Timeout.TIMEOUT` when
`Time.now () >= deadline`. Called once per problem generated
(813, inside `add_problem_for_scope`).

### 1.2 Goal setup (negation, assumptions, tables)

Lines 199–327:

1. `time_start = Time.now ()` (202).
2. Assumption gating (238–240): if `assms` is false (and mode is
   `Normal`), both `def_assm_ts` and `nondef_assm_ts` are dropped.
3. **Negation** (254–255):
   `neg_t = if falsify then Logic.mk_implies (orig_t, False) else orig_t`.
   Note: negation is `goal ⟹ False` at the *propositional* level; the
   universal closure of frees happens later, inside preprocessing
   (`close_form`, per baseline §2b) — the driver keeps `real_frees =
   fold Term.add_frees conj_ts []` (298) precisely so free variables
   of the goal become the counterexample's variable bindings.
4. `conj_ts = neg_t :: def_assm_ts @ nondef_assm_ts @ evals @ these
   needs` (256, rebuilt 266) — the full term set every subsequent
   analysis ranges over.
5. `merge_type_vars` (257–265): optional TFree merging (moot for us —
   MF receives monomorphic goals; §5, §9).
6. `original_max_potential` / `original_max_genuine` saved (267–268) —
   used by the verdict (§1.11) to detect "found nothing at all".
7. `max_bisim_depth = fold Integer.max bisim_depths ~1` (269).
8. Table building (270–282): `case_names`, `defs = def_assm_ts @
   all_defs_of thy subst`, `nondefs`, `def_tables`, `nondef_table`,
   `simp_table` (a ref), `psimp_table`, `choice_spec_table` (choice
   specs filtered out of nondefs, 278–279), `intro_table`,
   `ground_thm_table`, `ersatz_table`. All are `Refute_ModelFinder_HOL`
   territory; the driver merely assembles them into
9. `hol_ctxt` (283–296) — note the four mutable caches allocated
   here: `skolems`, `special_funs`, `unrolled_preds`, `wf_cache`,
   `constr_cache` (293–296), all `Unsynchronized.ref []`, i.e. fresh
   per driver invocation (no cross-call staleness).
10. `pseudo_frees = []` (297) — nonempty only in old TPTP usage;
    always empty here.
11. **Schematic tyvar rejection** (299–300):
    `null (fold Term.add_tvars conj_ts []) orelse error "Nitpick
    cannot handle goals with schematic type variables"`. In HOL4 the
    front end monomorphizes first (§9), so this becomes an assert.

### 1.3 Preprocess call and its driver-visible outputs

Line 301–303:

```
val (nondef_ts, def_ts, need_ts, got_all_mono_user_axioms,
     no_poly_user_axioms, binarize) =
  preprocess_formulas hol_ctxt nondef_assm_ts neg_t
```

Driver-visible contract: `hd nondef_ts` is the preprocessed negated
conjecture (used at 321), `tl nondef_ts` the nondefinitional axioms,
`def_ts` the definitional axioms, `need_ts` preprocessed `need` terms.
`got_all_user_axioms = got_all_mono_user_axioms andalso
no_poly_user_axioms` (304–305) feeds the verdict (§2). `binarize` is
threaded into monotonicity, ground-type collection, scope enumeration
and datatype axioms (361, 385, 543, 575, 887).

After preprocessing:
- type sanity re-check (`Term.type_of` on everything, 325–327);
- nut conversion (329–331): `nondef_us` (`Eq`), `def_us` (`DefEq`),
  `need_us` (`Eq`);
- name extraction (332–335): `(free_names, const_names)` via
  `add_free_and_const_names`, then `(sel_names, nonsel_names)` =
  partition by `is_sel o nickname_of`. These five lists are computed
  ONCE and reused by every scope's `problem_for_scope` (they are
  scope-independent; only rep choice is per-scope).

### 1.4 Well-foundedness per constant (tactic + cache)

Where it lives: **not in the driver**. The driver only

- allocates `wf_cache = Unsynchronized.ref []` inside `hol_ctxt`
  (nitpick.ML:295);
- passes `tac_timeout` and the user `wfs` overrides into `hol_ctxt`
  (285, 288);
- after `preprocess_formulas` returns, prints the cache contents when
  verbose (`print_wf`, 307–317: "The (co)inductive predicate ⌜c⌝
  was/could not be proved well-founded …", triggered at 317).

The consultation happens lazily during preprocessing/axiom
collection, in `nitpick_hol.ML`:

- `is_well_founded_inductive_pred` (nitpick_hol.ML:2150–2164): first
  the user override `triple_lookup (const_match thy) wfs x` — a
  `SOME (SOME b)` short-circuits the tactic entirely; then hardwired
  `Nats`/`fold_graph'` = wf; then the per-invocation `wf_cache`
  lookup; on miss, calls
- `uncached_is_well_founded_inductive_pred` (2107–2146): builds the
  wf goal `wf R ∧ ⋀(wf_constraint_for_triple R)` from the intro-rule
  triples, then tries `termination_tacs =
  [Lexicographic_Order.lex_order_tac true,
  ScnpReconstruct.sizechange_tac]` (2104–2105) under `tac_timeout`
  (`terminates_by`, 2141–2143). Results additionally memoized across
  invocations in `cached_wf_props`, invalidated when `tac_timeout`
  changes or `max_cached_wfs = 50` (2099) is exceeded (2131–2136).
  No triples (non-recursive) ⇒ wf = true (2115); exceptions
  `List.Empty`/`NO_TRIPLE` ⇒ false (2146).
- The result is cached as `(const, (gfp, wf))` (2163) — the `gfp`
  flag only drives the "coinductive" wording in `print_wf`.

M3 relevance: the M3 driver needs the *hook* (a `wf_cache` in
`hol_ctxt`, a `tac_timeout`, the `wfs` override lookup) because
wf-recursive functions are in M3 scope; the HOL4 tactic is
TotalDefn's termination machinery (PLAN §3.5). Inductive-predicate
unrolling that consumes the `wf = false` answer is M4.

### 1.5 Monotonicity / finitization classification (M4-mark)

Lines 336–424. Driver-level, feeding scope enumeration:

- `sound_finitizes = none_true finitizes` (336) — verdict input, §2.
- `unique_scope = forall (length = 1 o snd) cards_assigns` (342): if
  every card range is a singleton there is only one scope, and every
  type is trivially "monotonic" (369).
- `is_type_monotonic T` (368–373): `unique_scope` ∨ user `mono`
  override ∨ `is_type_fundamentally_monotonic T` (356–359: datatypes
  that aren't quotients and are univ-typedefs, number types, bit
  types) ∨ `is_type_actually_monotonic T` (360–363 —
  `Nitpick_Mono.formulas_monotonic` under `Timeout.apply tac_timeout`,
  timeout ⇒ false). **The calculus call is the only M4 part**; the
  partition itself, the user override, and the fundamental test are
  needed in M3 because `all_scopes` takes `mono_Ts`/`nonmono_Ts`.
- `(mono_Ts, nonmono_Ts) = List.partition is_type_monotonic all_Ts`
  (395), over `all_Ts = ground_types_in_terms … |> sort typ_ord`
  (385–386).
- Deep vs shallow datatypes (374–384, 405–407):
  `is_data_type_deep T` = `T = unit ∨ T = nat ∨ word ∨ ∃sel with
  domain T` (382–384). `finitizable_dataTs` (408–412): non-finite
  deep types explicitly `finitize`d, plus non-finite shallow types
  finitizable per option/monotonicity. M4 (finitization); in M3 this
  list is empty when the option is absent.
- Verbose chatter: monotonicity message (343–355, 396–404),
  finitization message (413–418), `binary_ints` ignored warning
  (387–394).

### 1.6 SAT solver selection and `incremental`

Lines 426–447:

- `incremental = Int.max (max_potential, max_genuine) >= 2` (426).
- `actual_sat_solver` (427–438): if user picked a concrete solver but
  `incremental` and it isn't in
  `Kodkod_SAT.configured_sat_solvers true`, warn and force `"SAT4J"`;
  if `"smart"`, `Kodkod_SAT.smart_sat_solver_name incremental`.
- Verbose print of configured solvers (439–447).

The chosen name goes into each problem's `settings` as
`("solver", commas_quote spec)` where
`spec = snd (Kodkod_SAT.sat_solver_spec (deadline - now) actual_sat_solver)`
(518–520, 527).

### 1.7 Scope enumeration

Lines 886–897 (after the big function definitions, before the batch
loop):

```
val (skipped, the_scopes) =
  all_scopes hol_ctxt binarize cards_assigns maxes_assigns iters_assigns
             bitss bisim_depths mono_Ts nonmono_Ts deep_dataTs
             finitizable_dataTs                                  (886–889)
val _ = if skipped > 0 then print "Skipping N scopes. (Consider using
        \"mono\" or \"merge_type_vars\" to prevent this.)"      (890–894)
val _ = scopes := the_scopes                                     (897)
```

`skipped > 0` (overflow past `max_scopes = 5000`, baseline §2d)
matters for the verdict: it degrades `none` to `unknown` (907).
`scopes` is a ref (598) only because `excipit` (867) reads its length
inside closures.

### 1.8 `problem_for_scope` — sound vs unsound problems

`problem_for_scope unsound scope` (451–594) builds ONE Kodkod problem
per call; the *same* function makes both members of a scope's pair,
differing only in the `unsound` flag. Exactly where the flag matters:

1. **Rep choice inside formulas** (493–498): `choose_reps_in_nut
   scope unsound rep_table …` applied to `def_us`, `nondef_us`,
   `need_us`. This is the semantic core of the sound/unsound split:
   with `unsound = true`, quantifiers over types whose rep is not
   exact are *bounded* (only representable values are quantified
   over) so the problem can be SAT when the sound one can't — models
   are then only *potential*. With `unsound = false` the encoding is
   conservative for SAT-implies-countermodel (genuine candidates).
   Note the flag does NOT affect free-var/sel/const rep choice
   (477–482) — only the formula translation.
2. **Comment** (516–517): `"unsound"/"sound" ^ "\n" ^
   multiline_string_for_scope scope` — carried into the `.kki` file.
3. **Kodkodi `delay` setting** (522–526): unsound problems get
   `delay = unsound_delay_for_timeout (deadline - now)` where
   `unsound_delay_for_timeout` (175–181) = `min(200 ms, 2% of
   remaining time)` (`max_unsound_delay_ms = 200`,
   `max_unsound_delay_percent = 2`, 175–176). Sound problems get
   `delay = 0`. So inside a batch Kodkodi *starts* unsound problems
   slightly later, giving sound siblings a head start.
4. **Skip messages** (583–593): "skipping (potential component of)
   scope" wording.

Everything else is identical for both: `effective_total_consts`
(465–468: user option, else `forall (is_exact_type data_types true)
all_Ts` — verdict-relevant, §2), offsets sanity (469–474), rep
choice for frees/sels/consts (476–482), arity/univ-card checks
(483–491), renaming to concrete relations (504–512), formula
construction (513–515, 557), settings (527–532: solver, `bit_width` =
`if bits = 0 then 16 else bits + 1` (521), `symmetry_breaking` =
`kodkod_sym_break`, `sharing = 3`, `flatten = false`, `delay`),
bounds and datatype axioms (533–554), final checks (558–560), and the
returned `rich_problem = (KK.problem, problem_extension)` (562–569)
where `problem_extension = {free_names, sel_names, nonsel_names,
rel_table, unsound, scope}` (156–162).

Failure handling (571–594):
- `TOO_LARGE` from `Nitpick_Kodkod.check_arity` with nonempty offsets
  ⇒ retry same scope with `ofs = Typtab.empty` (572–578);
- `TOO_LARGE` raised by the guard at 455–457 (scope ≥ a known
  too-big scope) ⇒ `NONE` (579–581);
- other `TOO_LARGE` ⇒ record scope in `too_big_scopes` (449, 583),
  print "Limit reached … skipping [potential component of] scope",
  `NONE` (583–588). The guard at 455–457 then prunes all *larger*
  scopes (`scope_less_eq`) for the rest of the run;
- `TOO_SMALL` ⇒ print and `NONE` (589–594).
`NONE` counts as a `donno` in `run_batch` (820).

### 1.9 `run_batch` — problem generation and emission order

`run_batch j n scopes (found_really_genuine, max_potential,
max_genuine, donno)` (786–858):

1. Diagnostics (789–811): "The scope specification is inconsistent"
   when the batch is empty; verbose "Batch j+1 of n: Trying k
   scope(s): …".
2. **Problem generation** (812–826):
   ```
   fold add_problem_for_scope
        (map_product pair scopes
             ((if max_genuine > 0 then [false] else []) @
              (if max_potential > 0 then [true] else [])))
        ([], donno)
   ```
   So per scope, in order: the **sound** problem (`unsound = false`)
   iff genuine models are still wanted, then the **unsound** one
   (`unsound = true`) iff potential models are still wanted. Both
   counters are live ⇒ two problems per scope, sound immediately
   followed by its unsound sibling (`map_product` enumerates
   per-scope pairs in order; the `fold`+`cons` reverses, and
   `rev problems` at 857 restores order — the sibling adjacency at
   indices (j, j+1) is what the `co_js` logic in §1.10 relies on).
   `add_problem_for_scope` (812–820): `check_deadline ()` first
   (813); `problem_for_scope` result `NONE` ⇒ `donno + 1`; a
   generated problem is dropped if `KK.problems_equivalent` to the
   *most recently kept* problem (817–819) — this deduplicates an
   unsound problem identical to its sound sibling (happens when all
   reps are exact in that scope).
3. Bookkeeping (827–828): append to `generated_problems` /
   `generated_scopes` refs (599–600).
4. **Trivially-false warning** on the last batch only (`j + 1 = n`,
   829–854): if there are sound problems and ALL of them are
   `KK.is_problem_trivially_false`, print "Warning: The conjecture
   either trivially holds for the given scopes or lies outside
   Nitpick's supported fragment" + "; only potentially spurious
   counterexamples may be found" when some unsound problem is
   non-trivial (838–849).
5. Solve: `solve_any_problem (…) true (rev problems)` (856–857) —
   `first_time = true`.

### 1.10 `solve_any_problem` — the Kodkod batch loop, exact logic

`solve_any_problem (found_really_genuine, max_potential, max_genuine,
donno) first_time problems` (690–784). State threading: the 4-tuple
is the running accountancy; `problems : rich_problem list` is the
still-live subset of the batch.

Setup (693–699): counters clamped to ≥ 0; `max_solutions =
max_potential + max_genuine`, clamped to 1 when not `incremental`
(698–699). If `max_solutions <= 0` return `(found_really_genuine, 0,
0, donno)` (701–702).

One call to `KK.solve_any_problem kodkod_scala debug overlord
deadline max_threads max_solutions (map fst problems)` (704–705).
Kodkod side (kodkod.ML:962–1063, verified): all problems of the
batch are serialized into ONE `.kki` file / one Kodkodi invocation
(`write_problem out (map snd indexed_problems)`, 992); trivially
false problems are pre-filtered and reported as UNSAT indices
(968–971); a problem with formula `True` short-circuits the batch to
just itself (964–967); `solve_all = max_solutions > 1` (983) adds
`-solve-all` to the CLI (1016); `-max-solutions N` always passed
(1017); results cached unless debug/overlord (1063–1089).
`datatype outcome = Normal of (int * raw_bound list) list * int list
* string | TimedOut of int list | Error of string * int list`
(157–160): SAT problems as (index, bounds), UNSAT indices, warning
string.

Case analysis (706–783):

- `KK.Normal ([], unsat_js, s)` (706–708): everything checked was
  UNSAT. `update_checked_problems problems unsat_js` (records them in
  the `checked_problems` ref, 601, 604–606, for the `excipit` scope
  count), show warning, return counters unchanged — the caller
  (`run_batches`) proceeds to the next batch.

- `KK.Normal (sat_ps, unsat_js, s)` (709–777): partition sat
  problems into `lib_ps` (unsound, "liberal") and `con_ps` (sound,
  "conservative") by `#unsound o snd o nth problems o fst` (711–712).
  Mark UNSAT + sat-unsound problems checked (714).

  - **No sound SAT (`null con_ps`)** (716–753):
    - `genuine_codes = lib_ps |> take max_potential |> map
      (print_and_check false) |> filter ((= SOME true) o snd)`
      (718–721). NOTE: `print_and_check_model` *always* returns
      `(genuine_means_genuine, NONE)` (632–688: every branch of the
      inner conditional yields `NONE`, paired at 688), so the
      `filter` is **dead code** — `num_genuine = 0` always, i.e.
      potential models are never promoted. (Vestige of the removed
      `check_potential`/`check_genuine` re-checking feature —
      unverified historical claim; the deadness itself is verified.)
    - `max_genuine` unchanged (725, minus 0); `max_potential -=
      length lib_ps` (726–727) — every printed unsound model costs a
      potential slot. Each print also does `Unsynchronized.inc
      met_potential` (684–685).
    - If `max_genuine <= 0` we're done: `(found_really_genuine, 0, 0,
      donno)` (729–730).
    - Else compute the **UNSAT-sibling pruning** (732–748):
      ```
      (* "co_js" is the list of sound problems whose unsound
         pendants couldn't be satisfied and hence that most
         probably can't be satisfied themselves. *)              (733–735)
      val co_js =
        map (fn j => j - 1) unsat_js
        |> filter (fn j => j >= 0 andalso
                      scopes_equivalent
                          (#scope (snd (nth problems j)),
                           #scope (snd (nth problems (j + 1)))))   (736–742)
      ```
      i.e. for each UNSAT index `u`, if the problem *before* it has
      an equivalent scope (⇒ it is the sound sibling of an UNSAT
      unsound problem), drop it too. Then `bye_js = sorted (sat
      indices @ unsat_js @ co_js)` (743–744), `problems := problems
      \ bye_js`, additionally dropping ALL unsound problems when
      `max_potential <= 0` (745–748), and recurse with
      `first_time = false` (750–751). Note the pruning is
      *heuristic* (an unsound problem is a relaxation only in the
      quantifier-bounding sense; the comment says "most probably") —
      it trades a tiny completeness risk within one scope for not
      re-solving hopeless sound problems.

  - **Some sound SAT (`con_ps <> []`)** (754–777):
    - `genuine_codes = con_ps |> take max_genuine |> map
      (print_and_check true)` (756–758) — each prints a genuine or
      quasi-genuine model (§2); `max_genuine -= length genuine_codes`
      (759); `found_really_genuine ||= exists fst genuine_codes`
      (760–761) — true iff at least one printed model had
      `genuine_means_genuine`.
    - If `max_genuine <= 0` **or `not first_time`** return
      `(found_really_genuine, 0, max_genuine, donno)` (763–764) —
      i.e. within one batch, sound models are harvested at most
      twice (initial call + one recursion).
    - Else drop sat + unsat problems AND all unsound problems, set
      `max_potential := 0`, recurse `first_time = false` (766–775) —
      once a genuine model exists, potential hunting in this batch
      stops.

- `KK.TimedOut unsat_js` (778–779): record the UNSATs as checked,
  then `raise Timeout.TIMEOUT Time.zeroTime` — unwinds to the
  handler at 930–932 (§1.11).

- `KK.Error (s, unsat_js)` (780–783): record checked, print "Kodkod
  error: s" (verbose), return with `donno + 1`.

### 1.11 `run_batches` — batch loop and terminal verdict

`batches = chunk_list batch_size (!scopes)` (926);
`run_batches 0 (length batches) batches (false, max_potential,
max_genuine, 0)` (927–929).

Recursive case (921–924): run the batch, then recurse on the
remaining batches — but only while `max_genuine > 0`; when the
genuine budget is exhausted the remaining batches are discarded
(`if max_genuine > 0 then batches else []`, 923). (So once
`max_genuine` genuine/quasi models are found, remaining potential
budget does NOT keep the search alive.)

Base case = the **verdict** (899–920), evaluated when batches are
exhausted, with the final counters:

```
if donno > 0 andalso max_genuine > 0        ⇒ print excipit "checked";   unknownN   (901–902)
else if max_genuine = original_max_genuine
  then if max_potential = original_max_potential
    ⇒ "Nitpick found no counterexample";
      if skipped > 0 then unknownN else noneN                            (903–907)
  else ⇒ excipit "could not find a (any) better counterexample(s)
          \nIt checked";                                       potentialN (908–916)
else if found_really_genuine               ⇒                   genuineN  (917–918)
else                                       ⇒              quasi_genuineN (919–920)
```

The whole `run_batches` call is wrapped in
`handle Timeout.TIMEOUT _ ⇒ (print excipit "ran out of time after
checking"; if !met_potential > 0 then potentialN else unknownN)`
(930–932).

`excipit did_so_and_so` (862–884): builds "Nitpick <did_so_and_so> m
of n scopes" where n = `length (!scopes)` and m counts generated
scopes whose every generated problem was checked
(`scope_count`/`checked_problems`, 860–875); when `met_potential =
max_potential` unsound problems are excluded from the count (864–866).
(The `is_some (!checked_problems)` guard at 879 is vestigial —
nothing in the file ever sets that ref to `NONE`; verified by
inspection of all `checked_problems` uses: 601, 605, 873, 879.)

Final acts: verbose "Total time: …" (933), spy line (934), return
`(outcome_code, Queue.content …)` (935) — the queue is the Auto_Try
output channel (§5).

### 1.12 Timeout distribution and interrupt handling

**There is no per-scope or per-batch budget.** One absolute
`deadline` is threaded everywhere:

- `check_deadline` before generating each problem (813, def
  231–236);
- Kodkodi gets the *remaining* time: SAT-solver spec built with
  `deadline - Time.now ()` (519); `KK.solve_any_problem` receives
  `deadline` (704) and converts to `-max-msecs` minus a 250 ms
  process-startup fudge (kodkod.ML:960, 981–982); `timeout <= 0` ⇒
  immediate `TimedOut` (kodkod.ML:987);
- unsound-problem delay is also derived from remaining time
  (523–525);
- `KK.TimedOut` ⇒ `raise Timeout.TIMEOUT` (779) ⇒ caught at 930 for
  the potential/unknown timeout verdict;
- the outer `Timeout.apply (timeout + 1 s)` (950) is the backstop:
  if the inner logic overruns the deadline by more than the bonus,
  the physical timeout fires and yields plain `unknown` (963–965).

**Interrupts**: `nitpick.ML` has NO explicit `Interrupt` handling —
ML interrupts propagate out of the driver (Isabelle/PIDE cancels
tasks that way). The Kodkodi subprocess signals interruption via
return code 130 (baseline kodkod report §1); `Timeout.TIMEOUT` is a
distinct exception and is the only "timeout" channel. For HOL4:
`Refute_Core.run_backend` already re-raises `Interrupt` (Refute_Core.
sml:813) and converts `Timeout.TIMEOUT` to `Unknown` (809–810); the
MF driver must additionally make sure an interrupt/timeout kills the
external Kodkodi process (see §8 Q3).

**Incremental multi-model — M4 mark.** Everything gated on
`incremental` (426), `max_solutions > 1` / `-solve-all`
(kodkod.ML:983, 1016), the incremental-SAT forcing (429–435), and
the multi-model recursion in `solve_any_problem` are only reachable
when `max(max_potential, max_genuine) >= 2`. PLAN §4 puts "batching
+ incremental multi-model (max_potential/max_genuine)" in M4. In M3
with both maxes = 1, `max_solutions` is clamped to 1 (699) and each
`solve_any_problem` recursion terminates after the first SAT
harvest.

### 1.13 Full driver pseudocode

Faithful condensation (line refs above; names kept):

```
pick_nits_in_term params goal:                            (940–970)
  deadline := now + timeout
  (Timeout.apply (timeout + 1s) core) handle
    TOO_LARGE/TOO_SMALL -> "Limit reached", unknown
    Kodkod.SYNTAX       -> "Malformed Kodkodi output", unknown
    TIMEOUT             -> "ran out of time", unknown
  assert expect

core (pick_them_nits_in_term deadline …):                 (199–935)
  time_start := now
  if not assms: drop assumptions                          (238–240)
  neg_t := falsify ? (goal ==> F) : goal                  (254–255)
  merge type vars (optional)                              (257–265)
  build def/nondef/simp/psimp/intro/ground/ersatz tables  (270–282)
  hol_ctxt := {… wfs, tac_timeout, wf_cache := ref [] …}  (283–296)
  reject schematic tyvars                                 (299–300)
  (nondef_ts, def_ts, need_ts,
   got_all_mono_user_axioms, no_poly_user_axioms, binarize)
    := preprocess_formulas hol_ctxt assms neg_t           (301–303)
    -- wf tactic consulted+cached lazily in here (§1.4)
  verbose: print wf_cache verdicts                        (307–317)
  us := nuts of all formulas; split free/sel/nonsel names (329–335)
  sound_finitizes := none_true finitizes                  (336)
  (mono_Ts, nonmono_Ts) := partition is_type_monotonic all_Ts (342–395)
  (deep, shallow, finitizable dataTs)                     (405–412)
  incremental := max(max_potential, max_genuine) >= 2     (426)
  actual_sat_solver := smart/forced-SAT4J selection       (427–438)
  (skipped, scopes) := all_scopes …                       (886–897)
  batches := chunk_list batch_size scopes                 (926)
  outcome :=
    run_batches 0 |batches| batches (false, maxP, maxG, 0)(927–929)
    handle TIMEOUT -> met_potential>0 ? potential : unknown (930–932)
  verbose "Total time"; return outcome

run_batches j n (batch::rest) z:                          (921–924)
  z' as (…, maxG, _) := run_batch j n batch z
  run_batches (j+1) n (maxG > 0 ? rest : []) z'
run_batches _ _ [] (foundRG, maxP, maxG, donno):          (899–920)
  verdict table of §1.11

run_batch j n scopes (foundRG, maxP, maxG, donno):        (786–858)
  problems := for scope in scopes, for unsound in
                (maxG>0 ? [false]) @ (maxP>0 ? [true]):
                check_deadline;
                problem_for_scope unsound scope           (§1.8)
                (NONE -> donno++; dedup vs previous)      (812–826)
  last batch: trivially-false warning                     (829–854)
  solve_any_problem (foundRG, maxP, maxG, donno) true problems

solve_any_problem st first_time problems:                 (690–784)
  max_solutions := maxP + maxG (min 1 unless incremental) (698–699)
  case KK.solve_any_problem … deadline … problems of
    Normal([], unsat, w)  -> record; return st            (706–708)
    Normal(sat, unsat, w) ->
      (lib, con) := partition unsound sat                 (711–712)
      if null con:
        print (take maxP lib) as potential; maxP -= |lib| (718–727)
        if maxG <= 0: done                                (729–730)
        co  := sound siblings of UNSAT unsound            (736–742)
        drop sat+unsat+co (+ all unsound if maxP<=0)      (743–748)
        recurse first_time=false                          (750–751)
      else:
        print (take maxG con) as (quasi)genuine; maxG -=  (756–759)
        foundRG ||= any genuine_means_genuine             (760–761)
        if maxG <= 0 or not first_time: return            (763–764)
        drop sat+unsat + all unsound; maxP := 0; recurse  (766–775)
    TimedOut unsat -> record; raise TIMEOUT               (778–779)
    Error(s,unsat) -> record; donno++; return             (780–783)
```

## 2. The verdict

### 2.1 Per-model classification (`print_and_check_model`, 610–689)

Called with `genuine = false` for unsound-SAT models ("potentially
spurious") and `genuine = true` for sound-SAT models. Steps:

1. `reconstruct_hol_model {show_types, show_skolems, show_consts}
   scope formats atomss real_frees pseudo_frees free_names sel_names
   nonsel_names rel_table bounds` returns
   `(reconstructed_model, codatatypes_ok)` (622–627).
2. **The formula** (628–631):
   ```
   genuine_means_genuine =
     got_all_user_axioms andalso none_true wfs andalso
     sound_finitizes andalso total_consts <> SOME true andalso
     codatatypes_ok
   ```
   Every input's origin:
   - `got_all_user_axioms = got_all_mono_user_axioms andalso
     no_poly_user_axioms` (304–305); both conjuncts come out of
     `preprocess_formulas` (301–303) — axiom collection reports
     whether every monomorphic user (nondefinitional) axiom was
     included and whether any polymorphic ones exist (baseline §2b).
   - `none_true wfs` — `wfs` is the raw option list; `none_true
     assigns = forall (snd <> SOME true) assigns` (183). True unless
     the user forced some predicate `wf := true` (which skips the
     termination proof and is potentially unsound).
   - `sound_finitizes = none_true finitizes` (336) — true unless a
     type was forced `finitize := true` without the monotonicity
     justification.
   - `total_consts <> SOME true` (630) — the raw option; forcing
     totality is potentially unsound. (Note the verdict uses the
     *option*, not the per-scope `effective_total_consts` of 465–468
     — a "smart" answer that assumed totality because all types were
     exact does NOT degrade the verdict.)
   - `codatatypes_ok` — from `reconstruct_hol_model` (622–627); the
     `bisimilar_values` post-check in `nitpick_model.ML` (baseline
     §7). Vacuously true with no codatatypes (M3).
3. Message (633–644): "Nitpick found a
   [potentially spurious | ε | quasi genuine] counterexample for
   <scope>:" + the model. (`das_wort_model` = "counterexample" when
   falsifying, "model" otherwise, 596.)
4. Goal-shape hints, only for `genuine = true` models (646–651):
   `has_lonely_bool_var orig_t` (185–186: goal is `Free ∧ _` — the
   Isar "forgot a colon after the lemma's name" typo) and
   `has_syntactic_sorts orig_t` (188–195: a TFree constrained only by
   syntactic sorts — "forgot a type constraint"). Both Isar-specific;
   drop (§5).
5. **"Try again with …" machinery**, only when `genuine = true` and
   NOT `genuine_means_genuine` (653–679):
   - If `no_poly_user_axioms` (654): build the option-suggestion list
     (655–666), one entry per failed conjunct:

     | failing conjunct | suggested setting (verbatim) |
     |---|---|
     | `not got_all_mono_user_axioms` | `"user_axioms" set to "true"` |
     | `not (none_true wfs)` | `"wf" set to "smart" or "false"` |
     | `not sound_finitizes` | `"finitize" set to "smart" or "false"` |
     | `total_consts = SOME true` | `"total_consts" set to "smart" or "false"` |
     | `not codatatypes_ok` | `"bisim_depth" set to a nonnegative value` |

     printed as `Try again with <s1> and <s2> … to confirm that the
     counterexample is genuine` (667–675).
   - Else (polymorphic axioms present): `Nitpick is unable to
     guarantee the authenticity of the counterexample in the
     presence of polymorphic axioms` (676–679).
6. Potential models bump `met_potential` (683–685). Return value is
   always `(genuine_means_genuine, NONE)` (688; the `NONE` is dead,
   §1.10).

### 2.2 Outcome strings (140–144) and how each terminal is reached

| code | string | reached when (see §1.11) |
|---|---|---|
| `genuineN` | `"genuine"` | some sound model with `genuine_means_genuine` was printed (`found_really_genuine`, 917–918) |
| `quasi_genuineN` | `"quasi_genuine"` | sound model(s) printed, none genuine-means-genuine (919–920) |
| `potentialN` | `"potential"` | only unsound models printed (`max_genuine` untouched, `max_potential` decreased, 908–916); or timeout with `met_potential > 0` (930–932) |
| `noneN` | `"none"` | nothing printed, no donno, no skipped scopes (903–907) |
| `unknownN` | `"unknown"` | donno > 0 with genuine budget left (901–902); nothing found but scopes were skipped (907); timeout with no potential model (932); or any wrapper exception (947–965) |

## 3. Complete option table

From `nitpick_commands.ML`. "Default" = `default_default_params`
(36–71) unless noted; "parse" cites `extract_params` (150–288).
PLAN-field column refers to PLAN.md §3.1's MF sub-record (or core
config). M3? per PLAN §4.

| option | type (params field) | default | parsing / validation | M3? | PLAN §3.1 field |
|---|---|---|---|---|---|
| `card` (+ `card <type>`) | `(typ option * int list) list` (`cards_assigns`) | `1-10` | `lookup_ints_assigns read_type_polymorphic "card" 1` (221–223); seq syntax §3.2; min clamp 1 | yes | `mf.card` |
| `max` (+ `max <const>`) | `((string*typ) option * int list) list` (`maxes_assigns`) | none (row `(NONE,[~1])`; ~1 = no cap) | `lookup_ints_assigns read_const_polymorphic "max" ~1` (224); accepted via 99–103, not in defaults table | yes (scope enum consumes it) | **missing from PLAN §3.1 — add** |
| `iter` (+ per-const) | ints assigns (`iters_assigns`) | `0,1,2,4,8,12,16,20,24,28` | line 225, min 0 | M4 (pred unrolling) | `mf.iter` |
| `bits` | `int list` (`bitss`) | `1-10` | `lookup_int_seq "bits" 1` (226) | M4 (binary ints) | `mf.bits` |
| `bisim_depth` | `int list` (`bisim_depths`) | `9` | `lookup_int_seq "bisim_depth" ~1` (227); −1 disables codata | M4 | `mf.bisim_depth` |
| `box` (+ per-type) | bool-option assigns (`boxes`) | `smart` | 228; `parse_bool_option true` — "true"/"false"/"smart"→NONE | M4 (boxing) | `mf.box` |
| `finitize` (+ per-type) | bool-option assigns (`finitizes`) | `smart` | 229 | M4 | `mf.finitize` |
| `mono` (+ per-type) | bool-option assigns (`monos`) | `smart` | 230–231; Auto_Try forces `[(NONE, SOME true)]` | option: M3 (feeds `is_type_monotonic` override); calculus: M4 | `mf.mono` |
| `wf` (+ per-const) | bool-option assigns (`wfs`) | `smart` | 232 | yes (wf funs in M3; verdict input) | `mf.wf` |
| `sat_solver` | string | `smart` | `lookup_string` (233) | yes | `mf.sat_solver` |
| `falsify` | bool | `true` | 234; negation `satisfy` | see §8 Q6 | **not in PLAN §3.1 — decide** |
| `debug` | bool | `false` | 235; suppressed in Auto_Try; forces verbose + show_* + batch_size 1 | yes | `mf.debug` |
| `verbose` | bool | `false` | 236; `debug` implies it | yes (trace level) | core trace (`Feedback` "Refute") |
| `overlord` | bool | `false` | 237; keep temp files, no cache | yes | `mf.overlord` |
| `spy` | bool | `false` (or env `NITPICK_SPY=yes`) | 238 | drop | — (drop, §5) |
| `user_axioms` | bool option | `smart` | `lookup_bool_option` (239) | yes | `mf.user_axioms` |
| `assms` | bool | `true` | 240; negation `no_assms` | yes | core `no_assms` (inverted sense) |
| `whack` | term list | — | `lookup_term_list_option_polymorphic` (241); accepted via 99 | M4 | `mf.whack` |
| `merge_type_vars` | bool | `false` | 242 | drop (front-end monomorphizes) | **not in PLAN §3.1 — drop** |
| `binary_ints` | bool option | `smart` | 243; negation `unary_ints` | M4 | `mf.binary_ints` |
| `destroy_constrs` | bool | `true` | 244 | yes (M3 preproc) | `mf.destroy_constrs` |
| `specialize` | bool | `true` | 245 | M3-or-M4 (PLAN §4 M3: "may land here or in M4") | `mf.specialize` |
| `star_linear_preds` | bool | `true` | 246 | M4 | `mf.star_linear_preds` |
| `total_consts` | bool option | `smart` | 247; negation `partial_consts` | yes (rep choice 465–468 + verdict) | `mf.total_consts` |
| `need` | term list | — | 248; accepted via 99 | M4 (with `needs`-driven bounds) | `mf.need` |
| `peephole_optim` | bool | `true` | 249 | yes (M3 peephole port) | **missing from PLAN §3.1 — add** |
| `datatype_sym_break` | int | `5` | `lookup_int` (250) | yes | `mf.datatype_sym_break` |
| `kodkod_sym_break` | int | `15` | 251 | yes | `mf.kodkod_sym_break` |
| `timeout` | time | `30` (s) | `lookup_time`/`parse_time` (209–212, 252); missing ⇒ 0 | yes | core `timeout` |
| `tac_timeout` | time | `0.5` (s) | 253 | yes (wf tactic) | `mf.tac_timeout` |
| `max_threads` | int | `0` (= platform max) | 254–255, clamp ≥0; forced 1 unless Normal mode | yes | `mf.max_threads` |
| `show_types` | bool | `false` | 256; `debug` ORs it; negation `hide_types` | yes | `mf.show_types` |
| `show_skolems` | bool | `true` | 257 | yes | `mf.show_skolems` |
| `show_consts` | bool | `false` | 258 | yes | `mf.show_consts` |
| `show_all` | meta | — | expands to the three `show_*` (123–126) | yes (sugar) | (sugar over the three) |
| `eval` | term list | — | 259 | yes | core `evals` |
| `format` (+ per-term) | ints assigns (`formats`) | `1` | 260, min 0 | yes (model display) | `mf.format` |
| `atoms` (+ per-type) | strings assigns (`atomss`) | — | `lookup_strings_assigns` (261, space-split 207–208) | yes (model display) | `mf.atoms` |
| `max_potential` | int | `1` | 262–263, clamp ≥0; forced 0 unless Normal mode | yes (=1; >1 is M4) | `mf.max_potential` |
| `max_genuine` | int | `1` | 264, clamp ≥0 | yes (=1; >1 is M4) | `mf.max_genuine` |
| `batch_size` | int option | `smart` (⇒ 50, or 1 if debug) | `lookup_int_option` (265–268), clamp ≥1 | structural in M3 (see §8 Q2) | `mf.batch_size` |
| `expect` | string | `""` | `lookup_string` (269) | yes (selftests) | core `expect` (§6, §8 Q5) |

### 3.1 Negation-style option pairs

`negated_params` (73–94) maps each negative name to its positive:
`dont_box`→`box`, `dont_finitize`→`finitize`, `non_mono`→`mono`,
`non_wf`→`wf`, `satisfy`→`falsify`, `no_user_axioms`→`user_axioms`,
`no_assms`→`assms`, `dont_merge_type_vars`→`merge_type_vars`,
`unary_ints`→`binary_ints`, `dont_destroy_constrs`→`destroy_constrs`,
`dont_specialize`→`specialize`,
`dont_star_linear_preds`→`star_linear_preds`,
`partial_consts`→`total_consts`, `no_peephole_optim`→`peephole_optim`,
`no_debug`→`debug`, `quiet`→`verbose`, `no_overlord`→`overlord`,
`dont_spy`→`spy`, `hide_types`→`show_types`,
`hide_skolems`→`show_skolems`, `hide_consts`→`show_consts`.
Additionally *any* `dont_`/`non_` prefix unnegates generically
(`unnegate_param_name`, 109–114) — this covers per-type forms like
`dont_box "<type>"`. Value semantics on a negated name
(`normalize_raw_param`, 116–127): `["false"]`↦`["true"]`,
`["true"]`↦`["false"]`, `[]`↦`["false"]` (so bare `dont_box` means
`box = false`), any other value passed through. For HOL4 this whole
layer is string-surface sugar; a typed config record doesn't need it
(the SML API sets fields directly), but if we grow a string-option
front end for parity, this is the spec.

### 3.2 Per-item overrides and value syntax

- Per-item key syntax: the raw key is multi-token (`parse_key =
  Scan.repeat1 Parse.embedded >> implode_space`, 294), so
  `card "'a list" = 4-6` stores key `card 'a list`.
  `is_known_raw_param` accepts any key whose first token is one of
  `card max iter box dont_box finitize dont_finitize mono non_mono
  wf non_wf format atoms` (101–103).
- `lookup_assigns read prefix default convert` (196–201): result
  list = `(NONE, convert(global default))` followed by
  `(SOME (read item), convert value)` for every raw param whose key
  starts with `prefix ^ " "`. Consumption site uses `triple_lookup`
  with `type_match`/`const_match` (e.g. nitpick.ML:365, 370, 375,
  379) — most-specific match wins, `NONE` row is the fallback.
- Int-seq value syntax (`int_seq_from_string`, 175–189):
  comma-separated ranges, each `k`, `k1-k2` (either direction:
  `k1 downto k2` when `k1 > k2`, 184), leading `-` for negatives
  (`["", s2]` case, 180); every element clamped to the option's
  `min_int` (`maxed_int_from_string`, 148). Empty result ⇒
  `[min_int]` (192–194). Errors: non-integer ⇒ "Parameter X must be
  assigned an integer value" (167–168) / "… a sequence of integers"
  (185–187).
- Bool(-option) values via `parse_bool_option`
  (nitpick_util.ML:51,232 → Sledgehammer_Util): "true"/"false"
  (+"smart"→NONE when allowed). Times via `parse_time`
  (nitpick_util.ML:52,233): seconds, decimals allowed
  (default `tac_timeout` is "0.5").
- Unknown key ⇒ `error ("Unknown parameter: " ^ key)`
  (`check_raw_param`, 105–107, applied 337).
- Defaults are theory-scoped `Theory_Data` (129–138) mutated by
  `nitpick_params` (352–362, 372–375); our analog is the mutable
  default config + updaters already in `Refute_Core`.

### 3.3 Mode-changing options — drop

`datatype mode = Auto_Try | Try | Normal | TPTP` (nitpick.ML:93).
Mode-sensitive parsing in `extract_params`: card ranges truncated to
`auto_try_max_scopes = 6` in Auto_Try (32, 222–223); `monos` forced
true in Auto_Try (230–231); `debug`/`verbose` suppressed in Auto_Try
(235–236); `max_threads = 1` unless Normal (254–255);
`max_potential = 0` unless Normal (262–263). All of this exists for
PIDE background runs and the TPTP harness — **drop entirely**; the
HOL4 driver is always "Normal". (PLAN §2.3 already scopes the
try-style orchestration to `Refute_Core`'s registry, minus PIDE.)

## 4. Statistics / timing

What Isabelle reports (all print-only, nothing structured):

- Timestamp at start, verbose (252–253).
- wf verdict per (co)inductive predicate, verbose (307–317).
- Monotonicity / finitization messages, verbose (396–418).
- Solver choice + configured solvers, verbose (439–447).
- "Skipping N scopes …" (890–894).
- Per-batch, verbose: "Batch j of n: Trying k scopes: <scope
  descriptions>" (792–809).
- Kodkod warnings (607–608) and errors (782).
- Scope accounting in failure messages via `excipit`: "Nitpick
  <checked | could not find … It checked | ran out of time after
  checking> m of n scopes" (862–884, used 902, 909–915, 931).
- "Total time: <t>" verbose (933) — `Time.now () - time_start`.
- The spy line (251, 934) — drop.

Our `counterexample.stats : (string * int) list` (Refute_Core.sml:28)
— `format_stats` currently renders keys `"size"` and `"msec"`
(Refute_Core.sml:713–727). Proposed MF stats keys (all cheap
counters the driver already maintains as refs):

| key | source |
|---|---|
| `msec` | `Time.now () - time_start` (202, 933) |
| `scopes` | `length (!scopes)` (897) |
| `scopes_skipped` | `skipped` (886) |
| `scopes_checked` | the `excipit` unsat count (868–875) |
| `problems` | `length (!generated_problems)` (600, 827) |
| `batches` | `length batches` (926) |
| `kodkod_calls` | count of `KK.solve_any_problem` invocations (704) |
| `donno` | final `donno` (problem-gen failures + Kodkod errors, 820, 783) |
| `met_potential` | `!met_potential` (602, 685) |

The per-model card assignment goes in the existing
`scope : (hol_type * int) list option` field of `counterexample`
(Refute_Core.sml:27), rendered like Nitpick's "for card 'a = 3 …"
(`pretties_for_scope`, used at 640–642).

## 5. PIDE/Isar-specific machinery to drop

Enumerated, with lines:

1. `mode` datatype and every `mode = …` test: `Auto_Try | Try |
   Normal | TPTP` (nitpick.ML:93, 95), TPTP SZS output (`print_t`
   at 224, 614–621, 645, 877, 905, 954–964), Auto_Try output
   queueing (the `outcome` Synchronized queue and `pprint`
   switching, 213–218; returned at 935), "Auto Nitpick" wording
   (635).
2. `Proof.state`/`Proof.context`/`theory` plumbing: parameters of
   `pick_nits_in_term`/`pick_them_nits_in_term` (199–204, 940–941),
   `pick_nits_in_subgoal` wholesale (984–997) including
   `Proof.raw_goal`, `Logic.goal_params`, `Assumption.all_assms_of`,
   and `extract_fixed_frees`/`is_fixed_equation`/`subst` (972–982) —
   replaced by `Refute_Core.problem` + instance data (§9).
3. Pretty/`writeln`/`tracing` machinery (214–229, 320–324) —
   replaced by `Feedback.HOL_MESG` + the "Refute" trace variable
   (Refute_Core.sml:606–612).
4. `spying spy` (251, 934) and the `NITPICK_SPY` env var
   (nitpick_commands.ML:238) — drop.
5. Isar goal-shape hints: `has_lonely_bool_var` ("forgot a colon",
   185–186, 647–648) and `has_syntactic_sorts`/`syntactic_sorts`
   ("forgot a type constraint", 188–195, 649–650) — HOL4 has no
   sorts and no Isar lemma syntax; drop both.
6. `merge_type_vars`/`merged_type_var_table_for_terms` (257–265) —
   the front end monomorphizes; drop (with the option, §3).
7. Schematic-tyvar `error` (299–300) — becomes an internal assert.
8. Outer syntax: `nitpick`/`nitpick_params` commands, `parse_key`/
   `parse_value`/`parse_param(s)` scanners, `Toplevel` glue
   (nitpick_commands.ML:294–302, 333–375), the `Theory_Data` default
   store (129–138) — replaced by the typed config record + updaters.
9. `Try.tool_setup` registration and `auto_try_max_scopes`
   (nitpick_commands.ML:30–32, 377–380) — replaced by
   `Refute_Core.register_backend` (weight 50 per PLAN §2.3).
10. `handle_exceptions` Isar error rendering (nitpick_commands.ML:
    304–331) — exceptions become `Unknown [reasons]` per
    `Refute_Core.run_backend` (801–818) plus `HOL_ERR` for user
    errors.
11. `Config.get ctxt KK.kodkod_scala` (693) and the Scala path —
    D5: external Kodkodi only, `HOL4_KODKODI` env var.
12. Mode-dependent parameter mangling in `extract_params` (§3.3).
13. Historical registration aliases (146–154) and
    `register_frac_type`/codatatype/postprocessor *global* wrappers
    (62–69) — HOL4 gets its own registration API (PLAN §3.4/§3.5).
14. `Synchronized.var`-based outcome queue (213) — single-threaded
    result value suffices (our parallelism is at the backend-race
    level in `Refute_Core`).

## 6. How `expect` works

- Surface: `expect` is a plain string option (nitpick_commands.ML:
  269, accepted at 99–100), default `""`.
- Semantics (nitpick.ML:967–968): after the outcome code is
  computed — *including* the exception-mapped ones —
  ```
  if expect = "" orelse outcome_code = expect then outcome
  else error ("Unexpected outcome: " ^ quote outcome_code)
  ```
  Valid values are exactly the five outcome strings (140–144):
  `genuine`, `quasi_genuine`, `potential`, `none`, `unknown`.
- It asserts by raising `error` — Isabelle's Nitpick regression
  suite (`Nitpick_Examples`) is just theories whose every `nitpick`
  call carries `expect = genuine` etc.; a mismatch fails the build.
- HOL4 mapping: `Refute_Core` already has
  `expect : expectation = ExpectCex | ExpectNone | ExpectUnknown |
  NoExpectation` checked in `check_expect` (Refute_Core.sml:40–44,
  836–845), which raises `HOL_ERR`. That is coarser than Nitpick's
  five-way string: `ExpectCex` cannot distinguish
  genuine/quasi/potential, which the M3 acceptance criteria need
  ("refutes … with genuine verdicts; correct potential-only
  behavior"). See §8 Q5.

## 7. M3 vs M4 split for driver features

Per PLAN §4 (M3: plain datatypes SUA + sym break, records, unary
nat/int, sets/functions, wf-recursive functions, model
reconstruction, sound/unsound pairs, genuine/potential verdicts;
M4: mono calculus + scope pruning, specialization + boxing complete,
inductive predicates, codatatypes/bisim, quotients, binary ints,
`iter`/`bits`/`bisim_depth` surface, batching + incremental
multi-model):

**In the M3 driver:**
- Goal setup, negation, hol_ctxt assembly, preprocess call (§1.2–1.3).
- wf hook: `wf_cache`, `wfs` overrides, `tac_timeout`, TotalDefn
  tactic (§1.4) — needed for wf-recursive functions and the verdict.
- Mono *partition* with `unique_scope` short-circuit, user `mono`
  override, and `is_type_fundamentally_monotonic` (datatypes are
  fundamental — the common case); `is_type_actually_monotonic`
  stubbed to `false` until M4 (its only cost is coarser scope
  blocks, never unsoundness — a nonmono classification is always
  safe, it just enumerates more scopes).
- Scope enumeration via `all_scopes` with `bitss = [0]`-equivalent /
  `bisim_depths = [~1]` degenerate rows (bits/bisim options are M4;
  `all_scopes` still needs the arguments).
- `problem_for_scope` with the `unsound` flag, TOO_LARGE/TOO_SMALL
  recovery, `too_big_scopes` pruning (§1.8).
- `run_batch` + `solve_any_problem` + `run_batches` structurally
  complete (§1.9–1.11), including the sound/unsound pair discipline,
  `co_js` pruning, `donno` accounting, trivially-false warning, and
  the full verdict table — all of this is exercised even with
  `max_potential = max_genuine = 1`.
- Timeout: absolute deadline + `check_deadline` + Kodkodi
  `-max-msecs` (§1.12).

**Deferred to M4 (mark in code with `(* M4 *)`):**
- `is_type_actually_monotonic` / `Refute_ModelFinder_Mono` call (360–363) and
  the finitization classification (374–384, 405–418) with
  `sound_finitizes` then genuinely varying.
- `incremental`, `max_solutions > 1`, `-solve-all`, incremental-SAT
  forcing (426–438, 698–699) — with maxes clamped to 1 in M3 the
  code path is present but degenerate.
- Codatatype recheck: `codatatypes_ok` from `bisimilar_values` — in
  M3 `reconstruct_hol_model` has no codatatypes and must return
  `true` there.
- `iter`/unrolling, `bits`/binary ints, `bisim_depth` scope rows;
  `whack`, `need` terms.
- `batch_size > 1` if Q2 (§8) resolves to defer.

**Verdict degeneration in M3.** With no `finitize` option surface
(`finitizes = []` ⇒ `sound_finitizes = true` since
`none_true [] = true`, 183) and no codatatypes
(`codatatypes_ok = true`), the formula (628–631) collapses to:

```
genuine_means_genuine =
  got_all_mono_user_axioms ∧ no_poly_user_axioms ∧
  none_true wfs ∧ total_consts <> SOME true
```

So in M3, `quasi_genuine` can trigger only via: (a) user axioms not
all collected (`user_axioms` interplay in axiom collection — live in
M3 preproc), (b) polymorphic axioms present (possible in HOL4 even
with a monomorphic goal, since collected definitions/axioms may
retain their own type variables), (c) a `wf := true` override,
(d) `total_consts := true`. The corresponding four "Try again with"
hints are reachable; the `bisim_depth` hint is not. `potential` is
fully reachable in M3 (unsound problems exist from day one — M3
acceptance explicitly requires potential-only behavior on
essentially-existential goals over num). `none`/`unknown` reachable
as in §2.2.

## 8. Open design questions (owner-decision candidates)

**Q1 — Timeout budgeting without PIDE.** Isabelle threads one
absolute deadline through everything (§1.12) and relies on the
physical `Timeout.apply` (+1 s bonus) as backstop. In our stack,
`Refute_Core.run_backend` already wraps the whole backend `run` in
`Timeout.apply (#timeout cfg)` (Refute_Core.sml:804–809), so the MF
driver would be killed at exactly the moment its own deadline logic
wants to produce the "ran out of time after checking m of n scopes"
+ `potential`/`unknown` verdict (930–932). Options: (a) MF driver
computes `deadline = now + timeout − ε` internally and returns
before the core Timeout fires (Isabelle's bonus, inverted);
(b) Refute_Core passes an explicit deadline to backends;
(c) accept losing the timeout verdict (plain `Unknown ["mf timed
out"]`). Recommendation: (a) — self-contained, no seam change,
preserves Nitpick's timeout verdicts including
timeout-with-potential ⇒ `potential`.

**Q2 — Two problems per scope from day one, and batch_size.** What
unsound problems buy (verified in source): (i) *potential*
counterexamples for goals whose sound encoding is UNSAT/trivially
false — the only possible answer for essentially-existential goals
(warning text 838–849), and M3 acceptance requires exactly this;
(ii) the `co_js` early-UNSAT pruning — an UNSAT unsound sibling
kills its sound problem without solving it (736–748); (iii) the
trivially-false diagnostics (829–854). Cost: ≤2× problems per
Kodkodi call, mitigated by the per-problem `delay` (175–181,
522–526) and by the `problems_equivalent` dedup when the pair is
identical (817–819). Recommendation: keep the pair discipline in M3
— it is required by acceptance and the mechanism is only ~40 lines
of the batch loop. Separately: run with `batch_size` default 50 as
in Isabelle (the batching code is structural; PLAN §4 lists
"batching + incremental multi-model" under M4, but batching cost in
M3 is near-zero since `chunk_list` + the loop must exist anyway even
for size-1 batches). Owner call: batch_size default 50 in M3
(recommended) vs pin to 1 until M4.

**Q3 — Interrupt/timeout vs the external Kodkodi process.** Isabelle
kills the bash job through its process-group machinery; we invoke
via `Systeml` (HolSmt pattern). A Poly/ML `Interrupt`/`Timeout` in
the driver thread does not kill a running JVM subprocess.
Options: (a) rely on Kodkodi's own `-max-msecs` (always passed) and
accept orphaned JVMs only on user interrupt; (b) spawn via a
process-group / PID capture and kill on the exception path.
Recommendation: (b) inside `Refute_Forl`, since REFUTE_TAC in an
interactive session will be interrupted often. (Needs a small
verified probe of `Systeml`/`Unix.execute` capabilities — not yet
done; flagging as the one unverified implementation detail here.)

**Q4 — Port the dead code faithfully or simplify?** Two verified
vestiges: the `filter ((= SOME true) o snd)` on potential models
(718–721, dead because `print_and_check_model` always pairs with
`NONE`, 682–688) and the `is_some (!checked_problems)` guard (879).
Recommendation: simplify both in `Refute_ModelFinder` with a comment citing
this report; keep `print_and_check_model`'s *shape* (returning
`genuine_means_genuine`) since `found_really_genuine` needs it.

**Q5 — `expect` granularity.** Nitpick's five-way string vs
`Refute_Core.expectation`'s four constructors (§6). M3/M4 acceptance
needs to assert genuine-vs-potential. Options: (a) extend
`expectation` (e.g. `ExpectGenuine | ExpectQuasi | ExpectPotential`
refining `ExpectCex`); (b) MF-only expect string in the mf
sub-record checked inside the backend, core `expect` untouched;
(c) selftests inspect `certainty` directly and skip `expect`.
Recommendation: (a) — one mechanism for all backends, matches the QC
genuine/potential split we already have via `certainty`.

**Q6 — `falsify`/`satisfy`.** Nitpick's `falsify = false` turns the
tool into a *model finder* (messages switch "counterexample"→"model",
596, 318; SZS strings 618). Refute's public contract is
counterexamples. Options: keep the field (cheap: it only gates the
negation at 254–255 and wording) vs drop. Recommendation: keep in
the mf sub-record, default true, undocumented until someone wants
`Refute.find_model` — dropping it bakes the negation in at several
message sites.

**Q7 — PLAN §3.1 gaps found while tabulating (§3).** `max`
(per-constructor cap — consumed by `all_scopes` in M3) and
`peephole_optim` (consumed by `problem_for_scope` at 475 in M3) are
absent from PLAN §3.1's MF field list; `merge_type_vars` is
rightly absent (drop). Owner should bless adding the two fields.

**Q8 — Where MF hooks into the orchestration seam** (see §9): the
current `refute_problem` applies QC-specific preprocessing to every
backend and short-circuits on `NotExecutable` before any backend
runs. Restructure required; options in §9.

## 9. HOL4 integration sketch — the Refute_Core seam

What exists (all verified in `src/HolRefute/Refute_Core.sml`):

- Backend record (82–86): `{name : string, weight : int, configured :
  unit -> bool, run : config -> instance list -> outcome}` — note
  `run` takes `instance list`, not `problem` (PLAN §3.1 shows
  `problem`; the code has since moved to instances).
  Registration/selection: `register_backend` (683–690),
  `selected_backends` filters by `#configured` (698–708) — MF's
  `configured` = `Refute_Forl.is_configured()` probing
  `HOL4_KODKODI` (PLAN §3.5), so an unconfigured Kodkodi simply
  drops MF from the race.
- Instance record (75–80): `{goal, original, evals, card,
  size_matters}` where `original = list_mk_imp (assumptions, goal)`
  *before* QC normalization (559) and `goal` is the
  normalized/quantifier-expanded/monomorphized body.
- Orchestration `refute_problem` (847–891): `preprocess cfg problem`
  → on `NotExecutable` returns `Unknown` **without running any
  backend** (853–854); otherwise races backends via
  `ParList.get_some`/`get_first` (862–867) with each backend under
  `Timeout.apply` + exception→`Unknown` conversion (`run_backend`,
  801–818; re-raises `Interrupt` at 813).

**Division of labor vs `nitpick.ML`** — what Refute_Core already
does that nitpick.ML re-does, and what remains for `Refute_ModelFinder`:

| concern | nitpick.ML | Refute_Core today | Refute_ModelFinder must |
|---|---|---|---|
| assumptions | `assms` gate (238–240), Isar extraction (994) | `no_assms` gate + `list_mk_imp` into `original` (556–559) | consume `#original` (or re-split it); apply nothing further |
| universal closure / frees | frees kept free; `close_form` inside preproc; `real_frees` = cex variables (298) | `strip_outer_forall_body` twice (560–561) — outer ∀s stripped, vars free | same contract: free vars of `#original`'s conclusion are the countermodel bindings |
| negation | `goal ⟹ False` when `falsify` (254–255) | **nowhere** — QC tests for `F` directly | do the negation itself (falsify) |
| monomorphization | rejects schematic tyvars (299–300) | instantiates all tyvars with `rf1..rfN` per instance (564–589) | assert monomorphic; use per-instance goals |
| executability gate | none (not needed) | `nonexecutable_constants` check aborts everything (590–602, 853–854) | **must not apply** — see below |
| quantifier expansion | preproc's own (skolemize etc.) | `expand_quantifiers` over enumerable types (402–447) | ignore `#goal` (expanded form); MF has its own preproc |
| timeout | absolute deadline + physical backstop | `Timeout.apply` around `run` (804–809) | internal deadline (§8 Q1) |
| verdict → result | outcome strings | `certainty` in `counterexample` (15–18); `outcome` (30–33) | map: genuine→`Genuine`, quasi→`QuasiGenuine reasons` (reasons = the "Try again with" suggestions of §2.1), potential→`Potential reasons`, none→`NoCounterexample`, unknown→`Unknown reasons` |
| expect | five strings (967–968) | four-way `check_expect` (836–845) | §8 Q5 |
| stats | prints only | `stats`/`format_stats` (711–727), `scope` field (27) | fill per §4 |

**The precise seam problem.** `refute_problem` line 853:
`case preprocess cfg problem of NotExecutable reasons => Unknown
reasons` — the QC executability gate (`nonexecutable_constants`,
495–519, called at 592–595) and the unexpanded-binder check
(597–598) run before backend selection and veto *all* backends. A
goal that is not EVAL-executable but perfectly Nitpick-able (e.g.
one with an unbounded existential, or an underspecified constant)
would never reach MF. Also `preprocess`'s `expand_quantifiers` and
`normalize` mutate `#goal` in QC-specific ways, and `NotExecutable`
is the wrong answer for MF even when true. Required restructure
(owner decision, §8 Q8) — candidate shapes:

  (a) move `preprocess` into the QC backends' `run` (the
  `instance list` argument becomes problem-level data: original
  goal, assumptions, evals, monomorphic instantiations);
  (b) keep shared monomorphization in Refute_Core but make the
  executability/binder gate per-backend (a
  `preprocess : problem -> preprocess_result` field in the backend
  record, or a flag on `NotExecutable` that only excludes QC
  backends from the race instead of short-circuiting);
  (c) MF-specific: give MF the *problem* (goal + assumptions +
  evals) plus the monomorphized instances, bypassing `preprocess`.

  Minimal-diff recommendation: (b) — `refute_problem` computes
  instances unconditionally (monomorphization is backend-agnostic
  and MF wants it too), attaches the executability verdict as data,
  and each backend decides applicability; MF uses
  `#original`-derived goals and ignores the QC gate.

**Config**: the config record (62–73) has no MF sub-record yet —
M3 adds `mf : mf_config` next to `qc`, with the fields of §3
(including the two gap fields of §8 Q7), defaults exactly Isabelle's
(§3 defaults column), and updaters in the existing style. Sub-record
fields that duplicate core config (`timeout`, `evals`, `expect`,
`no_assms`, verbosity) stay core-level, per the table in §3.

**Result plumbing**: MF's counterexample fills `bindings` from the
reconstructed model's free-variable assignments (`real_frees` ↔
`free_names`, nitpick.ML:298, 626), `evals` from reconstructed
`eval` terms, `cert` via `Refute_Cert` when the goal is executable
(PLAN §3.2 — certification attempted; otherwise the §2 verdict
decides `certainty`, `cert = NONE`), `scope` from the model's
`card_assigns`, `substrate = "kodkod"` (the field exists since M2,
Refute_Core.sml:22).

One orchestration nuance to carry into selftests: `refute_problem`
treats *any* `Counterexample` as decisive (`decisive`, 787) — a
`Potential`-only MF result would win the race and stop QC. Nitpick
itself keeps searching after potential models (that is what
`max_genuine` is for); whether a Potential outcome should be
decisive at the front end interacts with `genuine_only` /
`abort_potential` (config fields exist, 66–67) and is currently
unhandled for MF — fold into §8 Q8's restructure discussion.
