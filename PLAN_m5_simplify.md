# PLAN — M5 simplify follow-ups

Follow-up work for the findings raised by the `/simplify` review of the
`nitpick` branch and **deliberately not applied** in commit `b124da2`
("HolRefute: remove dead code and reuse shared helpers").  That commit
took the mechanical subset: dead code, dead writes, helper reuse, one
hoisted `Ho_Net`.  Everything below was skipped because it changes a
seam, changes behaviour, or is large enough to deserve its own commit.

Line numbers are as of `b124da2` and are approximate — anchor on the
function name, not the number.

Quality gate for every item: `HOLSELFTESTLEVEL=2 Holmake` in
`src/HolRefute/`.  Level 2 is not optional; it is the only place the
cross-substrate conformance, candidate-stream equality, and Cv
cleanliness suites run.

---

## 1. Decisions

All decided.  No open questions.

| # | Decision | Choice |
|---|---|---|
| D1 | Narrowing's place in the QC/substrate machinery | Own backend `run` + `Refute_Cert_Narrow` split, **then** a declared substrate capability that deletes the six ad-hoc guards.  Two commits. |
| D2 | Smart-generator gate double compile | Fold `executable_exception` into the `requirement` datatype; reuse the gate's compiled artifact.  **See §1.1 — the payload must stay `bool`.** |
| D3 | `extract_tests_hook` global ref | Pass the extractor through `register_substrate`, delete the ref and the "extractor is not installed" path. |
| D4 | Harvest indexing | Make the theory hook O(1); index on first demand via `seed_harvest_theory`.  Delete the two always-zero counters. |
| D5 | cv exhaustive short-circuit | Add `first_hit` to `refuteTheory`, cv-translate it, restore the `skip` counter.  Level-2 conformance is the check. |
| D6 | `strict_expression` / `lazy_expression` | Unify behind `classify : term -> term_form`.  Resolve the `is_char_list` divergence first, with a test. |
| D7 | QC backend family | Add `Refute_QC.qc_backend_names ()`; `qc_only` calls it; the list **includes** `narrowing`. |
| D8 | Everything in Themes 6b–6e, 7, 8a–8g | Apply as described below.  Exception: 7d is measure-first. |

### 1.1 Correction to D2

The option as sketched was

```sml
ExecutableGoalUnless of config -> instance list -> selection option
```

That does not typecheck.  `requirement` lives in `Refute_Core`, and
**`Refute_Eval` depends on `Refute_Core`** (`Refute_Eval.sig:87,89` name
`Refute_Core.config`), not the other way round.  `Refute_Core` therefore
cannot name `selection` or `compiled_test` without inverting the layering
— which is exactly the kind of thing this plan exists to remove.

Resolved shape, which delivers everything D2 promised:

```sml
(* Refute_Core — payload stays bool, field disappears *)
datatype requirement =
    AnyGoal
  | ExecutableGoal
  | ExecutableGoalUnless of config -> instance list -> bool
```

* The illegal `requires = AnyGoal` + `executable_exception = SOME p`
  combination becomes unrepresentable, and ~20 `executable_exception =
  NONE` lines plus ~25 selftest sites go away.  (Simpl #5: done.)
* The **artifact reuse lands in `Refute_QC`**, which already owns both
  ends — `smart_gate_override` (≈787) and `strategy_run` (≈909) are in
  the same module.  A module-local ref carries the compiled selection
  from gate to run.  (Efficiency #1 / Altitude #5: done.)

No layering inversion, both goals met.

---

## 2. Sequencing

Ordered by risk and by who touches whose record.  `substrate` lives in
`Refute_Eval`; `backend` lives in `Refute_Core`; W4 and W5 touch
different records and are independent of each other.

```
W1  small cleanups            (8a–8g)          independent
W2  contained efficiency      (7a,7b,7c,7e,7f) independent
W3  narrowing own run + Cert  (D1 stage 1)
W4  substrate capability      (D1 stage 2)     after W3
W5  requirement + artifact    (D2)             independent of W3/W4
W6  extractor via register    (D3)             after W4  (both touch
                                                register_substrate)
W7  extraction dedup          (6b–6e)          after W4 (6e is urgent —
                                                see note)
W8  classify unification      (D6)             after W7
W9  cv first_hit              (D5)             independent
W10 harvest hook              (D4)             independent
W11 qc_backend_names          (D7)             last (behaviour change)
```

W1, W2, W9, W10 can proceed in any order at any time.  If the sequence
is interrupted, stop after any completed W — each is a green commit.

**Note on 6e:** it is filed under "extraction dedup" but it is the
highest-severity item in this plan.  If time is short, pull it forward
ahead of W3.

---

## 3. Work items

### W1 — Small cleanups (Theme 8a–8g)

One commit, or several if it reads better.

* **8a** `Refute_EvalCompute` (≈334–374) is a hand-copy of the held
  theory bracket in `Refute_EvalCv` (≈1474–1497): `ref (NONE :
  theory_bracket option)`, `Thread_Attributes.uninterruptible`, raw
  `Mutex.lock Refute_EvalEnum.theory_mutex`, `Exn.capture
  close_theory_bracket` + clear + unlock.  The copies already differ —
  Cv's `start` does not roll back on failure, Compute's does.
  → Add a `held_bracket` abstraction to `Refute_EvalEnum` owning the
  ref, the lock pair and the `uninterruptible` wrapper, with an
  extra-teardown callback (Cv passes `fn () => runners := []`, Compute
  `fn () => definition := NONE`).  Take the rolling-back variant.
  Also collapse Compute's `active` + `definition` (always set and
  cleared together) into one `ref (NONE : (theory_bracket * defn) option)`.
  *This is a process-global mutex with two independent implementations;
  a missed unlock deadlocks the session.  Highest priority in W1.*

* **8b** Rename `Refute_Names.sml` → `Refute_ModelFinder_Names.sml`;
  delete the `structure Refute_Names = Refute_ModelFinder_Names` alias
  at the tail and Holmakefile lines ≈35–46 (and adjust 27/28/32).
  **Precondition:** `refuteTableZooScript.sml:5` lists `Refute_Names` in
  its `Libs` line — update it in the same commit or the alias is not
  dead and the rename breaks the build.

* **8c** `matching_postprocessors` (`Refute_ModelFinder_Model` ≈191):
  replace `take_first` / `before` / `has_more_general` / the O(n³)
  `order` loop with one `Listsort.sort` on the key
  `(number of strictly-more-general matches, serial)`.  `fun before`
  shadows the SML basis and is the source of the two pre-existing
  compile warnings — they should be gone afterwards.
  Then extract one `insert_postprocessor` used by **both**
  `register_term_postprocessor` (≈245) and
  `prepare_rat_term_postprocessor` (≈312): they disagree today, the
  original preserving list position and the new one prepending, which
  contradicts the contract stated at ≈165.  Preserve position.

* **8d** Delete `Refute_EvalEnum.has_enum` and
  `Refute_QC.plan_uses_smart` (both pure renames of
  `Refute_Eval.plan_uses_enum`); use the original at all call sites.
  A trust-relevant predicate should have one name.

* **8e** `Refute_Narrow.termlist_of` (≈602) and `alltermlist_of` (≈640)
  are the same traversal, differing only in scalar-vs-list state and
  one-branch-vs-all-branches.  Keep the list-valued one, parameterised
  by a branch selector; `termlist_of` becomes `hd (generic choose_one …)`.

* **8f** `Refute_EvalEnum.match_patterns` (≈410) hand-builds case terms
  in ~30 lines — `case_const_of`, `match_type`/`inst`, `List.take` of
  the branch types, `list_mk_icomb`.  `TypeBase.mk_case` does it from a
  scrutinee and (pattern, body) pairs, and `Refute_Narrow` ≈764 already
  uses it.  The branch set here is exhaustive over `constructors_of`,
  so `mk_case` applies directly.

* **8g** Move `Refute_Narrow.cartesian` (≈146) into `selftest.sml`
  beside its only caller.  The comment immediately below it already
  says the complete enumeration "is not part of the engine at all; it
  lives in selftest.sml", so today that comment is false.

**Verify:** level-2 gate.  8b additionally needs a clean-tree
`Holmake` (the rename changes dependency discovery, so a stale
`.hol/objs` can mask a missing edge).

---

### W2 — Contained efficiency (Theme 7)

* **7a** `Refute_QC.compile_plan` (≈73) allocates `smart_context_cache`
  per call, and `strategy_run` maps `compile_plan` over every instance —
  so `MFH.make_context`, which runs `live_userdefs ()` over
  `Term.all_consts ()` and every definition of every ancestor theory,
  runs **once per monomorphic instance** (10× for the default
  cardinality sweep).  The per-relation `analyses` memo is scoped the
  same way.
  → Hoist both to `strategy_run` (all instances share one theory and one
  `mf` config) and thread them in.  If threading is ugly, make them
  module-level refs invalidated from a `Theory.register_hook`, exactly
  as `Refute_SmartGen.invalidate_enumerator_cache` already does.

* **7b** `Refute_EvalCompute.enum_values` (≈381) rebuilds
  `map (fn ty => mk_list (exhaustive_terms ty size, ty))
  (#generator_types data)` on **every** `Enum`/`SmartGuard` node visit,
  though `size` and `#generator_types` are fixed for the whole run.
  → Restructure as `fun enum_values size = let val generators = … in
  fn program => fn inputs => … end`, or memoise on `size` beside
  `definition`.
  Same file, `match_enum_terms` (≈131): compute `bound = additions @
  environment` inside the two branches that read it (the constructor
  branch never does), and cons instead of `additions @ [(pattern,
  value)]` — bindings are distinct by construction.

* **7c** `Refute_Narrow.update` (≈456) does `List.nth`, `List.take`,
  `@`, `List.drop`, then a full `ball`/`bexists` refold over all
  branches, though exactly one branch changed — five traversals per
  test; `find` (≈438) scans twice more with polymorphic `=` against
  `Unevaluated`.  Branch count is **256 for `char`**, so per-node work
  is O(A²).
  → One recursive replace-and-fold pass; cache the first-unevaluated
  index in the `Constructor` node so `find` is O(1); replace the
  polymorphic `=` with `fun is_unevaluated Unevaluated = true | _ = false`.
  `Lib.apnth` is a ready-made splice, but note it raises `Lib.ERR`
  where the current code relies on `Subscript` — adjust the
  `InvalidPath` handler if you use it.

* **7e** `Refute_SmartGen.check_relation` (≈930): `check` strictly maps
  `check_clause` over all clauses although the next line discards
  everything unless all succeed.  The first `infer_clauses` iteration
  checks 2^arity modes and only a handful survive, so failing modes
  dominate and each pays C full `check_clause` calls.
  → Short-circuit on the first `NONE`.
  Then: `materialize` (≈998) re-runs `check_clause` for every surviving
  mode, redoing exactly what the final fixpoint iteration computed and
  threw away — carry the `moded_clause list` in the table and have
  `same_mode_table` compare only the `(mode, bool)` projection.

* **7f** `Refute_Narrow.select_for_config` (≈1085) computes the PNF
  prefix and returns `Pnf {prefix, body}`, but
  `compile_narrowing_instances` discards it (`Refute_QC` ≈852, pattern
  `(_, problem)`), so `pnf_case_bindings` and the `partial_universal`
  test call `pnf_of` again per recorded candidate.
  → Thread the prefix through the `entries` tuple
  `compile_narrowing_instances` already builds.  The cost is secondary;
  the point is that two independent derivations must agree, and if
  `select_for_config` ever prenexes differently the reported bindings
  silently disagree with the formula actually searched.

* **7d 
 — MEASURE FIRST, DO NOT GUESS.** `Refute_Cert.constructors_of`
  does an uncached `TypeBase.fetch` + `cinst` at every shape and pattern
  node; a type-keyed `Redblackmap` memo local to `certify_case_tree` is
  an unambiguous win, so **do that part**.  The adjacent `size_cache`
  (≈248) looks up with `cached = shape` — polymorphic structural
  equality on whole `case_shape` trees.  Whether that helps or hurts
  depends on whether Poly/ML short-circuits on pointer identity for the
  shared DAG nodes `shape_of` produces.  **Establish that before
  touching it**; if it does not short-circuit, replace the assoc list
  with a `Redblackmap` keyed on `(depth, ty)`; if it does, leave it.

**Verify:** level-2 gate.  For 7a/7b, confirm the win with a timed
`refute` on a smart-generator goal before and after — these are the two
items whose whole justification is cost.

---

### W3 — Narrowing gets its own run, `Refute_Cert` gets its job back (D1, stage 1)

`Refute_QC.strategy_run` is ~230 lines serving three different searches,
forking on `strategy = Narrowing` at ≈919, 923, 933, 962, 977, 985,
1032, 1046, 1084, 1115, plus `narrowing_schedule` vs `schedule` and
`narrowing_states` (≈994) allocated per instance even for
exhaustive/random.  Indentation has already collapsed: ≈981–1127 sits at
a different `let` level from ≈976–980.

1. Extract the narrowing path into its own `run`, owned by the narrowing
   side (`Refute_Narrow`, or a new `Refute_QC_Narrow` if the dependency
   direction gets awkward).  It shares only `record_candidate`,
   `close_tests` and reporting with `strategy_run`.
2. Narrowing-only invariants move with it — in particular "potentials
   retry at the *next* depth, not recursively", which is currently an
   `if` buried in a callback rather than a property of the loop that
   owns it.
3. `strategy_run` keeps exhaustive and random only.  `narrowing_states`
   stops being allocated for them.
4. Split `certify_case_tree` (~320 of `Refute_Cert`'s 478 lines) into
   `Refute_Cert_Narrow`.  `Refute_Cert` keeps `certify`, `replace`,
   `grounding_failure` and loses its hard dependency on
   `Refute_Narrow.prenex_conversion` (≈164).
5. Update `Holmakefile` edges and the `README` module description —
   the README currently calls `Refute_Cert` "EVAL-based counterexample
   certification", which stopped being true when narrowing landed.

**Verify:** level-2 gate.  This is a pure move; the candidate stream
must be byte-identical, and the level-2 conformance suite is what says so.

---

### W4 — Declared substrate capability (D1, stage 2)

Today the same rejection is hand-written at six sites with four
wordings:

```
Refute_EvalCompute  ≈764  "narrowing requires the native substrate"
Refute_EvalCompute  ≈780  "narrowing is not installed"
Refute_EvalCv      ≈1449  "narrowing is not installed"
Refute_EvalCv      ≈1556  "narrowing requires the native substrate"
Refute_EvalCv      ≈1560  "narrowing is not installed"
Refute_EvalSML      ≈516  "narrowing requires a prenex problem"
Refute_EvalSML      ≈519  "narrowing requires the native substrate"
Refute_Extract     ≈4293  "narrowing requires the native lazy substrate"
```

plus four dead arms that exist only for match exhaustiveness on a value
the substrate rejects at the door (`Refute_EvalCv` ≈1468, ≈1522,
`Refute_EvalCompute` ≈716, ≈733).

1. Add a capability to the `substrate` record in `Refute_Eval`:
   ```sml
   accepts : qc_problem -> bool
   ```
2. `select_registered` consults it, so the `Auto` fallthrough skips a
   non-narrowing substrate **structurally** and reports one uniform
   reason.
3. Delete all eight guards and all four dead arms.
4. `NativeSML` returns `true` for `Pnf`; Cv and Compute return `false`.

The three narrowing-only `candidate` fields (`ground_env`, `case_tree`,
`run_depth`) stay `option` — they are genuinely optional per candidate,
not per substrate, so a capability does not remove them.  Do not chase
that.

**Verify:** level-2 gate, plus a deliberate check that selecting Cv
explicitly on a narrowing goal still reports `Unknown` (not a
fallthrough) — CLAUDE.md: "an explicitly selected substrate never falls
through".

---

### W5 — `requirement` absorbs the gate, `Refute_QC` reuses the artifact (D2)

Per §1.1.

1. `Refute_Core`: `datatype requirement = AnyGoal | ExecutableGoal |
   ExecutableGoalUnless of config -> instance list -> bool`.  Delete the
   `executable_exception` field.  Rewrite `meets_requirement` (≈1432) as
   a flat three-arm case.
2. Delete every `executable_exception = NONE` (≈20 in `src/`,
   ≈25 in `selftest.sml`); `Refute_QC` ≈1144's `SOME
   smart_gate_override` becomes `requires = ExecutableGoalUnless
   smart_gate_override`.
3. In `Refute_QC`, add a module-local
   `ref (NONE : (plan list * selection) option)`.  `smart_gate_override`
   stashes its compiled selection there instead of `#close`ing it;
   `strategy_run` consumes it when the plans match and compiles fresh
   otherwise.
   **A live `compiled_test` in a ref holds a theory bracket.**  Close on
   every abandonment path — gate returns false, `strategy_run` never
   runs, exception, interrupt.  `theory_tests/refuteCvClean*` is the
   test that will catch a leak; make sure it runs.
4. Drop `native_preflight`'s `extract_tests_with` call
   (`Refute_Extract` ≈4276).  It is the same call `#compile` makes two
   lines later; preflight's only unique contribution is `validate_eval`,
   and `#compile`'s `Inapplicable` answer already is the applicability
   verdict.

**Verify:** level-2 gate **and** `theory_tests/` (they only run under
`Holmake` at level ≥ 2, never from `selftest.exe`).  Confirm the
gate→run path compiles once — instrument or time it; the entire point
is a halving.

---

### W6 — Extractor through `register_substrate` (D3)

`Refute_EvalSML:55` holds the extractor in a `ref` filled by
`Refute_Extract.install_extractor ()`.  The same commit that introduced
it (`3de32fdfb`) removed exactly this pattern from `Refute_Core`
(`executable_goal_override : ref` → a backend field) and parameterised
the other Extract-owned callback (`register_substrate preflight`).  So
the file has two mechanisms for one dependency inversion, and the global
one can be left uninstalled — hence the runtime string `"native:
extractor is not installed"`.

→ Pass the extractor alongside `preflight` through `register_substrate`.
Delete the ref, `install_extractor`, the not-installed error path, and
the explicit call at `Refute.sml:29`.

Watch: `Refute.sml`'s comment says those explicit references "make both
implementation units dependencies of `load "Refute"`".  Keep that
property — if dropping the call drops the dependency, retain a
`val _ = Refute_Extract.<something>` reference or add the Holmakefile
edge explicitly.

**Verify:** level-2 gate, and `load "Refute"` in a bare
`bin/hol --holstate=…/refuteheap` session still has the native
substrate registered.

---

### W7 — Extraction dedup (Theme 6b–6e)

* **6e — do this first; it is the severe one.**
  `shape_source` (`Refute_Extract` ≈3963) serialises shapes as **trees**,
  destroying the DAG sharing `Refute_Narrow.shape_of` exists to create —
  `shape_of` installs a memo with an explicit comment that the naive walk
  "is exponential in the depth", and `shape_source` then recurses into
  every alternative's `#arguments` unconditionally while
  `shape_declaration` inlines all `maximum_depth + 1` rows.  For
  `T = L | N T T` the emitted node count is exactly 2^(d+1)−1, with
  `maximum_depth = #size (#qc config)`, **default 10** — and Poly/ML has
  to parse and compile that text.  A user raising `size` hits a cliff.
  → `close_types` already closes the type set under `dependencies`, so
  every argument shape is exactly `shape_rows[d-1][type_index t']`.
  Emit one named binding per `(depth, type)` and index a `Vector`,
  giving O(D · T · constructors).
  → Same function: `shape_rows` (≈3811) calls `shape_of` once per
  `(depth, type)` and **each call allocates a fresh memo**, so
  derivations are Θ(T²D²) instead of Θ(T·D).  Thread one memo through
  the whole `tabulate` (needs a `shape_of` variant taking a memo, with
  the current one as a one-shot wrapper).
  → Add a regression test at a raised `size` that would have blown up.

* **6b** `mode_operations` (≈105–127): `algebraic` always returns
  `SOME`, so `choose` unwraps it with an unreachable
  `raise Fail "mode choice returned NONE"`, paid at ten call sites;
  `suspend` and `delay` hold identical values in both instantiations
  and have one reader each; and a third, incompatible mode test is
  inlined at ≈208 (`case wrap_type strict of MLSusp _ => …`).
  → Drop `algebraic`, `choose` and `suspend`; keep `mode` (or an
  `is_lazy : bool`) in the context and write
  `fun choose Strict s _ = s () | choose Lazy _ l = l ()`.
  Fold the ≈208 test into the same mechanism.

* **6c** The `SmartGuard` enumerator lookup is written four times
  (`Refute_EvalEnum` ≈216, ≈311; `Refute_EvalCompute` ≈186;
  `Refute_EvalCv` ≈1149) — same `strip_comb` + `same_relation` +
  version match + `top_level_parts mode arguments = SOME (_, [])` — and
  the Cv copy already diverges by using `valOf` where the others
  pattern-match.  "Find enumerator by (relation, mode)" is written five
  times.  This is the trust-relevant part of the smart-plan contract.
  → Export `Refute_EvalEnum.smart_guard_lookup : {relation, version} ->
  program list -> (program * term list) option` and one
  `find_by_mode key_projection`; each caller supplies only its own
  not-found handling (`NONE` / `reject` / `raise`).

* **6d** Three near-identical narrowing declaration emitters
  (≈3947, ≈3955, ≈3964) spell the `Narrowing_*` pattern text three
  times as string literals no compiler checks.
  → One `narrow_declaration {name_of, variable_arm, body}` with three
  instantiations.  While there: delete the local `lazy` (≈3854,
  character-identical to top-level `lazy_delay`), the second local
  `integer` alias, the identity `map (fn a => a)` at ≈3870, and hoist
  the `exact_case` body repeated verbatim in three arms of
  `reconstruction_case` (≈3913).

**Verify:** level-2 gate.  6c changes a trust-relevant lookup — check
the smart-generator suites specifically.

---

### W8 — `classify` unification (D6)

`strict_expression` (≈1636) and `lazy_expression` (≈1759) are the same
15-arm dispatch (~120 + ~155 lines) in the same order, several arms
character-identical.

**Step 1, before any refactor: resolve the divergence.**  Strict guards
its list arm with `listSyntax.is_list term andalso not (is_char_list
(type_of term))`; lazy guards only `listSyntax.is_list term`.  Determine
which is correct — write a failing test for a lazy-mode extraction of a
`char list` first, then fix.  Do **not** silently pick one while
refactoring; that is how the divergence would become permanent.

**Step 2:** introduce

```sml
datatype term_form =
    FVar | FCond | FLet | FNumeral | FIntLit | FChar | FString
  | FWord | FPair | FList | FPabs | FAbs | FOne | FRecord | FCase | FApp

fun classify : term -> term_form   (* the single ordered walk *)
```

Both compilers become `case classify term of …`.  Genuinely identical
arms move into a shared `common_expression`; only `let`, `case` and
`pabs` — which really do need lazy pattern compilation — stay per-mode.
A new HOL term form then gets added once, and the compiler enforces
exhaustiveness instead of an ordered if-chain silently falling through
to the generic application arm.

Own commit, no other changes in it.

**Verify:** level-2 gate.  This is the most delicate change in the plan;
the extraction corpus is the safety net and it must be green before and
after with no diff in generated source for unchanged inputs.  Consider
dumping generated ML for a fixed corpus goal before and after and
diffing it — the strongest available check.

---

### W9 — cv `first_hit` (D5)

`build` was rewritten into a list monad — `bind values v body =
FLAT (MAP (\v. body) values)` (`Refute_EvalCv` ≈1140), `Test` yields
`[]`/`[env]`, `compile_card` evaluates the whole list then picks with
`Lib.get_first` (≈1403).  cv_compute is **strict**, so every satisfying
environment over the full generator cross-product is computed and
materialised: O(N) always instead of O(first hit), and ~N witness
environments allocated on a typical false conjecture where most
instantiations are counterexamples.  `size_matters` repeats it per size.

1. `refuteTheory`: add a strict short-circuiting

   ```sml
   first_hit f [] n = (n, NONE) /\
   first_hit f (x::xs) n =
     case f x of
       [] => first_hit f xs n
     | y::_ => if n = 0 then (n, SOME y) else first_hit f xs (n - 1)
   ```

   The `n` counter restores the ignored-retry protocol that `skip`
   provided before the rewrite.
2. `refute_cvScript.sml`: `cv_trans` it.  **refuteTheory must stay
   cv-free** — the ancestry split (refute: real/sorting/words;
   refute_cv: refute/cv_std) is asserted by the selftest.
3. `Refute_EvalCv`: use it for the search; keep the list shape for
   `Enum`.
4. Mirror in SML (`Refute_Eval`) only if the consumption order changes.
   CLAUDE.md: any change to generation or consumption order must land in
   all three substrates and the theory in lockstep.

**Verify:** level-2 gate — the cross-substrate conformance and
candidate-stream-equality suites are precisely the invariant at risk, so
a green level 2 *is* the proof obligation being discharged here.  Also
time a false conjecture with a large search space before/after; if it is
not dramatically faster, the short-circuit did not take.

---

### W10 — Harvest hook (D4)

* `index_harvest_theory` (≈1962) always calls `remove_harvest_theory`,
  which `KNametab.fold`s the **entire** session index and rebuilds from
  empty (≈1924–5) — O(N log N) over every theorem of every theory
  indexed so far — then sets `harvest_session_index_stale := true`
  (≈1933) **even when `removed = []`**, which is the normal first-index
  case.  That flag is the only thing forcing
  `rebuild_harvest_session_index`, so the incremental
  `note_harvest_binding` path is effectively dead.
* `harvest_db_hook` (≈2002–5) indexes on both `TheoryLoaded` and
  `ExportTheory`, so every `load "fooTheory"` in the user's session pays
  `DB.thms` over the whole segment plus two independent `find_terms`
  traversals per theorem, whether or not Refute is ever called.  The
  `ExportTheory` case is near-pure duplication of what the `NewBinding`
  branch just did binding-by-binding.

1. Per-theory `Symtab` of `theory -> binding names`, so removal touches
   only that theory's keys.
2. Set the stale flag only when `removed <> []`.
3. `TheoryLoaded`/`ExportTheory` become O(1): drop the theory from
   `harvest_indexed_theories` and bump its generation
   (`note_harvest_db_change` already does the latter).  Indexing moves
   to `seed_harvest_theory` (≈2654) on first demand.
   **Audit every query path actually seeds** before deleting the eager
   call — this is the one step that can silently lose data rather than
   just being slow.
4. `scan_harvest_theorems`: cons + `rev` instead of `:= !log @ [theory]`;
   inline its two parameters (one call site, ≈1960, passing exactly that
   pair).
5. Delete `harvest_global_ancestry_scan_count` and
   `harvest_global_constant_scan_count` — never written anywhere in
   `src/`, so `selftest.sml` ≈1794's assertion that they are `0` cannot
   fail.  A regression to global scanning would add a *new* scan site,
   not increment these.  Remove the selftest lines that read them
   (≈1708–9, ≈1723–4, ≈1794–5, ≈2421–2, ≈2427–8) rather than leaving a
   vacuous check that reads as coverage.
   Derive `harvest_index_theory_scan_count` from
   `length (!harvest_index_theory_scan_theories)` instead of maintaining
   both by hand.

**Verify:** level-2 gate.  Additionally, in a fresh
`bin/hol --holstate=…/refuteheap` session, `load` a large theory and
confirm it is no longer paying the scan; then run a Refute call that
needs harvested metadata and confirm it still finds it.  Step 3 is
where a bug hides.

---

### W11 — `qc_backend_names` (D7) — behaviour change, do last

`Refute.qc_only` hardcodes `SOME ["exhaustive", "random"]`, so
`quickcheck` and the default `find_unused_assms` configuration silently
exclude the `narrowing` backend registered by
`Refute_QC.register_backends`.

1. `Refute_QC`: `val qc_backend_names = ["exhaustive", "random",
   "narrowing"]`, beside the registrations so the two cannot drift.
2. `Refute.qc_only` calls it.
3. `quickcheck` already delegates to `qc_only` as of `b124da2`, so it
   picks this up automatically.

**This changes what `quickcheck` and `find_unused_assms` run.**  Expect
selftest churn: `find_unused_assms` runs a probe loop per assumption
subset, and narrowing is a depth search.  If the level-2 runtime regresses
badly, the fallback is D7's second option — keep the accessor, return
only the two backends, and document the exclusion *at the accessor* as
deliberate.  Record which way it went here.

**Verify:** level-2 gate, with attention to total runtime versus the
`b124da2` baseline (`holrefute-selftest.log` was 545 s).

**Outcome (2026-07-27):** kept narrowing in the inclusive accessor.
The W11 level-2 gate took 515 s, versus the 545 s baseline; final audit
revalidation took 538 s.

---

## 4. Risks

| Risk | Where | Mitigation |
|---|---|---|
| Theory bracket leaked by the cached selection | W5 | `theory_tests/refuteCvClean*`; close on every abandonment path incl. interrupt |
| Candidate stream diverges between substrates | W9, W3 | Level-2 conformance suite is the gate; it exists for exactly this |
| Lazy `char list` extraction silently changes | W8 | Resolve and test the divergence *before* refactoring |
| Harvested metadata silently lost | W10 step 3 | Audit every query path seeds before deleting the eager index |
| `Refute_Names` rename breaks the build | W1/8b | `refuteTableZooScript.sml:5` `Libs` line in the same commit; clean-tree build |
| Deadlock from the shared bracket abstraction | W1/8a | Process-global mutex — review unlock on every exit path |
| Level-2 runtime regression | W11 | Compare against the 545 s baseline; fall back to excluding narrowing |

## 5. Done

* Every W above either committed green, or explicitly recorded here as
  dropped with the reason.
* `HOLSELFTESTLEVEL=2 Holmake` green in `src/HolRefute/`.
* No new compile warnings; the two pre-existing `before`-shadowing
  warnings from `Refute_ModelFinder_Model` are gone (W1/8c).
* `README` module descriptions match reality — specifically
  `Refute_Cert` after W3 and the harvest laziness claim after W10.
* No `.agent-files` reference in any committed file.
