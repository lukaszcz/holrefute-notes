# M4 code review — confirmed findings and suggested fixes

Provenance: `/code-review` (workflow, high effort) over
`git diff origin/nitpick...HEAD` (33 files), 2026-07-21.
23 candidates → adversarial verification kept 10 → one (the only
PLAUSIBLE one, narrowed exception handling around `run_instance`) was
rejected by manual follow-up verification, leaving 9 confirmed:
5 correctness (F1–F5), 4 cleanup (C1–C4).

Per src/HolRefute/CLAUDE.md every correctness fix gets a
failing-first regression test in `selftest.sml`; quality gate is
`HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute/` (plus `src/IndDef`
selftest for F5/C3).

## Correctness

### F1. Codatatype wellformedness unfolds `safe_The` to a formula,
### not a value — spurious counterexamples certified Genuine
`src/HolRefute/Refute_ModelFinder_Model.sml:1315`

`unfold_outer_the_binders` beta-applies the whole equation
abstraction `\w. w = body` to the `safe_The` term, yielding the
boolean `t = body[t/w]` instead of the unfolded value `body[t/w]`.
`bisimilar_values` then compares an `$=`-headed formula against a
constructor-headed value, always returns false, `codatatypes_ok`
stays true, and with `bisim_depth = -1` an ill-formed model (two
atoms denoting the same infinite stream) is certified Genuine
instead of being downgraded to Potential.

Fix: abstract only the equation's RHS before beta-applying
(upstream Nitpick: `betapply (Abs (s, T, t'), t)` with `t'` the
RHS).  `dest_eq body` already runs at line 1311; keep the RHS:

    val (left, right) = boolSyntax.dest_eq body
    ...
    unfold_outer_the_binders
      (Term.beta_conv (Term.mk_comb (Term.mk_abs (variable, right),
                                     term)))

Test: unit-level selftest calling the wellformedness path on a
hand-built cyclic `safe_The (\w. w = CONS 0 w)` value paired with
its one-step unfolding; assert the pair is judged bisimilar (and,
end-to-end, that the verdict is Potential, not Genuine).

### F2. Smart SAT-solver selection trusts stale `*_HOME` env vars
`src/HolRefute/Refute_ForlSat.sml:144` (and `external_entry`, line 82)

`smart_sat_solver_name` now returns `hd (dynamic_list ...)`; batch
ordering (lines 131–138) deliberately puts external/JNI solvers
ahead of the Java fallbacks, and `external_entry` only checks that
the env var is non-empty — never that the executable exists.  A
stale `MINISAT_HOME`/`ZCHAFF_HOME`/… makes every batch Kodkod run
launch a missing binary: Unknown/"Kodkod error" on every goal.

Fix: have `external_entry` verify the executable is present and
executable before admitting the entry:

    if getenv home = "" orelse
       not (OS.FileSys.access
              (external_executable (home, executable),
               [OS.FileSys.A_READ, OS.FileSys.A_EXEC]))
    then NONE else ...

Optionally also make `smart_sat_solver_name` total (`case
dynamic_list ... of [] => "SAT4J" | entry :: _ => #1 entry`) as a
belt-and-braces guard; SAT4J (Internal Java) is otherwise always
present, so `hd` currently cannot raise.  The existing
`solver_surface_is_correct` selftest (MiniSat_JNI-first on the
prepared host) is unaffected; add a case with a bogus `*_HOME`
pointing at a nonexistent directory asserting the entry is dropped.

### F3. Quotient-display splice can leak raw
### `refute$quotdisplay$N$value` markers
`src/HolRefute/Refute_Core.sml:1197` (root at 1134–1144, 1167)

`format_term` substitutes a placeholder variable, prints the whole
term, then textually replaces `Parse.term_to_string placeholder`
(printed standalone) with the `«...»` rendering.  Inside the larger
term the variable can print differently — type annotation under
`show_types`, line breaks at 80 columns — so `replace_all` misses
and the internal name reaches the user.  Reproduced live with
`show_types` enabled.

Fix (recommended): drop the textual splice entirely.  Make the
placeholder's *variable name* the display text itself:

    val placeholder =
      Term.mk_var (delimit (format_term argument),
                   Term.type_of candidate)

The printer emits variable names verbatim, so the `«...»` text
appears directly; `replacements`/`replace_all` and the standalone
needle disappear.  Under `show_types` the displayed value gets a
type annotation like any variable, which is acceptable (arguably
correct) output.  Keep the existing `clean` pass for `$?`/`$...`.
Check interaction with the printer's name-escaping on exotic
strings; the selftest should cover `show_types := true` plus a
long type that previously forced a line break, asserting no
`refute$quotdisplay` substring in the output.

Fallback if the name trick misbehaves in the printer: keep the
splice but print both needle and haystack under one
`Lib.with_flag`-bracketed printer configuration that suppresses
annotations on the placeholder; strictly worse, only if needed.

### F4. One malformed `max` row silently disables all constructor
### cardinality caps
`src/HolRefute/Refute_ModelFinder_Scope.sml:203`

`const_matches` calls `MFH.constructor_name`, which raises
`HOL_ERR` on a comb/abs pattern (old `Term.same_const` was total).
The only guard is `row_for_constr`'s blanket
`handle HOL_ERR _ => NONE` (line 256–259), so one malformed
user-supplied `max` row key makes every constructor lookup return
NONE — valid exact and `(NONE, ...)` fallback rows included — and
Refute silently explores scopes the user excluded.

Fix, both halves:
1. Make `const_matches` total again:

       fun const_matches (pattern, actual) =
         case (Lib.total MFH.constructor_name pattern,
               Lib.total MFH.constructor_name actual) of
             (SOME p, SOME a) => p = a andalso <existing type check>
           | _ => false

2. Validate `max` row keys at option-set time
   (`validate_mf_config`/`upd_max`): reject keys that are neither a
   constant nor a variable with an error naming the offending term,
   so the user gets a diagnostic instead of silent cap loss.

Test: config with one malformed row plus one valid row; assert the
valid row's cap is still honored, and that `upd_max` rejects the
malformed key.

### F5. `[coinduction]` attribute crashes on variable-headed
### conclusions; `export_coinduction` records before validating
`src/IndDef/CoIndDefLib.sml:172` and 206–211

`key_of` pipes each consequent clause's head into `dest_thy_const`
unguarded; the public surface (`add_coinduction`,
`export_coinduction`, the `[coinduction]` ThmSetData attribute)
accepts arbitrary theorems.  A generic principle
`!R. (...) ==> !x. R x ==> P x` (free `P`) fails with a bare
`dest_thy_const` error naming neither the attribute nor the shape
requirement — and `export_coinduction` calls `coind_record_delta`
before the raising `apply_delta`, so persistence has begun.

Fix:
1. In `coind_thm_to_consts`, wrap `key_of` and raise an
   informative error:

       fun key_of clause =
         (clause |> strip_forall |> #2 |> dest_imp |> #2
                 |> strip_comb |> #1 |> dest_thy_const
                 |> (fn {Name, Thy, ...} => {Name = Name, Thy = Thy}))
         handle HOL_ERR _ =>
           raise mk_HOL_ERR "CoIndDefLib" "add_coinduction"
             ("coinduction theorems must have conclusions headed by \
              \a constant; got: " ^ term_to_string clause)

   (Informative error, not silent skip: a fully generic principle
   would otherwise register under no key and be silently inert.)
2. Reorder `export_coinduction` so the (possibly raising) apply
   runs before the delta is recorded:

       coind_apply_global_update (apply_delta delta);
       coind_record_delta delta

Note: fold this guard into the shared helper from C3 so IndDefLib's
`[induction]` side gets the same diagnostic for free.

## Cleanup

### C1. Every SAT model is reconstructed twice
`src/HolRefute/Refute_ModelFinder.sml:480`

`MFM.reconstruct` then `MFM.reconstruct_formatted` with identical
arguments both funnel into `reconstruct_with`: full tuple decode,
`values_for_type` rebuild, and the quadratic `bisimilar_values`
scan run twice per satisfying model; the formatted pass differs
only by a pure `format_fun` post-pass on decoded values.

Fix: single-pass API — have `reconstruct_with` return raw and
formatted results from one decode (e.g. `MFM.reconstruct_both`
returning `{raw, displayed}`, or return raw plus a formatting
closure over the decoded values).  Delete the second call at
line 480; update the other `reconstruct` call sites (lines ~578,
648) if the signature changes.

### C2. `is_type_actually_monotonic` is not memoized
`src/HolRefute/Refute_ModelFinder.sml:354`

`mono_partition_with` (line 381) classifies every non-overridden
type; `finitizable_data_types` (line 402) then re-runs
`MFMono.formulas_monotonic` under a fresh `Timeout.apply` for types
just classified — up to `tac_timeout` burned twice per
non-monotonic type per instance.  `calculus_mono_types` caches
positives only, for reporting.

Fix: widen `calculus_mono_types` to a `(hol_type * bool) list ref`
assoc cache consulted at the top of `is_type_actually_monotonic`
and updated on every outcome (cache timeout as `false` — same
semantics as today's per-call behavior, now just not re-paid).
Derive the positive list for reporting via `List.mapPartial`.

### C3. `CoIndDefLib` duplicates ~55 lines of `IndDefLib`'s
### ThmSetData plumbing
`src/IndDef/CoIndDefLib.sml:165` vs `IndDefLib.sml:61–118`

`listdict_add` is byte-identical; the export/apply/accessor
plumbing differs only in the settype string ("coinduction" vs
"rule_induction") and `#2` vs `#1` of `dest_imp` in the key
extractor.  Parallel copies will drift.

Fix: factor a parameterized helper in IndDefLib (or a small shared
module), e.g.

    fun export_keyed_thm_set
        {settype : string, clause_key : term -> term} : {...}

returning the `export_with_ancestry` record; both libraries call it
with their settype and `#1 o dest_imp` / `#2 o dest_imp`
respectively.  Carry F5's informative-error guard inside the shared
key extraction.

### C4. `Refute_Util` re-implements prekernel helpers; the
### 0281c4abd consolidation left stragglers
`src/HolRefute/Refute_Util.sml:28` and four dependent sites

- `aconv_member` = `Lib.op_mem Term.aconv`; `member_type`/`add_type`
  = `Lib.op_mem`/`Lib.op_insert` with the type equality
  (`Lib.op_mem (Lib.curry same_type)` given tuple-taking
  `same_type`).  `Lib`/`Portable` is prekernel, so available even in
  the kernel-only substrate layer — define the Util names as
  aliases rather than re-implementations.
- `Refute_ModelFinder_Preproc.sml:1430`: local `distinct` is
  byte-identical to `Util.distinct_terms` — delete, use the shared
  one.
- `Refute_ModelFinder_Mono.sml:55`: local
  `fun same_type (l, r) = l = r` (polymorphic `=`) shadows the
  shared `Util.same_type` (`Type.compare = EQUAL`) already in scope
  via line 14 — delete the local.
- `Refute_EvalCv.sml:224`: the diff replaced an existing
  `boolSyntax.tmem` call with the bespoke helper — restore `tmem`
  (boolSyntax is in scope at that layer) or keep the Util alias
  consistently; pick one vocabulary.
- `selftest.sml:13923`: same duplicate helper — use the library
  one.

## Rejected / refuted (for the record)

- Narrowed `NOT_SUPPORTED`-only handling around `run_instance`
  (`Refute_ModelFinder.sml:919`), the sole PLAUSIBLE finding:
  REJECTED on manual verification.  The kodkod backend's
  `PolyOriginal` instance list is a singleton on both construction
  branches (`Refute_Core.sml:893,901-902`), escaped exceptions are
  contained by `run_backend` (`Refute_Core.sml:1429-1436` →
  per-backend Unknown), goals the removed `inductive_reason` guard
  affected were previously never searched at all (no counterexample
  to lose), and the named trigger ("unregistered iterator type",
  `Refute_ModelFinder_Scope.sml:273`) is unreachable: fp-iterator
  tyvars (`'refute$lfpit$…`) are unparseable, minted and registered
  atomically in the per-run context
  (`Refute_ModelFinder_HOL.sml:2540-2576`), and
  `refresh_iterator_arg_types` never removes entries.  Optional
  hardening only: widen `run_instance`'s `Timeout.TIMEOUT` salvage
  handler (line 844) so any abnormal exit preserves the
  `counterexamples` ref.
- Workflow-refuted candidates: `atom_equation_for_nut` BAD-vs-NONE
  (misread upstream — upstream also raises BAD); two
  "lost per-instance independence" claims (singleton instance
  list, as above); selftest MiniSat_JNI host coupling (predates
  this branch).
