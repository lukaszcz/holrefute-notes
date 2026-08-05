# PLAN_fixes_1 — defect fixes for `src/HolRefute/examples/`

Status: ready to implement.  No open questions.

Scope: the nine defects found by the 2026-08-02 review of
`src/HolRefute/examples/`, plus the two corpus-wide conventions the owner
signed off on.  Coverage expansion is a separate document
(`PLAN_coverage_1.md`); this plan is fixes only.

Evidence base: all eleven example files were run end to end against a
current `refuteheap` with `HOL4_KODKODI` configured, twice for 03/09/10.
Every claim below is a measured observation, not a reading of the source.

---

## 0.  Owner decisions (settled 2026-08-03)

**OD-1 — Drift protection: inline expectation assertions.**
Every `refute*` call in the corpus gains an `upd_expect` clause so that a
verdict-class change raises `Refute.expect` the moment the file is run.
No golden-output files, no output normalisation, no new build machinery.
Rejected: a golden-output harness (needs a timing filter because the report
header prints elapsed seconds, needs total scope pinning, adds ~5 min to
the level-2 gate, and contradicts `CLAUDE.md`'s "examples are not tests");
and prose-only fixes (the same drift recurs on the next behaviour change).

Accepted limitation: assertions catch a changed *verdict class*.  They do
not catch a changed binding, a changed scope line, or a stale runtime
estimate.  Those remain human-checked, which is why Phase 5 re-runs the
corpus by hand.

**OD-2 — Reproducibility: pin by default, race once, labelled.**
One rule for the whole corpus: every model-finder call sets
`upd_max_threads 1` and an explicit `upd_card` row, so every quoted scope
and model is exact.  `10_model_finder_advanced.sml` already does this and
already reproduces exactly; this generalises its convention.  Exactly one
call — the opener of `09_model_finder.sml` §1 — stays unpinned, with a
sentence saying it is unpinned deliberately to show that scopes race.
Rejected: hedging by default (entrenches the unexplained 09-vs-10
asymmetry, and a hedged transcript is one the reader cannot check — which
is how D3, a whole dropped `Potential` block, survived); and pinning
everything with no racing demo (racing is real user-visible behaviour at
default settings).

**OD-3 — Coverage shape.** Recorded in `PLAN_coverage_1.md`; affects this
plan only in that D10 (a missing README table row) is fixed here while the
matching worked example lands there.

---

## 1.  Defect register

| id | file | where | severity |
| --- | --- | --- | --- |
| D1 | 09, 10 | header runtime estimates ~3x low | high |
| D2 | 02 | §4 quotes a raced scope as fixed | high |
| D3 | 09 | §8 `upd_atoms` call drops a `Potential` block | high |
| D4 | 03 | §8 outcome depends on kodkod beating the 30 s budget | medium |
| D5 | examples/README | under-lists Kodkodi-dependent calls | medium |
| D6 | examples/README | promises impl-module reaches are noted; 09 and 11 do not | medium |
| D7 | 02, 04 | trace-2 excerpts omit the racing-degradation line | low |
| D8 | `Refute_Extract.sml` | `refute_function_argument` leaks into printed counterexamples | medium |
| D9 | `Refute_Gen.sml` | finite-map goals report a raw exception dump as the `Unknown` reason | medium |
| D10 | `src/HolRefute/README` | option table omits the live `upd_max` | low |

D8 and D9 are code defects found while probing for coverage; the rest are
transcript/documentation defects.

### Not a defect — recorded so it is not re-investigated

An earlier probe of `` `(w : word8) + 1 <> 0w` `` raised an uncaught
`HOL_ERR`.  That is a malformed term, not a Refute fault: HOL cannot infer
a type for the bare numeral `1` against `:word8`
(`Preterm.type-analysis: Couldn't infer a type for the numeric literal 1`).
Written `1w`, the same goal refutes cleanly and certifies
(`w = 255w`, `⊢ ¬∀w. w + 1w ≠ 0w`).  Word support is fine; the numeral
gotcha is documented as user-facing material in `PLAN_coverage_1.md`.

Also not defects: `upd_allow_function_inversion` and `upd_use_subtype` are
unreferenced outside `Refute_Core`, but `show_config` already prints them
as `(reserved)`, so the signature is honest.  And `02` §8's "the report is
printed first, then the exception carries the mismatch" is correct —
`Refute_Core.sml:1623` runs `report_outcome` before `check_expect`, and the
exception text repeats the report.

---

## 2.  Phase 1 — code defects D8 and D9

Done first: both change observable output, so the transcript work in later
phases must be quoted against the fixed behaviour, not the current one.
Per `CLAUDE.md`, each gets a failing-first regression test in
`selftest.sml`.

### D8 — internal binder name in a printed counterexample

Observed, same goal and backend, differing only in substrate:

```
substrate = compute :  f = λx. 0
substrate = native  :  f = λrefute_function_argument. 0
```

Source: `Refute_Extract.sml:2934` (`exhaustive_function`) and
`Refute_Extract.sml:3096` (`random_function`) both build
`Term.mk_var ("refute_function_argument", domain)`.  The name reaches the
reconstructed witness and therefore the report.  The certificate is
unaffected (`⊢ ¬∀f x. f x = x` either way), so this is display-only and
safe to change.

Fix: name the variable `x`, made capture-safe with `Term.variant` against
the free variables of the term it is bound in, at both sites.  The name is
consumed immediately by `raw_index`, so one change per site keeps the
index consistent.

Regression test (`selftest.sml`, ungated — cheap and targeted): refute
`` `(f : num -> num) x = x` `` once on `NativeSML` and once on `Compute`,
and assert (a) the printed binding for `f` contains no `refute_` substring,
and (b) the two substrates' printed bindings are alpha-equivalent.  Write
it failing-first against the current build.

### D9 — raw exception dump as an `Unknown` reason

Observed, on both the QC and the kodkod path, for
`` `FLOOKUP (fm : num |-> num) 0 = SOME 0` `` and
`` `FDOM (fm : num |-> num) = {}` ``:

```
Unknown ["\nException raised at TypeBasePure.induction_of0: not a mutrec. datatype\n"]
```

Source: `Refute_Gen.sml:185`, `induction_key`, calls
`TypeBasePure.induction_of0 info` unprotected.  The function immediately
below it, `same_family` at line 190, wraps the *identical* call in
`Lib.total` and falls back to `TypeBasePure.ty_name_of info`.  A finite map
is a TypeBase entry with no mutrec induction principle, so `induction_key`
throws and a generic outer handler stringifies the exception into the
reason list.

Fix, in two parts:

1. Make `induction_key` total the same way `same_family` already is:
   `Lib.total TypeBasePure.induction_of0` with the
   `TypeBasePure.ty_name_of info` fallback.  Semantically this says "a type
   with no induction principle is its own one-member family", which is what
   `same_family` already assumes.
2. Re-probe.  Acceptance criterion: the two goals above must come back with
   a proper diagnostic in the house style — the shape set by the existing
   `:ind` message, `no generator for :ind — no TypeBase information;
   register a generator`.  If step 1 alone leaves a message that names an
   internal function, has a leading newline, or gives the reader no action,
   add the diagnostic at the generator lookup so that it does.  A reason
   string is user-facing text and must never be an `exn_to_string` dump.

Regression test (`selftest.sml`, ungated): refute a finite-map goal and
assert the outcome is `Unknown` whose reasons are all non-empty, contain
neither `"Exception"` nor `"induction_of0"`, and start with a
non-whitespace character.  Failing-first.

Out of scope, recorded as a follow-up rather than done here: auditing every
site that turns a caught exception into a user-facing reason string.  D9's
fix removes the one occurrence the corpus can reach.

**Gate:** `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute/` must pass before
Phase 2 starts.

---

## 3.  Phase 2 — apply OD-2 (pin the model finder)

Touches 02, 03, 09, 11.  10 already complies and needs no change beyond a
cross-reference.

1. **09** — hoist `upd_max_threads 1` into the shared `mf` binding at the
   top of the file, and give every call an explicit `upd_card` row.  Then
   replace the ~18 `e.g.` / `varies between runs` hedges with the exact
   measured output.  The §1 opener (`nitpick (f : bool -> num) b = 0`) is
   the single deliberate exception: leave it at defaults, and replace its
   current hedge with a sentence that says it is unpinned on purpose,
   points at the pinned calls below, and states that the scope shown will
   differ from the reader's.  Add a short note to the file header stating
   the corpus convention, so 09 and 10 no longer differ silently.
2. **02 §4** (fixes D2) — pin the three `:ind` model-finder calls with
   `upd_max_threads 1` and `upd_card`.  The measured raced scopes were
   `card ind = 3` on both runs against the quoted `card ind = 2`; pinning
   makes the quoted `f` and `x` exact.  Keep the section's teaching point
   (the two axes pulling apart: `Genuine` with `cert = NONE`) untouched.
3. **03 §8** (fixes D4) — pin the backend list.  This section's problem is
   not scope racing but the whole-call budget: both nested-quantifier calls
   fall through to kodkod, and under three-way CPU contention the first
   returned `Unknown ["not executable: unexpanded binder", "narrowing:
   narrowing search exhausted", "kodkod: kodkod timed out"]` where the file
   documents `NoCounterexample`.  Restrict the two calls to
   `["exhaustive", "random", "narrowing"]`, which is what the section is
   actually about, and add a sentence noting that at default settings
   kodkod also runs and spends most of the budget.
4. **11 §3, §4** — pin `upd_max_threads 1`; both already pin `upd_card`.
5. **10** — no functional change; update the header sentence to cite the
   corpus convention rather than presenting single-threading as a local
   quirk.

**Gate:** re-run 02, 03, 09, 10, 11 twice each and confirm every quoted
scope, binding and model is now byte-identical between runs.

---

## 4.  Phase 3 — remaining transcript defects

6. **D3 — 09 §8 `upd_atoms`.** Replace the quoted output with what the call
   actually produces, measured identically on two runs:

   ```
   Scope: card α = 3
   Skolem constants:
     x = a
     y = b
   Potential counterexample:
     evaluation stuck on: x
   …continuing search for a genuine counterexample
   ```

   The section keeps its point — supplied atom names replace `a1, a2, a3` —
   and gains a sentence tying the `Potential` verdict back to §11: an
   abstract `α` has no computable equality, so the witness cannot be
   re-evaluated.  This is the same mechanism §4 already explains, so the
   cross-reference is one line.

7. **D7 — trace-level-2 excerpts.** `02` §9 and `04` §2 and §3 quote
   trace-2 output starting at `Refute backend started`.  The first line
   actually emitted is

   ```
   Refute: backend racing requested, but the session thread count is 1, so
   the backends run sequentially (--mt or Multithreading.max_threads_update
   raises it)
   ```

   which appears on every trace-2 run without `--mt` — i.e. always, for a
   reader following the run instructions.  Add it to all three excerpts,
   with one sentence in `04` §2 (the file that owns substrate/scheduling
   material) explaining that it is expected and that only the schedule
   differs, never the result.

8. **D5 — examples/README Kodkodi list.** The list at lines 36–39 names
   "the set goal in 03"; both calls in 03 §8 also reach the model finder,
   which is exactly what made D4 possible.  After Phase 2 step 3 those two
   calls no longer use kodkod, so the correct edit is to re-derive the list
   from the fixed corpus rather than patch it: run each file with
   `HOL4_KODKODI` unset, record which calls report
   `Unknown ["no configured backend"]`, and write that list.  This also
   validates the README's promise that a Kodkodi-less reader can tell which
   outputs to disbelieve.

9. **D6 — implementation-module reaches.** examples/README lines 79–81
   promise these are "noted at the point of use".  Only 07 §3 does it (for
   `Refute_Eval.rand_below`).  Add the same one-line note at:
   `Refute_Forl.is_configured` (09 §0); and in 11, `Refute_Core.instance`,
   `Refute_Core.refute_simp`, `Refute_Core.registered_backends`,
   `Refute_Eval.get_substrates`, `Refute_QC.register_backends`,
   `Refute_QC_Narrow.register_backend`, `Refute_ModelFinder.register_backends`.
   In 11 a single note at the head of the file covering all seven is
   clearer than seven repetitions; 09's single use gets an inline note.

10. **D10 — `src/HolRefute/README` option table.** Add a `upd_max` row.
    It is live: `Refute_Core.sml:426,541` validate and update it,
    `Refute_ModelFinder.sml:659` consumes it, and `show_config` prints
    `mf.max = [NONE => [~1]]`.  Semantics, from
    `Refute_ModelFinder_Scope.sml:429` (`constr_max`) and `:454`: the rows
    are keyed by *constructor* and bound how many values that constructor
    may contribute to its type's carrier; `~1` means unbounded.  Row to
    add, matching the table's existing format:

    | `upd_max` | `[(NONE, [~1])]` | per-constructor bound on carrier contributions; `~1` is unbounded |

    Measured behaviour, for the worked example in `PLAN_coverage_1.md`:
    `` `LENGTH (xs : num list) < 2` `` at `card 4` gives `xs = [0; 0]`
    certified; adding `upd_max [(SOME ``CONS``, [1])]` gives
    `NoCounterexample`, because one cons cell cannot build a two-element
    list.

---

## 5.  Phase 4 — apply OD-1 (expectation assertions)

Sweep all eleven files.  Every `refute`, `refute_def`, `refute_goal`,
`quickcheck`, `nitpick` and `try_refute` call gains an `upd_expect` clause
matching the verdict the transcript claims:

- `ExpectGenuine` — the common case.
- `ExpectNone` — the `NoCounterexample` calls (02 §8 already uses it).
- `ExpectUnknown` — the many `Unknown [...]` calls (03 §6, 04 §3/§4,
  05 §2/§3/§4, 06 §2/§4/§5, 07 §2/§3/§4, 09 §8, 11 §1/§2).
- `ExpectPotential` — 03 §8, 05 §1/§4, 09 §4/§8, 11 §2, 11 §4.
- `ExpectQuasiGenuine` — 10 §3's `upd_bisim_depth [~1]` call.
- `ExpectCex` — where the point is that *something* was found and the
  strength is beside the point.

All six constructors are verified to work as assertions.  `ExpectPotential`
was verified against `` `even_rel n ==> n < 5` `` with
`upd_abort_potential true`, and `ExpectQuasiGenuine` against 10 §3's
lazy-list goal; both pass silently and raise when the verdict moves.

Three consequences to handle rather than discover:

- `refute_def`, `quickcheck`, `nitpick`, `REFUTE_TAC` and `refute_top` read
  `the_config` and take no configuration argument.  Where those entry
  points are the *subject* (01 §1–§6, 03 §2–§5, 05 §6), do not rewrite them
  into `refute (upd_expect …)` calls — that would destroy the lesson.
  Instead set the expectation on `the_config` for the block and restore it,
  the pattern 03 already uses for `upd_substrate NativeSML` at line 24.
- `try_refute` ignores expectations by contract (`Refute.sig:31-34`).
  01 §7's two calls therefore get no assertion; add one sentence saying so,
  which is itself a documented property worth stating.
- 02 §8 is *about* expectations.  Its deliberate mismatch call must keep
  its handler; the sweep must not "fix" it.

Cost check: this adds one clause to roughly 70 calls.  It is mechanical,
but it is the only part of the plan that touches every file, so it goes
last among the editing phases to avoid rebasing the Phase 2–3 edits.

---

## 6.  Phase 5 — re-measure and re-verify

11. **D1 — runtime estimates.** Measured standalone on a 32-core host, no
    other HOL session running: `09` took **96 s** against a documented
    "about 35 seconds", `10` took **85 s** against "about 30 seconds".
    Per-call Kodkodi times were 2–7.5 s, not the documented "roughly a
    second each".  Do not simply substitute 96 and 85: Phase 2 forces
    single-threaded kodkod on ~18 further calls in 09, which will raise its
    figure again.  So re-measure *after* Phases 2–4 land, and rewrite both
    headers to quote the fresh number, the real per-call range, and a
    sentence that the figure is machine-dependent and dominated by JVM
    startup — the current text reads as a guarantee.

12. **Full corpus re-run.** Run all eleven files end to end, twice, and
    check: exit status 0; no exception other than the two 01 §5 and 02 §8
    deliberately handle; every quoted output matches; the two runs agree
    everywhere except the single labelled racing call in 09 §1.

13. **Update `src/HolRefute/CLAUDE.md`.** Its `examples/` bullet currently
    says a behaviour change "means re-running each by hand and fixing the
    prose".  That stays true, but add that the files now assert their own
    verdicts via `upd_expect`, so a behaviour change surfaces as a raised
    `Refute.expect` rather than as silently stale prose, and that the
    model-finder convention is OD-2 (pinned by default, one labelled
    racing call).  Keep it to the file's existing terse-bullet style.

**Gate:** `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute/`, plus the
twice-through corpus run.

---

## 7.  Sequencing and risk

Order is forced: Phase 1 changes output that Phases 2–4 quote; Phase 2
changes which calls use kodkod, which Phase 3 step 8 must observe; Phase 4
touches every file so it goes last; Phase 5 measures the finished state.

Risks:

- *Phase 1 D9 step 2 may need a new diagnostic rather than just the total
  fix.*  Bounded: the acceptance criterion is stated, and the `:ind`
  message is the template.
- *Phase 2 raises 09's runtime.*  Accepted, and D1 is what records the
  honest figure.  If single-threaded 09 exceeds ~3 minutes, shrink the
  pinned `upd_card` rows to single cardinalities rather than dropping the
  pinning — a pinned row of one is both faster and more exact.
- *Phase 4 is broad and mechanical.*  Mitigated by running the corpus after
  it: a mis-set expectation fails loudly and immediately, which is the
  whole point of OD-1.
