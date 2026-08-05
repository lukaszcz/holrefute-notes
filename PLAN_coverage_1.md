# PLAN_coverage_1 — coverage expansion for `src/HolRefute/examples/`

Status: ready to implement.  No open questions.

Depends on `PLAN_fixes_1.md`: Phase A here assumes OD-1 (expectation
assertions) and OD-2 (pinned model finder) are the house conventions, and
Phase B §6 assumes the fixes plan's D9 has landed.  Run the fixes plan
first.

Every output quoted below was measured against a current `refuteheap` with
`HOL4_KODKODI` configured.  Nothing here is a guess about what the code
would do; where a step is "build it and measure", it says so and states the
acceptance criterion instead of quoting an output.

---

## 0.  Owner decision (settled 2026-08-03)

**OD-3 — Extend in place, plus one new file.**
Knob-shaped gaps go into the existing section that already owns their
chapter, where they read as one more knob in a discussion the reader is
already in.  Type-support gaps — which have no home at all today — become a
new `12_library_types.sml` answering "will Refute handle *my* types?".
`register_substrate` gets a live demo inside 11 §5: a thin delegating
substrate, enough to show the record, the registry and Auto's ordering
without authoring a real executor.

Rejected: a further `13_writing_a_substrate.sml` building a real executor
(largest single piece of new work, and its audience is people extending
Refute rather than using it); and folding everything into existing files
(03 is already the longest QC file at 312 lines and would roughly double,
mixing "define your own datatype" with "which library types are supported",
which are two different questions).

---

## 1.  Coverage ledger

Today 60 of the 71 `val`s in `Refute.sig` appear in the corpus.  The eleven
that do not: `upd_max`, `upd_optimise_equality`, `upd_qc`, `upd_mf`,
`default_qc_config`, `default_mf_config`, `export_refute_psimp`,
`export_refute_unfold`, `register_frac_type`, `register_substrate`,
and — legitimately — `upd_allow_function_inversion` and `upd_use_subtype`.

This plan covers nine of them.  The remaining two are reserved no-ops:
they are unreferenced outside `Refute_Core` and `show_config` already
prints them as `(reserved)`, so exemplifying them would be inventing
behaviour.  Target: **69 of 71**, with the two exclusions stated in
`examples/README` so the gap is deliberate rather than accidental.

Datatype-constructor coverage moves too:

| datatype | now | after |
| --- | --- | --- |
| `expectation` | 2 of 7 | 7 of 7 |
| `requirement` | 1 of 3 | 3 of 3 |
| `goal_form` | 1 of 2 | 2 of 2 |
| `certainty` | 3 of 3 | unchanged |
| `outcome` | 3 of 3 | unchanged |
| `substrate_choice` | 4 of 4 | unchanged |

Beyond the API count, the substantive gap this plan closes is that no
example currently contains a single `:rat`, `:string`, `:char` or word
goal, and none demonstrates the Frac encoding that `src/HolRefute/README`
devotes a paragraph to and that `Refute.sml:35` installs by default.

---

## 2.  Phase A — knob-shaped extensions to existing files

Seven edits, each in the section that already owns the topic.

### A1 — `02_verdicts_and_config.sml` §8: the full expectation ladder

§8 shows `ExpectGenuine` and `ExpectNone`.  Add the other five —
`NoExpectation`, `ExpectUnknown`, `ExpectCex`, `ExpectQuasiGenuine`,
`ExpectPotential` — as a short table plus three live calls, and state the
rule that reading them all makes obvious: `ExpectCex` asserts that
*something* was found and says nothing about strength, while
`ExpectGenuine` / `ExpectQuasiGenuine` / `ExpectPotential` each pin one rung
of the certainty ladder that §3 introduces.

Verified sources for the two rungs the corpus could not otherwise reach:

- `ExpectPotential` — `` `even_rel n ==> n < 5` `` (the `Hol_reln` predicate
  of 05 §1) with `upd_abort_potential true`; passes silently, and the call
  reports `Potential ["evaluation stuck on: even_rel"]`.
- `ExpectQuasiGenuine` — 10 §3's lazy-list goal with `upd_bisim_depth [~1]`;
  passes silently, reporting `Quasi-genuine: Try again with "bisim_depth"
  set to a nonnegative value`.
- `ExpectUnknown` — `` `(x : num) < 20` `` at the default size, which
  reports `Unknown ["exhaustive: search space not exhausted"]`.

This edit and the fixes plan's Phase 4 sweep are the same mechanism seen
from two sides: Phase 4 *uses* expectations throughout the corpus, A1 is
where the corpus *explains* them.  Do A1 first so the sweep has something
to point at.

### A2 — `02_verdicts_and_config.sml` §10: `upd_qc` / `upd_mf` and the sub-record defaults

§10 already teaches `the_config := default_config` as the way back.  Add
its finer-grained siblings: `upd_qc default_qc_config` resets every QC knob
while leaving the model-finder block and the top-level knobs alone, and
`upd_mf default_mf_config` does the converse.  Verified: after
`upd_qc default_qc_config (!the_config)`, `#size (#qc cfg)` is `10`; after
`upd_mf default_mf_config (!the_config)`, `#max_genuine (#mf cfg)` is `1`.

The teaching point is the one a reader hits after 09 and 10: those files
stack eight or ten model-finder knobs onto one configuration, and undoing
them one `upd_` at a time is error-prone.  Two lines is the whole section.

### A3 — `03_datatypes_and_functions.sml` §8: `upd_optimise_equality`

§8 ends by contrasting `upd_smart_quantifier` on and off.  Add
`upd_optimise_equality` — but not on §8's existing list goal, because the
knobs overlap there.  Measured: with the section's own
`` `(xs : bool list) = REVERSE [T; T; T; T] ==> F` `` at size 3, turning
`optimise_equality` off *also* produces
`Unknown ["exhaustive: search space not exhausted"]`, so that goal cannot
separate the two.

Use a scalar goal, which does separate them.  Measured at size 3:

```
(n : num) = 12 ==> F        optimise_equality true   n = 12, Certified
                            optimise_equality false  Unknown
                                ["exhaustive: search space not exhausted"]
```

Explain the mechanism from `Refute_QC.sml:343`: with the knob on, an
equational assumption is *solved* for the variable it pins down and both
orientations are tried; with it off, the planner enumerates and the size-3
budget never reaches 12.  That is a different lever from
`smart_quantifier`, which is about how a quantifier is translated — and the
list goal needs both, which is why it makes a poor demonstration of either.

### A4 — `09_model_finder.sml` §4: `upd_max`

§4 is "Controlling the scopes" and already owns `upd_card`.  Add `upd_max`,
its per-constructor sibling.  Rows are keyed by constructor and bound how
many values that constructor may contribute to its type's carrier; `~1`,
the default, is unbounded (`Refute_ModelFinder_Scope.sml:429`, `:454`).

Measured, pinned per OD-2 at `upd_max_threads 1`:

```
upd_card [(NONE, [4])]                          xs = [0; 0], Certified
  + upd_max [(SOME ``CONS``, [1])]              NoCounterexample
```

on the goal `` `LENGTH (xs : num list) < 2` ``.  One cons cell cannot build
a two-element list, so bounding `CONS` removes the counterexample without
touching the cardinality — which is exactly the distinction between the two
options and the reason `upd_card` alone cannot express it.

Also fix the omission of `upd_max` from `src/HolRefute/README`'s option
table; that edit is scheduled as D10 in `PLAN_fixes_1.md` so the two land
together.

### A5 — `11_extending_refute.sml` §1: `ExecutableGoal`, `ExecutableGoalUnless`, `PolyOriginal`

§1 lists all three values of `requires` and both values of `input` in its
field table, then uses only `AnyGoal` and `MonoInstances` in both demo
backends.  Add a third demo backend that uses the others, so every value in
the table is live somewhere in the file:

- `requires = ExecutableGoal` — the core must decline to invoke it on a
  goal outside the executable fragment.  Demonstrate with a goal the corpus
  already knows is non-executable, `` `(f : ind -> ind) x = x` `` (02 §4),
  and contrast with the `AnyGoal` demo backend of §1, which *is* invoked on
  the same goal and answers for itself.
- `input = PolyOriginal` — the backend sees the goal as written rather than
  the monomorphised instances.  Demonstrate by having `run` report the type
  variables of the instance it was handed, on a polymorphic goal such as
  `` `(xs : 'a list) ++ ys = ys ++ xs` ``, and contrast with the
  `MonoInstances` backend, which sees `rf2` instantiations instead.
- `ExecutableGoalUnless` — the predicate form,
  `config -> instance list -> bool`.  Give it a predicate that waives the
  executability requirement when `#genuine_only config` is false, which
  makes the same backend switch between the two regimes under a single
  flag the reader already knows from §2.

Build and measure: the outputs are not quoted here because this backend
does not exist yet.  Acceptance criteria: (a) the `ExecutableGoal` backend
reports an `Unknown` reason naming the executability gate rather than being
invoked; (b) the `PolyOriginal` backend's reported type variables differ
visibly from the `MonoInstances` backend's on the same polymorphic goal;
(c) the `ExecutableGoalUnless` backend is invoked under one setting of
`genuine_only` and gated out under the other.  If (b) cannot be made
visible from a demo backend's `run`, drop to reporting
`Term.type_vars_in_term (#goal instance)` for the first instance, which is
observable by construction.

### A6 — `11_extending_refute.sml` §3: `export_refute_psimp` and `export_refute_unfold`

§3 names all three ThmSetData sets and exercises only `refute_simp`.  Open
the section by printing what the other two already hold, which is the
fastest way to convey what each is *for*.  Measured contents in a stock
session:

```
refute_psimp   (1 entry)
  ⊢ P x ⇒ ¬P y ⇒ $@ P = y ⇒ $@ P = x
refute_unfold  (4 entries)
  ⊢ RC R x y ⇔ x = y ∨ R x y
  ⊢ R꙳ = RC R⁺
  ⊢ num_CASE n z f = if n = 0 then z else f (n − 1)
  ⊢ one_CASE u x = x
```

So: `psimp` carries partial-function rewrites — the entry above is about
`$@` on a predicate that holds at one point and fails at another — while
`unfold` carries definitional restatements the translation would otherwise
have to encode structurally.  Then export one theorem into each, exactly as
§3 already does for `refute_simp`, and confirm through the set's own
accessor that it is visible immediately in the same session.

### A7 — `11_extending_refute.sml` §5: a live `register_substrate` demo

§5 is the only registry in the file documented in prose with no live call.
Replace the pointer-to-`Refute_Eval.sig` paragraph with a working
registration, keeping the pointer as a closing sentence.

Measured, exactly as it will appear:

```sml
val compute_sub =
  valOf (List.find (fn s => #name s = "compute")
           (Refute_Eval.get_substrates ()));

val echo_sub : Refute_Eval.substrate =
  {name = "echo", priority = 5, accepts = #accepts compute_sub,
   preflight = #preflight compute_sub, compile = #compile compute_sub};

register_substrate echo_sub;
map (fn s => (#name s, #priority s)) (Refute_Eval.get_substrates ());
(* ==> [("echo", 5), ("native", 10), ("cv", 20), ("compute", 30)] *)
```

and at trace level 2, on `` `REVERSE (xs : num list) = xs` ``:

```
Refute substrate selection: selected echo
Refute schedule entry (backend: exhaustive, substrate: echo, ...)
Refute found a counterexample (backend: exhaustive, substrate: echo, size 3, ...)
  xs = [0; 1]
Certified: ⊢ ¬∀xs. REVERSE xs = xs
```

Three points the demo makes that the prose could not: priority is what
orders Auto, not registration time (5 puts `echo` ahead of `native`); the
`substrate` field of a counterexample carries the registered name, so the
reader can see which executor answered; and, since `echo` now shadows
`native` for the rest of the session, this is a live instance of §6's "no
way back within one session" — so §5 must say so and §6 must mention
`echo` alongside the demo backends and the ersatz entry.

Because `echo` shadows `native`, place the demo *after* everything in the
file that depends on substrate selection, and re-run 11 end to end to
confirm nothing earlier is disturbed.

---

## 3.  Phase B — new file `12_library_types.sml`

The question no current file answers: the reader has a goal about integers,
strings, machine words, rationals or finite maps, and wants to know whether
Refute can say anything, on which backend, and how strong the answer is.
Six sections, ~260 lines, all outputs measured.

Header: `load "wordsLib"`, `load "stringLib"`, `load "ratLib"`,
`load "finite_mapTheory"`.  Follows OD-2 (every model-finder call sets
`upd_max_threads 1` and an explicit `upd_card`) and OD-1 (every call
carries `upd_expect`).  Note in the header that §4 and §5 need Kodkodi and
§3's second call does too.

### §1 — `:int`, executable both ways

QC, measured:

```
refute qc ``(i : int) + 1 = i``      i = -1, size 1, Certified
                                       ⊢ ¬∀i. i + 1 = i
refute qc ``(i : int) - j = j - i``  i = -1, j = 0
                                       Evaluated terms: i − j = -1, j − i = 1
                                       Certified
```

Integers are the easy case and the right opening: they are executable, so
the QC backends certify, *and* the model finder handles them — 09 §2
already refutes `` `(i : int) + 1 = i` `` in a `card int` scope, and 09 §9
switches that to the binary encoding.  Cross-reference both rather than
repeating them; the point of §1 is that a type can be served by both
halves of Refute and that the QC half is the one that gives you a theorem.

### §2 — `:char` and `:string`, executable only

QC, measured:

```
refute qc ``(s : string) ++ "a" = s``   s = "", size 1
                                          Certified: ⊢ ¬∀s. STRCAT s "a" = s
refute qc ``ORD (c : char) < 60``       c = #"<", size 10
                                          Certified: ⊢ ¬∀c. ORD c < 60
```

Two things worth drawing out.  The empty string is the smallest witness and
the enumeration reaches it immediately, which is the same
smallest-first behaviour 01 §1 shows for `:num`.  And `#"<"` is character
60, so the char enumeration is by code point and the size bound is what
decides how far it reaches — a size-10 schedule reaching code 60 is the
`size` mechanism of 03 §6, not a special case.

The model finder is measured too, and the honest answer is that it has
little to add: `` `(s : string) <> ""` `` at `card 2` returns
`NoCounterexample`.  Say so; a reader who reaches for `nitpick` on a string
goal should be sent back to `quickcheck`.

### §3 — machine words, and a numeral trap

QC, measured:

```
refute qc ``(w : word8) + 1w <> 0w``    w = 255w, size 10, Certified
refute qc ``(w : word4) + 1w <> 0w``    w = 15w,  size 10, Certified
```

The witness is the type's own maximum in each case, so the two calls differ
only in width and show that the modulus is respected by the generator
rather than by the goal.

Then the trap, which is the practical content of this section.  Written
`` `(w : word8) + 1 <> 0w` `` with a bare numeral, the *term* does not
parse:

```
Exception raised at Preterm.type-analysis:
  Couldn't infer a type for the numeric literal `1`
```

This is HOL's type inference, not Refute — but it is the first thing a
reader hits, and it looks like a Refute failure.  06 §5 already documents
the sibling trap for `:num` numerals resolving to `:rat`; this is the same
lesson for words, and the two should cross-reference.

The model finder declines, with an actionable message.  Measured, at
`card [2, 3]`:

```
Unknown ["kodkod: unregistered typedef cart: register with
          Refute.register_typedef"]
```

Words are built on the `cart` typedef, which the model finder has not
harvested.  This is the best motivation in the corpus for 10 §4's
`register_typedef`: the tool names the missing registration and the
function that supplies it.  Point at 10 §4 and state plainly that
registering `cart` is left to the reader — the QC path already answers word
goals, and answers them with a certificate.

### §4 — `:rat`, model-finder only

QC first, so the reader learns the shape of the limitation before the
workaround:

```
refute qc ``(r : rat) + 1 = r``     Unknown ["not executable: $+"]
```

Rational arithmetic has no computeLib equations to run, so every QC backend
declines.  The model finder does not need them.  Measured, pinned:

```
card 3:  (r : rat) + 1 = r
           Scope: card int = 3, card num = 3, card rat = 3
             r = 0 // 1
           Certification: uncertified          (Genuine)

card 4:  !r : rat. r + r <> 1
           Scope: card int = 4, card num = 4, card rat = 4
           Skolem constants:
             r = 1 // 2
           Certification: uncertified          (Genuine)

card 3:  (r : rat) < s ==> r + 1 < s
           Scope: card int = 3, card num = 3, card rat = 3
             r = -1 // 1
             s = 0 // 1
           Certification: uncertified          (Genuine)
```

Three points.  A rational scope drags in `int` and `num` scopes, because
the encoding is built on them.  The `//` in the witnesses is not raw model
output — it is the built-in term postprocessor that `register_frac_type_rat`
installs, the same display registry 10 §6 teaches, and `1 // 2` is a
genuine non-integer witness the reader could not have got from `:int`.  And
every one of these is `Genuine` with `cert = NONE`, which is 09 §11's two
axes on a type where the QC half cannot help at all — the cleanest
illustration in the corpus of why the axes are separate.

### §5 — `register_frac_type` on the type it ships for

The general entry point behind §4's encoding.  Rather than invent a
fraction type, re-register `:rat` explicitly: the reader sees exactly what
`register_frac_type_rat ()` is shorthand for, and the sequence is fully
measured.

Step 1, hand-written table — the twelve `rat$rat_*` constants mapped to
their `refute$*_frac` surrogates (`rat_0 → zero_frac`, `rat_1 → one_frac`,
`rat_ainv → uminus_frac`, `rat_minv → inverse_frac`, `rat_add → plus_frac`,
`rat_sub → subtract_frac`, `rat_mul → times_frac`, `rat_div → divide_frac`,
`rat_les → less_frac`, `rat_leq → less_eq_frac`, `rat_of_num → of_num_frac`,
`rat_cons → frac`).  Measured: the §4 goal behaves identically —
`r = 0 // 1`, `card rat = 3`, `Genuine`, uncertified.

Step 2, a deliberately partial table (only `rat_add → plus_frac`).
Measured:

```
Refute warning: the conjecture either holds for the given scopes or lies
outside the supported fragment; only potentially spurious models may be
found

Scope: card frac = 3, card int = 3, card num = 3, card rat = 3
  r = -1 // 1
…continuing search for a genuine counterexample
```

Three observable consequences of one incomplete registration: the scope now
exposes `card frac` alongside `card rat`, because the constants left
unmapped force the raw `frac` representation into the model; the run warns
that only potentially spurious models may be found; and the verdict falls
out of `Genuine`.

This is the *only* place in the corpus where `max_potential`'s actual
purpose is demonstrated rather than described.  09 §6 states that
`max_potential` bounds models whose *encoding* is unsound and that on a
sound problem raising it changes nothing — but every problem in 09 is
sound, so the reader never sees the other case.  Here the encoding really
is unsound, and §5 should say so and link back.

Step 3, restore: `register_frac_type_rat ()`.  Measured: `r = 0 // 1`,
`card frac` gone, `Genuine`, uncertified — identical to step 1.  This makes
the "idempotent entry point restores or refreshes" comment on
`Refute.sig:68-70` something the reader has watched happen.

The section must also state the contract plainly, in the same terms 11 §4
uses for `register_ersatz`: registering an ersatz table asserts that the
surrogates denote the same functions as the constants they replace, and
nothing checks that.  Step 2 is a controlled violation, which is why its
consequence is a weaker verdict rather than a wrong answer.

### §6 — finite maps: not supported, and how you can tell

Depends on `PLAN_fixes_1.md` Phase 1 D9.  Today `` `FLOOKUP (fm : num |-> num)
0 = SOME 0` `` returns

```
Unknown ["\nException raised at TypeBasePure.induction_of0: not a mutrec.
          datatype\n"]
```

on both the QC and the kodkod path, which is a raw exception dump.  After
D9 the reason is a proper diagnostic.  Write §6 against the fixed message,
and make it the file's closing lesson: an `Unknown` naming a missing
capability is how Refute reports the edge of what it can do, it is never a
statement about the conjecture, and the reasons list is where to look.
Tie it back to 02 §4, which makes the same point for `:ind`.

---

## 4.  Phase C — index and documentation

1. `examples/README` — add the `12_library_types.sml` entry to "The files",
   in the established one-paragraph style: integers, characters and strings
   on the QC path; machine words and the numeral trap; rationals through the
   Frac encoding; `register_frac_type` and what an incomplete ersatz table
   costs; finite maps as the documented edge.
2. `examples/README` — extend the Kodkodi paragraph.  12 §4 and §5 are
   entirely model-finder, and 12 §3 has one model-finder call.  This list is
   being re-derived from scratch in `PLAN_fixes_1.md` step 8 (D5); do 12's
   entry in that same pass so the list is generated once, from the finished
   corpus, with `HOL4_KODKODI` unset.
3. `examples/README` — add one sentence to the closing "Further reading"
   paragraph recording that `upd_allow_function_inversion` and
   `upd_use_subtype` are the two public knobs no example exercises, because
   they are reserved and `show_config` reports them as such.  This turns the
   remaining ledger gap into a documented decision.
4. `src/HolRefute/README` — the `examples/` paragraph claims the directory
   holds transcripts "of the whole user-facing surface".  With this plan
   that is close to true; add the library-types file to the sentence.  In
   the Frac paragraph, note that a worked example now exists, so a reader
   who wants the encoding demonstrated has somewhere to go.  Do not
   reference this planning document or its directory anywhere in a
   committed file.

---

## 5.  Sequencing, effort, verification

Order: `PLAN_fixes_1.md` in full → A1 → A2, A3, A4, A6 (independent, any
order) → A5 → A7 (last within 11, because `echo` shadows `native`) → Phase
B → Phase C.

Rough size: Phase A is ~180 new lines spread over three files, of which A5
is the only piece needing new design work.  Phase B is one new file of
~260 lines.  Phase C is ~25 lines of index and README prose.

Verification, at the end:

- Run all twelve files end to end, twice.  Exit status 0; the only
  exceptions are the ones 01 §5, 02 §8 and 12 §3 deliberately handle; the
  two runs agree everywhere except the single labelled racing call in
  09 §1.
- Re-run the two runs with `HOL4_KODKODI` unset and confirm that every call
  the README lists as Kodkodi-dependent, and only those, reports
  `Unknown ["no configured backend"]`.
- Re-derive the coverage ledger mechanically from `Refute.sig` and confirm
  69 of 71, with `upd_allow_function_inversion` and `upd_use_subtype` as
  the only omissions.
- `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute/` still passes.  Nothing in
  this plan touches compiled sources, so this is a guard against an
  accidental edit rather than an expected signal.
