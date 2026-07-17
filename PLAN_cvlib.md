# PLAN_cvlib — structured precondition reporting from cv_transLib

Status: planned, not started.
Scope: `src/num/theories/cv_compute/automation/cv_transLib.{sml,sig}`,
`src/HolRefute/Refute_EvalCv.sml`, plus tests.

## Problem

`Refute_EvalCv.translate_checked` (Refute_EvalCv.sml:1112) must
distinguish "translation hit a precondition" (an expected, recoverable
outcome: raise `Precondition`, so the substrate reports
`Inapplicable`/`GaveUp` and Auto falls through to the next substrate)
from any other translation error (internal, must propagate).  The only
signal `cv_trans`/`cv_auto_trans` provide is a generic `HOL_ERR` whose
message begins `"Precondition generated! ..."`
(cv_transLib.sml:664 and :859), so HolRefute substring-matches the
error prose.  Rewording that `failwith` in cv_transLib would compile
clean and pass every cv test while silently breaking HolRefute's
substrate fallback.

## Key fact the design builds on

Both failure sites already hold the answer structurally.  The workers
(`cv_trans_no_loop`, `cv_trans_loop`) return a theorem `res` where

  - `concl res` alpha-equal to `T`  ⇔  translation is total, and
  - otherwise `res` IS the precondition definition theorem (the same
    theorem `cv_trans_pre`/`cv_auto_trans_pre` return).

`cv_trans`/`cv_auto_trans` merely test `aconv (concl res) T` and
`failwith`.  Exposing the option is a 10-line change with no new
plumbing.

## Decisions (settled)

- **D1 — API shape.**  Two new entry points, mirroring the existing
  pairing:

      val cv_trans_opt_pre      : thm -> thm option
      val cv_auto_trans_opt_pre : thm -> thm option

  `NONE` = translated, total (result stored, same as `cv_trans`
  succeeding).  `SOME pre` = translation completed with a
  precondition; `pre` is the precondition definition theorem.  Pre
  constants get the default `<name>_pre` naming (`allow_pre = NONE`
  path through `mk_pre_vars`/`mk_pre_var`), exactly what `cv_trans` on
  a partial function already defines today before it raises.

- **D2 — reimplement the old names on top of the new ones.**
  `cv_trans` = `case cv_trans_opt_pre def of NONE => () | SOME _ =>
  failwith "Precondition generated! ..."`; same for `cv_auto_trans`.
  The `aconv (concl res) T` test then exists in exactly one place per
  worker, and the legacy `failwith` texts stay byte-identical (other
  code in the wild may match them, as HolRefute did).

- **D3 — printing behavior unchanged.**  When a precondition arises,
  the worker's pre branch calls `print_pre_goal`, which prints a
  Silent-level (i.e. unconditional) WARNING plus a proof skeleton.
  The `_opt_pre` variants inherit this.  Suppressing it for
  programmatic callers would mean threading a flag through
  `cv_trans_any`/`cv_trans_loop`; not worth it — the HolRefute
  selftest log shows the warning never fires on RefUTE paths in
  practice (the (Thy,Name) partial-constant pre-scan rejects those
  plans before translation).  Revisit only if the warning shows up in
  real REFUTE_TAC runs.

- **D4 — translate_checked drops its handler.**

      fun translate_checked prefix payloads definition =
        case cv_transLib.cv_auto_trans_opt_pre definition of
            NONE => ()
          | SOME _ =>
              raise Precondition
                (case partial_constant
                   [List.foldr Refute_Eval.Guard Refute_Eval.Prune
                      payloads] of
                     SOME name => name
                   | NONE => prefix)

  Non-precondition `HOL_ERR`s now propagate with no handler at all
  (before: re-raised from the handler).  Callers pass the result to
  `val _ = ...`, so the unit return type is preserved.

- **D5 — side-effect contract documented, not changed.**  Even in the
  `SOME` case the translation has already stored `[cv_rep]` results
  and defined pre constants; this matches `cv_auto_trans`'s current
  behavior of defining them and then raising.  HolRefute's theory
  bracket (`open_theory_bracket`/`close_theory_bracket` +
  `cv_memLib.prune_stale_entries`) reverts all of it, so the
  no-residue invariant is unaffected.  State this in the .sig comment
  so other callers know `SOME` is not side-effect-free.

- **D6 — separate commit.**  cv_transLib is shared HOL infrastructure;
  the API addition goes in its own commit ("cv_transLib: expose
  precondition outcome structurally") ahead of the HolRefute commit
  that consumes it, so HOL reviewers can assess it independently.

## Implementation steps

1. **cv_transLib.sml** — next to `cv_trans` (~line 663):

       fun cv_trans_opt_pre def = let
         val res = cv_trans_no_loop NONE NONE def
         in if aconv (concl res) T then NONE else SOME res end

       fun cv_trans def =
         case cv_trans_opt_pre def of
             NONE => ()
           | SOME _ => failwith ("Precondition generated! " ^
                                 "Use `cv_trans_pre` instead of `cv_trans`.")

   and the same pair for `cv_auto_trans` (~line 855) built on
   `cv_trans_loop NONE NONE [Def def]`.

2. **cv_transLib.sig** — add under the existing trans block:

       (* Like cv_trans / cv_auto_trans, but report a generated
          precondition as SOME <pre definition> instead of failing.
          On SOME, the guarded [cv_rep] results and the <name>_pre
          constants have already been defined. *)
       val cv_trans_opt_pre      : thm -> thm option
       val cv_auto_trans_opt_pre : thm -> thm option

3. **Refute_EvalCv.sml** — rewrite `translate_checked` per D4; delete
   the `String.isSubstring "Precondition generated"` test.  Confirm
   with `grep -rn "Precondition generated" src/` that no other caller
   matches the string (today only Refute_EvalCv does).

4. **cv_compute automation selftest**
   (`src/num/theories/cv_compute/automation/selftest.sml`, which uses
   the "run it, failure = exception" style): add

   - a total definition translated via `cv_auto_trans_opt_pre`,
     asserting `NONE` and that `cv_eval` works on the constant;
   - a partial definition (e.g. `Define` of a head function over an
     argument list, or anything using `HD`), asserting
     `SOME pre` with `is_eq`/shape checks on `concl (SPEC_ALL pre)`,
     and that the equivalent `cv_trans` call still raises with the
     legacy message (guards D2's compatibility).

5. **HolRefute regression**: no test additions needed — the
   Inapplicable/GaveUp precondition paths are already asserted by
   `src/HolRefute/selftest.sml`.

## Build & verify

    # automation band (pre-boss heap):
    cd src/num/theories/cv_compute/automation
    ../../../../../bin/Holmake --holstate=$HOLDIR/bin/hol.state0
    ./selftest.exe

    # HolRefute (plain Holmake):
    cd src/HolRefute && ../../bin/Holmake && ./selftest.exe
    cd theory_tests && ../../../bin/Holmake

Style: no tabs, no trailing whitespace, < 80 columns
(`tools/h4pedant`).

## Risks

Low.  Pure API addition; old entry points are re-expressed with
byte-identical failure messages, so no existing caller can observe a
difference.  The only behavioral change is inside HolRefute, where an
error-message reword can no longer silently reroute the substrate
fallback.
