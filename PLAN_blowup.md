# PLAN_blowup — fix exponential Guard duplication in native compilers

Status: planned, not started.
Scope: `src/HolRefute/Refute_Extract.sml` (the two plan compilers),
`src/HolRefute/selftest.sml` (tests).  No other files.

## Problem

Both native plan compilers compile the *rest of the plan* twice at
every `Guard` node (Refute_Extract.sml:2282 exhaustive, :2353
random):

    val continued = compile_exhaustive_plan next environment genuine_only
    val tainted   = compile_exhaustive_plan next environment "false"

`continued` is the continuation when the guard evaluated cleanly;
`tainted` is the same continuation for when the guard's evaluation
got stuck (any downstream hit must then be reported non-genuine).
The only difference is the genuine flag — but that flag is a
compile-time string spliced into the generated SML, so the whole
downstream plan text is emitted twice, specialized per flag value.
The duplication composes: k nested Guards emit 2^k textual copies of
the innermost plan.  Guards nest whenever a conjecture has several
preconditions (`P1 ⇒ P2 ⇒ ... ⇒ concl`) — the common REFUTE_TAC
shape — so guard-heavy goals pay exponentially in generated-source
size and Poly/ML compilation time.  Only Guard duplicates: Bind's
fallback and Split's branches each compile a *different* subplan
once.

## Key fact the design builds on

The two copies differ only in the boolean expression fed to
`refute_hit (env, <genuine>)` at downstream Test nodes.  Making that
a *runtime* value lets the continuation be emitted once: define a
local function at the Guard site, parameterized by the genuine flag,
and call it from both branches.  Because the function is defined
inline (`let fun ... in ... end`) at the point where the Guard text
is emitted, every generated variable the continuation references
(environment bindings from enclosing Bind/Gen/Split, the random
compiler's current `state` variable, the card's `genuine_only` /
`size` / `complete` / `tests`) is already in lexical scope — no
hoisting, no extra plumbing.

## Decisions (settled)

- **D1 — per-Guard local continuation function, genuine as its
  parameter.**  Each Guard emits

      let fun refute_guard_<n> refute_genuine_<n> = <next, once>
      in <guard test dispatching to refute_guard_<n>> end

  The compile-time `genuine_only`/`genuine` parameter of the
  compilers keeps its type (a string holding a generated-code bool
  *expression*); the continuation body is compiled with the
  parameter name as that expression, so downstream `refute_hit`
  calls and nested Guards receive the runtime value.  Rejected
  alternatives: (a) post-hoc downgrading (`case k () of RefuteHit
  (e, _) => RefuteHit (e, false) | r => r`) — not provably
  equivalent, because `refute_hit` passes the whole `(env, genuine)`
  pair through the runtime `ignored_filter`
  (Refute_Extract.sml:1852) before the wrapper could downgrade;
  (b) threading a taint ref through the whole card — touches every
  arm of both compilers for no extra benefit.

- **D2 — serial-unique names.**  A `val guard_serial = ref 0` local
  to `extract_tests` (next to `recovery`, ~line 2194) supplies
  `refute_guard_<n>` / `refute_genuine_<n>`.  Uniqueness avoids any
  shadowing subtleties between nested Guards and keeps the generated
  source debuggable.  Collision with user variables is the same
  accepted hazard class as the existing fixed `refute_value` /
  `term_<x>` / `state_<x>` names (`clean_name` does not reserve the
  `refute_` prefix); serial suffixes make it strictly less likely.
  The ref is local per extraction, so output stays deterministic for
  a given plan list.

- **D3 — uniform emission, no special cases.**  Emit the
  continuation function at every Guard, even when the incoming
  genuine expression is already `"false"` (both calls become
  `k false`) or `next` is small.  The two branches must share one
  copy in *all* cases or nesting re-introduces the blow-up; special
  cases would buy nothing but divergence between the two compilers.

- **D4 — everything else unchanged.**  Bind fallback still compiles
  with literal `"false"` (a valid expression for the parameter),
  Split still compiles each branch once, `recovery` /
  `random_recovery` / `safe_value` keep their shapes.  Test nodes
  are untouched — they already emit `refute_hit (env, <genuine
  expression>)` and the expression just becomes a variable name
  inside guarded regions.

- **D5 — semantics oracle is the compute substrate.**  The selftest
  already asserts generated ≡ compute on a stuck-guard plan for both
  strategies (`partial_plan_checks`, selftest.sml:665 `guard = Guard
  (stuck_bool, Test F)` with `check guard`).  Extend the same
  cross-check to *nested* guards (taint must survive the
  continuation boundary), and add a source-size regression that
  fails on exponential emission (step 3).

- **D6 — single HolRefute commit.**  Purely internal to
  Refute_Extract + its selftest; no shared-infrastructure split
  needed.

## Implementation steps

1. **Exhaustive compiler** (Refute_Extract.sml:2282).  Add near
   `recovery`:

       val guard_serial = ref 0
       fun guard_names () =
         let val n = (guard_serial := !guard_serial + 1;
                      integer (!guard_serial))
         in ("refute_guard_" ^ n, "refute_genuine_" ^ n) end

   Rewrite the Guard arm:

       | Guard (tm, next) =>
           let
             val (name, flag) = guard_names ()
             val body =
               compile_exhaustive_plan next environment flag
             val stuck = recovery "complete" "genuine_only"
               (name ^ " false")
           in
             "let fun " ^ name ^ " " ^ flag ^ " = " ^ body ^ "\n" ^
             "in " ^
             safe_value (expression context tm) stuck ^
             "if refute_value then " ^ name ^ " " ^ genuine_only ^
             " else RefuteContinue) end"
           end

   (The trailing `)` still closes `safe_value`'s open paren, as
   today; the `let`/`end` wrap the whole emission.)

2. **Random compiler** (Refute_Extract.sml:2353).  Same shape; the
   continuation captures the current `state` variable lexically (a
   Guard consumes no randomness, so both branches continue from the
   same state, exactly as today):

       | Guard (tm, next) =>
           let
             val (name, flag) = guard_names ()
             val body =
               compile_random_plan next environment flag state
             val stuck = random_recovery state (name ^ " false")
           in
             "let fun " ^ name ^ " " ^ flag ^ " = " ^ body ^ "\n" ^
             "in " ^
             safe_value (expression context tm) stuck ^
             "if refute_value then " ^ name ^ " " ^ genuine ^
             " else " ^ parens ("RefuteContinue, " ^ state) ^
             ") end"
           end

3. **selftest.sml — two additions.**

   - *Nested-guard semantics*: in `partial_plan_checks`, add

         val nested_guard =
           Guard (boolSyntax.T, Guard (stuck_bool, Test boolSyntax.F))
         val guard_after_stuck =
           Guard (stuck_bool, Guard (boolSyntax.T, Test boolSyntax.F))

     and include `check nested_guard andalso check guard_after_stuck`
     in the result — `generated_compute_agree` (both strategies)
     asserts hit/genuineness/completeness parity with the compute
     substrate, which is the taint-propagation property the
     continuation must preserve.

   - *Blow-up regression*: new `guard_scaling_checks ()` beside
     `wide_word_extraction_checks`:

         fun guard_scaling_checks () =
           let
             val flag = Term.mk_var ("guard_flag", ``:bool``)
             fun nest 0 = Test boolSyntax.F
               | nest n = Guard (flag, nest (n - 1))
             val plan = Gen (flag, nest 12)
             fun occurrences text source = ...
               (* count non-overlapping occurrences via
                  String.isSubstring on suffixes / an index loop *)
             fun linear strategy =
               let val {source, ...} =
                 extract_tests default_config strategy [plan]
               in occurrences "tests := !tests + 1" source <= 2 end
           in
             linear Exhaustive andalso linear (Random {seed = 1})
           end

     `"tests := !tests + 1"` is emitted exactly once per Test node;
     the old scheme emits it 2^12 times here, the new one once.
     Register with the existing `require_msg (check_result ...)`
     pattern after wide_word_extraction_checks (selftest.sml:789),
     message: `"guarded plan extraction duplicated continuations"`.

4. **Sanity sweep**: confirm no selftest source-substring assertion
   mentions guard-generated text (today's assertions target
   `IntInf.pow`, `refute_norm`, `and f_rx_odd_`, `datatype` — all
   unaffected); `grep -n "refute_guard\|refute_genuine" src/` should
   hit only the new emitter and test.

## Build & verify

    cd src/HolRefute && ../../bin/Holmake && ./selftest.exe
    cd theory_tests && ../../../bin/Holmake

The generated-code paths are compiled by Poly/ML at selftest time
via `Refute_EvalSML.compile_install`, so any syntax slip in the new
emission fails loudly there.

Style: no tabs, no trailing whitespace, < 80 columns
(`tools/h4pedant`).

## Risks

Low-to-moderate.  The generated source changes shape at every Guard,
but semantics are pinned by the compute-substrate agreement checks
(existing single-guard + new nested-guard), and genuineness handling
is byte-for-byte the same mechanism as today — the literal
`true`/`false` just becomes a bound variable.  The one behavioral
coupling to watch is `refute_hit`'s `ignored_filter` receiving the
correct genuine flag at call time; D1 preserves that exactly (and is
why the cheaper downgrade-wrapper design was rejected).
