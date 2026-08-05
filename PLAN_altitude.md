# Refute — altitude fixes: implementation plan

Planned 2026-07-24 against the `nitpick` working tree (post-`/simplify`
sweep). Five findings where the current code solves a problem one layer
below where it arises: a global ref standing in for a per-backend property,
two dispatches that re-derive a typed decision by matching on its rendered
name, one representation convention known independently in two modules, and
one mode flag re-tested at every emission site. None is a bug; each is a
place where the next change has to rediscover a decision that should have
been recorded once.

Each is a redesign rather than a tidy-up, which is why the sweep skipped
them. They are independent and can land in any order.

## 0. Common constraints

- Gate for each step: `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute`,
  including `theory_tests/`.
- These are refactors. Refusal strings, selection order, certification
  verdicts, and generated-code text must be unchanged. A1 and A5 in
  particular must produce byte-identical emitted SML — diff the generated
  source in a selftest rather than trusting end-to-end results.
- `tools/h4pedant/h4pedant --unicodeok src/HolRefute`; no tabs, no trailing
  whitespace, < 80 columns.
- Module dependency direction is fixed and constrains two of these:
  `Refute_Extract` references `Refute_EvalSML` (82 sites); `Refute_EvalSML`
  never references `Refute_Extract`. Shared knowledge must therefore sink
  to the lower module, never rise.

## 1. A1 — `executable_goal_override` is a global ref standing in for a
backend property

**Current shape.** `Refute_Core.sml:1435-1437` declares a module-level
`ref` defaulting to a constant-`false` function. `meets_requirement`
(`:1439-1443`) consults it when a backend declares `ExecutableGoal`.
`Refute_QC.register_backends` assigns it exactly once, at `:1165`, as part
of the same sequence that registers the substrates and backends.

The comment at `:1431-1434` is explicit that this is "a backend-level
exception to the ordinary executability gate" — which is precisely the
statement that it should be attached to a backend, not to the module. As
written it is a global whose correctness depends on registration order, is
invisible at the backend definitions that rely on it, and would silently
apply to any future backend that declares `ExecutableGoal`.

**Change.**

1. Add an optional field to `Refute_Core.backend` (`:141-147`):
   `executable_exception : (config -> instance list -> bool) option`,
   defaulting to `NONE` at every existing backend definition.
2. `meets_requirement` (already taking the backend) consults
   `#executable_exception backend` instead of the ref.
3. `Refute_QC` moves `smart_gate_override` onto the three backend records
   that should carry it — determine which by reading what
   `smart_gate_override` actually gates; if it is all three, say so in a
   comment rather than reintroducing a shared default.
4. Delete the ref and the assignment at `:1165`.

**Test.** A backend registered with `ExecutableGoal` and no exception must
still be excluded for a non-executable goal even after `register_backends`
has run — today that is only true by virtue of the override function
inspecting its arguments, and the test would not distinguish the two
designs. Assert selection directly on a locally-defined backend.

## 2. A2 — `preflight_substrate` hard-codes the native substrate by name

**Current shape.** `Refute_QC.sml:741-754`. After the generic
`eval_preflight`, it tests `#name substrate = "native"` and, only then,
calls `Refute_Extract.native_preflight`. Any future substrate needing a
preflight has to be added to this conditional, in QC, away from its own
definition — and a substrate renamed in its own module silently loses its
preflight here.

**Change.** `Refute_Eval.substrate` is `{name, priority, compile}`. Add
`preflight : (config -> strategy -> plan list -> eval list -> string list)
option`, defaulting to `NONE`. `Refute_EvalSML.register_substrate` supplies
`SOME Refute_Extract.native_preflight`; `preflight_substrate` calls
whatever the substrate declares. The QC-side conditional disappears.

**Test.** Register a dummy substrate with a preflight returning a fixed
reason and assert `Inapplicable` carries it — `selftest.sml` already has a
`dummy_compile` (`:14151`) to model this on.

## 3. A3 — `record_candidate` recovers the strategy by matching its name

**Current shape.** `Refute_QC.sml:506-517` takes `backend : string`. The
caller at `:1090` computes it as `strategy_name strategy` (`:820-822`),
and `record_candidate` then tests `backend = "narrowing"` at `:547` and
again at `:574` to decide partial-universal handling and the case-tree
certification path.

So a typed `strategy` is converted to a display string and then
re-discriminated by that string, in the same call chain. The display name
and the dispatch key are now the same value, which means renaming a backend
for readability would change control flow.

**Change.** Pass the `strategy` itself in the record (keeping `backend :
string` only if it is genuinely needed for display, which `:1091-1095`
suggests it is — then it should be derived at the point of printing).
Replace both string tests with matches on `Narrowing`.

**Test.** Existing narrowing certification and partial-display tests cover
the behaviour; add an assertion that `strategy_name` is not consulted on
the certification path, e.g. by making the three names distinct fixtures in
a local test rather than pinning the production names.

## 4. A4 — the char-list/string representation is known independently in
two modules

**Current shape.** `Refute_EvalSML.reconstruction_arg` (`:195-215`)
re-derives, from first principles, that a `list$CONS` whose value has type
`string` must be destructured with `Literal.relaxed_dest_string_lit` and
split into `String.sub`/`String.extract`. `Refute_Extract` holds the same
convention on the emission side: `is_char_list` (`:171`), the emitters at
`:1770-1776`, and the scrutinee handling at `:1614` and `:1674`.

Neither module is wrong; the convention simply exists twice, and a change
to how strings are represented has to be made in both without anything
connecting them.

**Change.** Because `Refute_Extract` depends on `Refute_EvalSML` and not
the reverse, the shared convention must live in `Refute_EvalSML` (or lower,
in `Refute_Util`). Introduce one place that answers "is this type the
char-list representation, and how does a value of it destructure into head
and tail" and have both the reconstructor and the emitters consume it.

**Test.** A reconstruction round-trip: emit a string-typed value through
`Refute_Extract` and reconstruct it through `reconstruction_arg`, asserting
the empty-string `Stuck` path (`:208`) and a multi-character split both
behave as today.

## 5. A5 — strict/lazy discipline re-decided at every emission site

**Current shape.** `Refute_Extract.sml` tests `is_lazy context` (`:135`) at
roughly twenty independent emission points: `:175`, `:176`, `:185`, `:245`,
`:397-399`, `:441`, `:459-460`, `:478`, `:518`, `:525`, `:563-564`, `:581`,
`:584`, with the `lazy_delay`/`lazy_force`/`lazy_defer`/`lazy_apply` family
at `:874-879` and the custom-type path at `:891-902`. Several sites define
their *own* local `force` (`:459`, `:563`) rather than sharing one.

The module comment at `:13-14` states the discipline correctly — "only
eliminators (case, primitive observation, and equality) force" — but that
rule is enforced by twenty separate readings of a boolean rather than by
any structure. This is the same hazard class that produced the `total`
vestige recorded in `M5_ACCEPTANCE_SWEEP.md`: a global strictness property
of the port, re-decided locally.

**Change.** Build the mode-dependent operations once, from the context,
into a record — `{suspend, force, delay, defer, apply, wrap_type,
algebraic}` — and have the emission sites call through it. The strict mode
supplies identities and the lazy mode supplies the `Susp` forms; the
twenty `is_lazy` tests collapse to one construction. The local `force`
definitions at `:459` and `:563` go away.

Do this mechanically and in one commit, so the diff is reviewable as
"same expression, routed through the record". Do not take the opportunity
to change any site's strictness while moving it.

**Test.** This is the change most at risk of silently altering generated
code, and end-to-end results will not catch a strictness change that only
costs time. Add a golden that captures the emitted SML source for one
strict and one lazy extraction and assert it byte-for-byte across the
refactor. Capture the goldens *before* starting.

## 6. Order and gating

A1, A2, A3, and A4 are independent and small; land them in that order, each
its own commit with the level-2 gate green. A5 is larger than the other
four together and should land last and alone, behind its own goldens.

## 7. Exit criteria

1. No global ref mediates backend selection; `Refute_Core` has no
   `executable_goal_override`.
2. No substrate or strategy is dispatched on by its display name anywhere
   in `Refute_QC`.
3. The char-list representation convention has exactly one home, in a
   module `Refute_Extract` depends on.
4. `is_lazy` is consulted once per extraction, at record construction.
5. Emitted-source goldens for one strict and one lazy extraction are
   unchanged across the whole sequence.
6. `HOLSELFTESTLEVEL=2 Holmake` green including `theory_tests/`; h4pedant
   clean.
