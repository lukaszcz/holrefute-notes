# Refute — smart-plan validator deduplication: implementation plan

Planned 2026-07-24 against the `nitpick` working tree (post-`/simplify`
sweep). This was the sweep's largest single finding, ranked first by two of
the four review agents and skipped because it is a cross-module refactor of
trust-critical validation rather than a cleanup. Every line reference below
was read at planning time.

## 1. What is actually duplicated

`Refute_EvalEnum.prepare` (`Refute_EvalEnum.sml:61`, validator at
`:150-320`) and the validator embedded in `Refute_Extract`
(`Refute_Extract.sml:2436-2631`) are the same walker over the same IR,
written twice. Shared, near-verbatim: `vars_bound`, `require_bound`,
`fresh_in`, `validate_executable`, `same_types`, `mode_shape`,
`program_for`, `validate_program` (with its `premise` and `clause`
sub-walks), and `validate_plan` across all of `Test`, `Gen`, `Bind`,
`Split`, `Guard`, `SmartGuard`, `Enum`, and `Prune`. The refusal message
strings are identical down to the `"smart plan: "` prefix.

**They are not, however, identical in strength**, and the divergence is not
recorded anywhere today:

| # | `Refute_EvalEnum` | `Refute_Extract` | Stronger side |
|---|---|---|---|
| D1 | `reject` raises `Invalid` (`:20`) | `smart_reject` raises `NotExtractable` (`:99`, `:2436`) | neither — see §2.1 |
| D2 | gate is `null programs` (`:156`) | gate is `not strict andalso null enum_programs` (`:2456`) | Extract |
| D3 | `require_boolean` on `Test` (`:262`) and `Guard` (`:280`) | absent | EvalEnum |
| D4 | `validate_patterns` (`:172-186`): constructor-aware, `special_literal`-aware, recurses into constructor arguments, requires any other subterm bound and executable | `introduce` (`:2509-2512`): collects free variables only | EvalEnum |
| D5 | `validate_executable "clause output"` (`:243`) | absent | EvalEnum |
| D6 | `Split` branch also requires `length (distinct_terms variables) = length variables` (`:272`) | absent | EvalEnum |
| D7 | `SmartGuard` resolved inline over `programs` (`:283-299`) | resolved via `cached_all_input` (`:2588`) | neither — memoisation only |
| D8 | `Enum` checks version via `program_for` (`:308-317`) | additionally re-checks `same_relation` and `eq_mode` (`:2606-2612`) | Extract |

Each module is stricter than the other somewhere, which reads as drift
between two copies rather than as two deliberate strengths.

Dependency direction already permits sharing: `Refute_Extract` references
`Refute_EvalEnum` once and `Refute_EvalEnum` never references
`Refute_Extract`, so the shared validator lives in `Refute_EvalEnum` and
Extract consumes it.

## 2. Decision — D1: one validator at the strongest setting of each check

Owner decision, 2026-07-24. Extract the walker once into `Refute_EvalEnum`
with **no strength parameter**, adopting the stronger side of every
divergence. The alternative — extracting behind a policy record that
reproduces both current behaviours and flipping strengths later — was
considered and rejected: it preserves the drift as a set of configuration
flags and defers the decision that has to be made anyway.

The consequence is a deliberate behaviour change in **both** directions,
and this plan treats producing and reviewing that change as the main work.

### 2.1 D1 is not a strength difference

The two entry points must keep raising their own exception:
`Refute_EvalEnum` raises `Invalid`, `Refute_Extract` raises
`NotExtractable`, and their callers discriminate on that. The shared
validator therefore takes exactly one parameter, `reject : string -> 'a`,
and nothing else. Do not let this reintroduce a second parameter — one
argument is a signature, several are a policy record by another name.

### 2.2 What Extract gains (D3, D4, D5, D6)

Extract begins refusing plans it currently accepts: non-`bool` `Test` and
`Guard` bodies, clause and recursive-call patterns that are not
constructor applications over bound variables and literals, nonexecutable
clause outputs, and `Split` branches binding the same variable twice.

Effect: those goals raise `NotExtractable`, so native extraction declines
and `Auto` falls through to Cv and then compute. **Substrate names in
selftest golden output will change**, and each such change must be
inspected individually — a goal that stops extracting natively is either a
genuine defect the stronger check caught, or a check that is too strong for
the extraction path. Do not bulk-update goldens.

### 2.3 What `Refute_EvalEnum` gains (D2, D8)

This is the direction that is easy to overlook. Adopting the stronger side
of D2 means dropping the `null programs` early return in
`validate_executable`, so executability is validated even when no
enumerator programs are present — `EvalEnum` will refuse plans it accepts
today. Adopting D8 means the `Enum` node re-checks `same_relation` and
`eq_mode`, not only the version.

Both make `EvalEnum` raise `Invalid` on inputs that currently pass, which
surfaces as `Inapplicable` from the enum substrate rather than as a
fallback. Expect the same case-by-case review as §2.2.

### 2.4 D7 is not a strength question

Extract memoises `SmartGuard` resolution (`cached_all_input`, `:2588`);
`EvalEnum` resolves inline. Before adopting the cached form as the shared
one, confirm the two select the *same* program for the same input —
`EvalEnum` takes the first suitable program from `programs` (`:296-299`)
while Extract consults a cache built earlier in the run. If they can
disagree, this is a correctness question and not a performance one, and it
must be settled before extraction, not during it.

## 3. Steps

1. **Capture the baseline.** Before touching either module, add a selftest
   driving both validators over a shared corpus of well-formed and
   malformed plans, recording the exact refusal string or acceptance for
   each. Include at least one case per divergence D2–D8, so the corpus
   documents the asymmetry as executable fact rather than as the table in
   §1. This corpus is the deliverable that makes the behaviour change
   reviewable; without it, "the strengthening did what we intended" is
   unverifiable. Land it as its own commit, green, before step 2.
2. **Settle D7** per §2.4. If the two resolutions can disagree, fix that
   first and separately.
3. **Extract the walker** into `Refute_EvalEnum`, parameterised only by
   `reject`, at the stronger setting of D2–D6 and D8. Both call sites
   delegate to it; both copies' bodies are deleted in the same commit.
4. **Re-run the step-1 corpus** and classify every changed verdict as
   intended (§2.2, §2.3) or as a defect in the extraction. Record the
   classification alongside the corpus.
5. **Review each changed substrate name** in the selftest goldens
   individually, and update only those judged intended.
6. **Confirm the `strict` flag's role.** D2 was the only reason Extract
   validated when no enum programs were present (`:2456`). Once the early
   return is gone, check whether `strict` retains any meaning at this call
   site; if not, delete the parameter.

## 4. Risks

- This is the executability gate for generated native code. A validator
  that wrongly *accepts* does not produce a wrong answer directly — the
  substrate is untrusted and `Refute_Cert` re-proves every counterexample —
  but it yields compile failures or `Stuck` at runtime instead of a clean
  `Inapplicable`. A validator that wrongly *rejects* silently drops native
  extraction for goals that should have used it.
- Strengthening both validators at once means two independent sources of
  golden churn landing together. If the step-4 classification turns out
  ambiguous, split the commit by divergence (D3, D6, D5, D4 for Extract;
  D2, D8 for `EvalEnum`) rather than guessing — the extraction itself can
  stay, since it is the strengths and not the sharing that move behaviour.
- Level 2 is where cross-substrate conformance runs, so a fallback that
  changes which substrate answers is only visible there. Never gate this
  change on a level-1 run.

## 5. Exit criteria

1. `validate_program` and `validate_plan` exist once, in `Refute_EvalEnum`,
   taking `reject` and no other parameter.
2. Every divergence D2–D8 is resolved to its stronger side, with D7
   settled as a correctness question first.
3. The step-1 corpus runs against the unified validator, and every verdict
   that changed is classified in writing as intended.
4. Every substrate-name change in `selftest.sml` golden output has been
   inspected individually and justified; none was bulk-accepted.
5. `HOLSELFTESTLEVEL=2 Holmake` green including `theory_tests/`; h4pedant
   clean.
