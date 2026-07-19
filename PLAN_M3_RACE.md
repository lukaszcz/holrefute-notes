# Refute M3 — race decisiveness: implementation plan

Plan for folding the reachable-certainty rule into M3. Supersedes the
`decisive` half of `PLAN_M3.md` M3-D2 and §5.2; §7 of this file states
the edits those two need. Scope is deliberately narrow: the predicate
that decides when a search may stop, its two call sites, and the tests
that pin it. No change to `certainty_rank`'s order, to
`best_counterexample_result`'s merge, or to any backend's `run`.

All `file:line` references are against the working tree at the time of
writing (HEAD `ff5f15594` plus the `/simplify` cleanup diff).

## 0. Why this plan exists

`decisive` currently exists **twice**, with different semantics, and
neither copy states the reasoning that would let a reader tell which is
right.

| | `Refute_Core.sml:1215` | `Refute_ModelFinder.sml:629` |
|---|---|---|
| stops on | `Genuine` only | `Genuine` or `QuasiGenuine` |
| governs | the backend race (`run_backend`, `:1271`) | the instance loop inside MF (`search`, `:668`) |

The history explains the split but does not resolve it:

- `4dd5e164c` ("make backend races certainty-aware") implemented M3-D2
  as `certainty_rank (#certainty cex) >= 2` — i.e. "Genuine or
  QuasiGenuine", derived from the rank order.
- `ff5f15594` ("Fix Refute result selection and temp files") narrowed
  the Core copy to `case #certainty cex of Genuine => true | _ => false`
  and added the pinning test `quasi_does_not_interrupt_genuine`
  (`selftest.sml:4201`). That change is **correct** and must be
  preserved: it extends D2's own rationale — a fast, weaker result must
  not suppress a slower Genuine one — from `Potential` up to
  `QuasiGenuine`. MF (weight 50) would otherwise beat QC (weight 20) to
  the finish with a strictly worse answer.
- The MF copy was not updated by that commit and is now stale.

Fixing this by copying the constant into MF would leave the same trap:
two hardcoded thresholds, no stated reason, and a plan (D2/§5.2) that
contradicts both. `/simplify` proposed unifying them and was correctly
skipped — but only because the change looked behavioural, not because
the analysis was available.

### 0.1 The capability gap

The original version of this plan incorrectly equated `Genuine` with
certification.  QC does require certification, but MF deliberately preserves
Nitpick's model-theoretic verdict: `fallback_certainty sound genuine`
returns `Genuine` with `cert = NONE` when `genuine_means_genuine` holds.
`PLAN_M3.md` and the live acceptance corpus both pin that outcome, including
for gated instances.

Consequently neither `requires` nor executability determines a backend's
maximum certainty.  `AnyGoal` does not mean "at most QuasiGenuine", and
`ExecutableGoal` does not by itself promise that a backend returns Genuine.
Inferring a ceiling from those fields would be an unsafe under-estimate for
MF and an unjustified coupling for future backends.

The real bug is an interface gap: Core needs a backend-specific upper bound
to apply the reachable-certainty rule, but the backend record exposes only
applicability.  The general fix is a separately registered certainty-ceiling
callback with a conservative default, not knowledge of MF configuration in
Core and not a backend-name table.

## 1. The rule

> A result is decisive iff its best certainty is at least the best
> certainty still reachable by any backend that may yet run.

Both current constants are special cases.  When any selected backend
declares `Genuine`, the rule reproduces `ff5f15594` exactly (including
`quasi_does_not_interrupt_genuine`).  A backend that can prove a tighter
upper bound may declare `QuasiGenuine` or `Potential`, allowing the race to
stop at that bound without constraining how other backends compute results.

## 2. Decisions

| # | Decision | Choice |
|---|----------|--------|
| R1 | Mechanism | **Reachable-certainty ceiling**, computed once per `refute_problem` and compared against the result's best certainty. Rejected: hardcoding a second constant in MF (re-creates the drift); leaving MF's copy (stale, and the divergence is undocumented). |
| R2 | Ceiling source | **Backend-declared callback registered alongside the backend** (§3). `register_backend` remains source-compatible and defaults to `Genuine`; `register_backend_with_ceiling` opts into a tighter config/instance-sensitive bound. The callback is registration metadata, not a field on every backend literal and not a central table keyed on backend name. |
| R3 | Pending set | **Static** — the ceiling is computed over the *selected* backend set before the race starts, not over the set still running. `ParList`'s interface is `get_some`/`get_first` only (`portableML/poly/concurrent/ParList.sig`); it exposes no pending-set view, and a dynamic ceiling would be racy under `get_some`. The static ceiling is conservative (never lower than the true one), so it can only fail to stop early — never stop too early. |
| R4 | Error direction | **Over-estimates are safe, under-estimates are not.** A ceiling that is too high merely forgoes a short-circuit (today's behaviour). A ceiling that is too low stops the race while a better result was still reachable. Every derivation rule in §3 is therefore written to round *up*. |
| R5 | MF's copy | **Deleted.** `Refute_ModelFinder.search` calls `Refute_Core.decisive` with the ceiling for its own instance set. One definition, two applications. |

## 3. Declaring and aggregating ceilings

`Refute_Core` stores a `backend_registration` containing the unchanged
backend record and a `certainty_ceiling` callback:

```sml
type certainty_ceiling = config -> instance list -> certainty
type backend_registration =
  {backend : backend, certainty_ceiling : certainty_ceiling}

fun register_backend backend =
  register_backend_with_ceiling backend (fn _ => fn _ => Genuine)

fun reachable_certainty cfg instances registrations =
  List.foldl (fn (registration, best) =>
    let val ceiling = #certainty_ceiling registration cfg instances
    in if certainty_rank ceiling > certainty_rank best then ceiling
       else best
    end) (Potential ["no selected backend"]) registrations
```

The default is the top of the certainty order, so every existing and
third-party backend remains safe without source changes.  Precise backends
can opt into `register_backend_with_ceiling`; the callback receives exactly
the config and instances later passed to `run`.

MF's callback preserves uncertified Genuine.  Certification is reachable
when `falsify` is true and some instance is executable.  Genuine fallback is
reachable unless the current `wf` or `total_consts` configuration makes
`genuine_means_genuine` false independently of the translated problem.  If
either route remains possible the ceiling is `Genuine`; only when both are
precluded is it `QuasiGenuine`.  Unknown future conjuncts conservatively
leave the ceiling at `Genuine`.

`certainty_rank` stays the single owner of the order, so declarations,
stopping, and `best_counterexample_result` cannot acquire competing literal
thresholds.  The empty-registration result is irrelevant because `execute`
returns `Unknown` before entering the race when no backend is selected.

## 4. Code changes

### 4.1 `Refute_Core.sml`

1. Add `instance_is_executable` and express
   `instances_are_executable` as `List.all instance_is_executable`.
2. Add `certainty_ceiling`, `backend_registration`,
   `register_backend_with_ceiling`, and `reachable_certainty`.  Keep
   `register_backend` as the conservative, source-compatible wrapper.
3. Re-sign `decisive` to take the ceiling, restoring the rank-based
   form with a derived threshold:

```sml
  fun decisive cfg ceiling (Counterexample cexs) =
        not (null cexs) andalso
        (#abort_potential cfg orelse
         (case best_certainty cexs of
              SOME certainty =>
                certainty_rank certainty >= certainty_rank ceiling
            | NONE => false))
    | decisive _ _ _ = false
```

4. Thread the ceiling through `run_backend` (`:1255`), which becomes
   `run_backend cfg ceiling instances (backend, result_ref)`.
5. In `execute ()` (`:1342`), select registrations, filter them by the
   enclosed backend's requirement, and compute the ceiling once:

```sml
          val ceiling = reachable_certainty cfg instances selected
```

   and pass it to both `ParList` arms (`:1364-1368`).
6. Export `instance`, `certainty_ceiling`, and
   `register_backend_with_ceiling` through `Refute.sig`.  Existing source
   using `register_backend` remains unchanged; precise third-party backends
   get the same capability as shipped backends.

`#abort_potential` keeps its exact meaning ("any counterexample is
decisive") and now reads correctly as an override of the ceiling.

### 4.2 `Refute_ModelFinder.sml`

1. Delete `decisive` (`:629-638`).
2. Define `kodkod_certainty_ceiling` from MF's certification and genuine
   fallback conditions (§3).  In `run`, compute it once for the ordered
   instances before `search`:

```sml
    val ceiling = kodkod_certainty_ceiling config ordered
```

3. Replace the call at `:668` with
   `Refute_Core.decisive config ceiling result`.
4. Register the backend with `register_backend_with_ceiling` so the outer
   race uses the same declaration as the instance loop.

MF's `certainty_is_genuine`/`certainty_is_potential` (`:220`, `:223`)
are **not** touched: they drive the `max_genuine`/`max_potential`
counters, which are a different mechanism (how many models to collect),
not a stopping rule.

### 4.3 Public facade

`Refute.sml` and `Refute.sig` expose the opt-in registration function and
the callback's `instance` type.  The backend record and every existing
literal remain unchanged.  QC continues to use `register_backend`, whose
conservative `Genuine` default is exact for QC.

## 5. The invariant this rests on

> **For the same configuration and instances, a backend's returned
> certainty never exceeds its registered ceiling.**

This is the exact property required by R4 and does not conflate semantic
genuineness with theorem certification.  `register_backend` enforces the
property automatically by choosing the top element `Genuine`.
`register_backend_with_ceiling` is an optimization contract: a backend may
choose any tighter bound it can justify, but an under-estimate is invalid.

The README states both the contract and the distinct roles of `certainty`
and `cert`.  Unit tests pin MF's declaration for executable, gated, mixed,
falsify, `wf`, and `total_consts` configurations; the live acceptance corpus
checks that every returned MF counterexample is within its declared bound.

## 6. Tests

All in `src/HolRefute/selftest.sml`, reusing the race stub
infrastructure at `:4091-4171` (`race_*_enabled` refs,
`mark_race_potential_started`, `stub_cex`).

### 6.1 Regression guards (must pass unchanged)

- `quasi_does_not_interrupt_genuine` (`:4201`) — executable goal
  ``T`` ⇒ ceiling `Genuine` ⇒ `QuasiGenuine` not decisive. This is the
  `ff5f15594` pin and the single most important test in this plan.
- `potential_does_not_interrupt_genuine` (`:4173`) — unchanged.
- `potential_merge_uses_backend_weight` (`:4229`) — unchanged; the
  merge path is untouched.
- The full `HOLSELFTESTLEVEL=2` run and the `theory_tests` pair.

### 6.2 Ceiling unit tests

Direct tests of `reachable_certainty` and MF's callback:

| instances/config | declarations | expected |
|---|---|---|
| any | `[QuasiGenuine; Genuine]` | `Genuine` |
| any | `[QuasiGenuine]` | `QuasiGenuine` |
| empty registration set | `[]` | `Potential` (unreachable sentinel) |
| executable, default MF | kodkod | `Genuine` (certification or fallback) |
| executable, `falsify = false` | kodkod | `Genuine` (fallback) |
| gated, default MF | kodkod | `Genuine` (uncertified fallback) |
| gated, `wf = true` | kodkod | `QuasiGenuine` |
| mixed, `wf = true` | kodkod | `Genuine` (certification rounds up) |

### 6.3 The fix, at the race level

New `quasi_is_decisive_at_declared_ceiling`: two general `AnyGoal` stubs
both declare `QuasiGenuine`; the first returns that certainty and the second
sets a `started` ref.  In the deterministic sequential race, assert the
result is the first backend's quasi-genuine result **and** the second backend
never started.  The flag makes this a decisiveness test rather than merely a
merge test.

### 6.4 The fix, at the MF level

New `mf_instance_loop_stops_at_reachable_genuine`: a polymorphic goal with
three monomorphic instances, run through kodkod, asserting the instance loop
returns exactly the first instance's Genuine result (`card = 1`).  Gate on
Kodkodi configuration with the other level-2 live suites.

### 6.5 Invariant guard

For every live MF acceptance case, compute the declared ceiling over the
same preprocessed instances and assert every returned counterexample's rank
is at most the ceiling rank.  Existing acceptance pins continue to require
`Genuine` with `cert = NONE` for the relevant gated cases.

## 7. `PLAN_M3.md` reconciliation

Both sites must describe the declared-ceiling rule; leaving the former
constructor threshold would lead the next reader to "fix" the code back and
break `quasi_does_not_interrupt_genuine`.

- **M3-D2 row** (line 111): replace "a backend result wins the race iff
  it contains a counterexample with certainty `Genuine` or
  `QuasiGenuine`" with the R1 rule, noting it degenerates to
  `Genuine`-only whenever any selected backend may return Genuine, and citing
  this file.
- **§5.2** (lines 527-536): the pseudocode `#certainty c <> Potential`
  is the pre-`ff5f15594` rule. Replace with the §4.1 form and add the
  ceiling derivation.
- Add a pointer from PLAN_M3 §15 (implementation order) to §8 below.

## 8. Implementation order (bisectable)

Each step builds and keeps the suite green on its own.

1. **Ceiling, unused.** Add `instance_is_executable`, registration metadata,
   `reachable_certainty`, MF's callback, and the §6.2 unit tests.
   `decisive` untouched. Zero behaviour change.
2. **Thread it.** Re-sign `decisive`, thread through `run_backend`,
   compute in `execute ()`.  Existing registrations still default to
   `Genuine`, so shipped behaviour is bit-identical and §6.1 must stay green
   unchanged — that is the check that this step is a refactor.
3. **Prove the new behaviour.** Add §6.3. This is the first commit
   whose test would fail before it.
4. **Unify MF.** Delete MF's `decisive`, call Core's with its callback,
   and use the same callback for backend registration. Add §6.4.
5. **Invariant + docs.** §6.5, the README contract (§5.1), and the
   `PLAN_M3.md` edits (§7).

Steps 1-3 are independently useful; if 4 proves awkward, MF keeping a
locally-computed ceiling is an acceptable stopping point, provided it
calls `Refute_Core.decisive`.

## 9. Non-goals and risks

**Non-goals.** No mandatory `ceiling` field on `backend` (R2). No
dynamic pending-set tracking (R3). No change to `certainty_rank`'s
order, to `best_counterexample_result`, to the `max_genuine`/
`max_potential` counters, or to backend `run`. No new user-facing config.

**Risks.**

- *Ceiling too low stops the race early.* The only real failure mode
  (R4). Bounded by the §5 contract and guarded for shipped MF by §6.5.
  Legacy and unknown backends default to the top element.
- *Callback drift.* MF's verdict formula may gain conjuncts in M4.  The
  callback only lowers its ceiling for configuration conditions that already
  force the formula false; unknown conditions therefore over-estimate safely.
- *Test theatre.* §6.3 must assert the slower backend never *started*,
  not merely that the outcome is quasi-genuine — the latter passes
  under the current code and would give false confidence.
- *Plan drift.* §7 is not optional. Leaving PLAN_M3 D2/§5.2 stating
  the old rule is what produced this divergence.
