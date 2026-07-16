# Plan: remove certify/retry duplication across the two QC backends

## Problem

`src/HolRefute/Refute_QC.sml` has two backend runners, `exhaustive_run`
(lines ~600–699) and `random_run` (lines ~732–820). Each independently
re-implements the same soundness-critical post-processing loop that runs
*after* the compiled search reports a `CexFound {env, genuine}`:

1. filter `env` down to the goal's free variables to build `bindings`;
2. construct the `Refute_Core.counterexample` record;
3. dispatch on `Refute_Cert.certify`:
   - `Certified c` → push `c` onto `counterexamples`;
   - `Discarded` → bump `discarded`, retry with the candidate added to
     `ignored`;
   - `Potential p` → three-way policy on `#abort_potential` /
     `genuine_only`, including the mid-search `report_outcome` call, then
     retry (forcing `genuine_only = true`) with the candidate ignored.

The two copies (`exhaustive_run.one`, lines 636–683; and
`random_run.remember`, lines 753–790) are byte-for-byte identical except
for two things:

- the backend label string (`"exhaustive"` vs `"random"`);
- the retry continuation (`one (card,size) …` vs `draw card size …`).

The **only** genuine per-backend differences in the surrounding code are:

| Concern                     | exhaustive                              | random                                   |
|-----------------------------|-----------------------------------------|------------------------------------------|
| backend label               | `"exhaustive"`                          | `"random"`                               |
| stats include `msec`        | yes (times each `#run`)                 | no                                       |
| retry continuation          | `one (card,size) go ig`                 | `draw card size go ig`                   |
| `complete` initial value    | `not (null entries)`                    | `List.all (not o plan_has_gen) plans`    |
| outer loop per entry        | one `#run` (`search`→`one`)             | up to `iterations` draws (`draws`)       |
| substrate selection         | via `selected_substrate`                | direct (`random_compile`)                |
| final `Unknown` message     | `"search space not exhausted"`          | `"random search exhausted"`              |

Everything in the table is legitimately backend-specific and stays put.
The certify/retry policy (rows *not* in the table) is what we extract.

## Cost of the status quo

The certification decision — the part that determines whether a reported
witness is emitted as genuine, suppressed, or retried — lives in two
places and can silently drift. It already has: `exhaustive` records
`msec` in the candidate's stats and `random` does not, which is fine, but
any *future* change to the certify semantics (a new `certainty` level, a
change to the abort/genuine-only rules) must be made twice and kept in
sync by hand.

## Design

Extract one top-level helper, `record_candidate`, that owns steps 1–3.
It takes everything it needs as parameters; it does not close over
`compiled`/`instances`, so it can live at module top level (place it
right after `elapsed_msec`, before `exhaustive_run`).

Relevant existing types (already in the file):

```sml
type candidate = {env : (term * term) list, genuine : bool}   (* line 193 *)
(* run_result: CexFound of candidate | Exhausted … | GaveUp …  line 197 *)
```

### New helper

```sml
(* Shared certify + retry policy for both QC backends.  Given a witness
   the compiled search reported, build the counterexample record, run it
   through Refute_Cert.certify, and apply the Certified/Discarded/
   Potential policy.  `retry go ig` re-runs the backend's own search with
   the extended ignore-set (each backend passes its own continuation). *)
fun record_candidate
      {config : Refute_Core.config,
       backend : string,
       instance : Refute_Core.instance,
       stats : (string * int) list,
       counterexamples : Refute_Core.counterexample list ref,
       discarded : int ref,
       retry : bool -> candidate list -> unit}
      {env, genuine, genuine_only, ignored} =
  let
    val bindings = List.filter
      (fn (variable, _) =>
        List.exists (fn free => Term.aconv free variable)
          (Term.free_vars_lr (#goal instance)))
      env
    val cex : Refute_Core.counterexample =
      { backend = backend,
        certainty = if genuine then Refute_Core.Potential []
          else Refute_Core.Potential ["evaluation stuck during testing"],
        bindings = rev bindings,
        evals = [], cert = NONE, scope = NONE,
        stats = stats }
    val next = {env = env, genuine = genuine} :: ignored
  in
    case Refute_Cert.certify
      {original = #original instance, evals = #evals instance,
       env = env, cex = cex} of
        Refute_Cert.Certified certified =>
          counterexamples := certified :: !counterexamples
      | Refute_Cert.Discarded =>
          (discarded := !discarded + 1; retry genuine_only next)
      | Refute_Cert.Potential potential =>
          if #abort_potential config andalso not genuine_only then
            counterexamples := potential :: !counterexamples
          else if genuine_only then retry true next
          else
            (Refute_Core.report_outcome config
               (Refute_Core.Counterexample [potential]);
             retry true next)
  end
```

Note `next` (the extended ignore-set) is now built once instead of thrice.

### Callers

**Exhaustive** — `one` keeps the timing and the `Exhausted`/`GaveUp`
handling; its `CexFound` arm becomes a single `record_candidate` call
whose `retry` re-invokes `one`:

```sml
fun one (card, size) genuine_only ignored =
  let
    val start = Time.now ()
    val result = #run compiled
      {genuine_only = genuine_only, card = card, size = size,
       ignored = ignored}
    val msec = elapsed_msec start
  in
    case result of
        Exhausted {complete = entry_complete} =>
          complete := (!complete andalso entry_complete)
      | GaveUp _ => complete := false
      | CexFound {env, genuine} =>
          record_candidate
            {config = config, backend = "exhaustive",
             instance = instance_for card,
             stats = stats_for size card msec,
             counterexamples = counterexamples, discarded = discarded,
             retry = fn go => fn ig => one (card, size) go ig}
            {env = env, genuine = genuine,
             genuine_only = genuine_only, ignored = ignored}
  end
```

**Random** — `remember` is deleted entirely; `draw`'s `CexFound` arm
calls `record_candidate` with a `retry` that re-invokes `draw`:

```sml
fun draw card size genuine_only ignored =
  case #run compiled
    {genuine_only = genuine_only, card = card, size = size,
     ignored = ignored} of
      Exhausted {complete = entry_complete} =>
        complete := (!complete andalso entry_complete)
    | GaveUp _ => complete := false
    | CexFound {env, genuine} =>
        record_candidate
          {config = config, backend = "random",
           instance = instance_for card,
           stats = stats_for size card,
           counterexamples = counterexamples, discarded = discarded,
           retry = fn go => fn ig => draw card size go ig}
          {env = env, genuine = genuine,
           genuine_only = genuine_only, ignored = ignored}
```

`draw` no longer needs the `and remember` mutual recursion — it is a
plain self-recursive `fun` (its own retry closure re-enters it).

## Behaviour-preservation checklist

- **Stats.** `stats` is passed as an already-computed list, so each
  `#run` still gets its own freshly-measured `msec` (exhaustive) and the
  `discarded` count is read at the same point as today (cex built before
  the possible `discarded` increment). Random still omits `msec`.
- **Ordering.** cex record built → certify → (increment/report) → retry,
  identical to both originals.
- **`report_outcome`.** Still fired only on the non-abort, non-genuine
  `Potential` branch, before the retry.
- **`ignored` element shape.** `{env, genuine} : candidate`, unchanged;
  `retry` forces `genuine_only = true` for the `Potential` retries and
  leaves it untouched for the `Discarded` retry — same as today.
- Untouched: substrate selection, `complete` initialisation, the per-entry
  outer loops (`search`/`draws`), and the final
  `Counterexample`/`NoCounterexample`/`Unknown` assembly (including the
  differing `Unknown` strings).

## Step-by-step

1. Add `record_candidate` at top level after `elapsed_msec` (~line 465).
2. Rewrite `exhaustive_run.one`'s `CexFound` arm to call it (delete the
   inline cex-build + certify block, lines ~636–683).
3. In `random_run`, delete `remember` (lines ~753–790) and rewrite
   `draw`'s `CexFound` arm to call `record_candidate`; change `and draw`
   to `fun draw` if it is no longer mutually recursive with anything.
4. Confirm no other references to `remember` remain.

## Testing

The module has a full selftest corpus in `selftest.sml`. From
`src/HolRefute`:

```
Holmake                       # recompiles; catches type errors
Holmake selftest.exe && ./selftest.exe    # runs the corpus
```

Or via the harness with selftests enabled:

```
bin/build -t --seq=tools/sequences/upto-parallel
```

The random backend is seeded (`#seed`, else the shared `session_rng`),
so the exhaustive/random split of the corpus is reproducible. Pay
particular attention to selftests that exercise the `Potential` /
`abort_potential` / `genuine_only` paths and the `discarded` counter,
since those are the branches being consolidated.

## Risk

Low-to-moderate. The change is a mechanical de-duplication with no
intended behaviour change, but it touches soundness-critical control
flow, so it must not be merged without a green selftest run. Keep the
diff to exactly this refactor (do not fold in the stats/`msec`
divergence or other cleanups) so the selftest delta is easy to reason
about.
