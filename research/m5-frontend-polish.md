# M5 front-end/UX research: `find_unused_assms`, `try_refute` polish, documentation, bounded-num patterns

*Date: 2026-07-21.*

*Method: full reads of the stable Isabelle2025-2 snapshots
`.agent-files/source/find_unused_assms.ML` (127 lines) and
`.agent-files/source/try.ML` (101 lines); targeted reads of
`.agent-files/source/quickcheck.ML` (270–345),
`.agent-files/source/exhaustive_generators.ML` (225–480, plus
bounded_forall greps 25–544) and
`.agent-files/source/Quickcheck_Exhaustive.thy` (27–60, 620–699);
the local Isabelle2025-2 installation's
`$HOME/.local/opt/Isabelle2025-2/src/HOL/List.thy` (1365–1372,
8200–8424, 8590–8600) for the bounded-interval code equations (not in
the snapshot set); and, on the HOL4 side, full reads of
`src/HolRefute/Refute.sig` (143 lines) and `Refute.sml` (142 lines),
targeted reads of `Refute_Core.sml` (100–215, 560–910, 905–1100,
1340–1617), `Refute_QC.sml` (100–235, 315–345, 440–490),
`Refute_Gen.sml` (490–568 + greps), `selftest.sml` (8960–9020,
9700–9820), and spot-checked delegation output for the documentation
inventory (`Manual/Description/Holmakefile`, `chapters.txt`,
`libraries.smd`, `HolSmt.smd`, `tools/documentation-directories`
re-verified directly; remaining doc citations from a `very thorough`
Explore pass over `Manual/`, `help/`, `tools/build/`). Baselines:
PLAN.md §1.1 (M1-D3), §2.3, §4 M5 (692–711); PLAN_M1.md decisions
4, 5, 7, 10 (50–93). All line references exact against these copies;
unverifiable claims are marked OPEN.*

## Table of contents

1. [`find_unused_assms`](#1-find_unused_assms)
2. [`try_refute` polish](#2-try_refute-polish)
3. [Documentation: `Refute.smd` chapter + help docs](#3-documentation)
4. [Bounded-num patterns (M1-D3 deferral)](#4-bounded-num-patterns)

---

## 1. `find_unused_assms`

### 1.1 Isabelle algorithm, exact (`find_unused_assms.ML`)

Per-theorem check `check_unused_assms` (37–67):

- Context setup (40–42): `Config.put Quickcheck.abort_potential true`
  + `Config.put Quickcheck.quiet true`. `abort_potential` is the
  quickcheck config declared at `quickcheck.ML:175` (default false);
  `quiet` suppresses all `message`/`verbose_message` output
  (`quickcheck.ML:289–293`). So each probe stops at the first
  (possibly only *potential*) counterexample and prints nothing —
  hence the deliberately hedged output wording "(potentially)
  superfluous".
- `check_single conjecture` (43–47): `try (Quickcheck.test_terms
  ctxt' (true, true) []) [(conjecture, [])]`, decoded as
  - `SOME (SOME _)` — a counterexample was found for the weakened
    statement ⇒ `false` (the dropped assumptions are needed);
  - `SOME NONE` — no counterexample ⇒ `true` (droppable candidate);
  - `NONE` — `test_terms` raised (no active testers, codegen failure,
    non-interactive timeout re-raise) ⇒ `false` (conservative).
  `test_terms` (`quickcheck.ML:295–307`) runs *all* active testers
  through `Par_List.get_some`, wrapped by `limit` (282–287) in
  `Timeout.apply_physical` with `quickcheck_timeout` (default 30.0 s,
  `quickcheck.ML:172`); the `(true, true)` pair is
  `(limit_time, is_interactive)`, so a timeout yields the
  quiet-suppressed message "Quickcheck ran out of time" and `NONE`
  (306) — which `try` sees as `SOME NONE`, i.e. a timeout counts as
  *droppable candidate*, not as failure.
- Which subsets (54–66): **not** all 2^n subsets. `Logic.strip_horn`
  splits the (unvarified, 55) proposition into premises `ts` and
  conclusion `t`; theorems with no premises return `(name, NONE)`
  (56). Otherwise:
  - `singles` (60): each index `i ∈ 0..|ts|−1` whose singleton drop
    passes `check_single` (`mk_conjecture [i]` re-implies the
    remaining premises via `drop_indexes`, 27–28, 59).
  - `multiples` (61–64): a level-wise monotone closure grown *only
    from droppable singles*: `build X Ss` (48–53) extends each
    current set `S` by one element of `singles` not already in it;
    `do_while` (21–25) keeps only extensions that still pass
    `check_single`, iterating until a level is empty, and `cons`es
    every intermediate level. A set containing any non-droppable
    single is never attempted.
  - `maximals` (65): `find_max_subsets` (30–32) filters each level's
    sets to those not subsumed (`subset`) by a set in a later
    (larger) level, then flattens — the result is the antichain of
    maximal simultaneously-droppable index sets.
- Result type: `string * int list list option` — `NONE` = no
  premises; `SOME []` = nothing droppable; `SOME [[0],[1,2]]` =
  "assumption 1, or assumptions 2 and 3 together, are superfluous".

Theory sweep `find_unused_assms` (69–77): `Global_Theory.all_thms_of`
filtered to the given theory base name (17–19), filtered again to
`Long_Name.count name = 2` (74, i.e. plain `Theory.name` entries,
marked `(* FIXME !? *)` upstream), name-sorted (75), and mapped in
parallel over theorems with `Par_List.map` (77).

Reporting `print_unused_assms` (96–117): theory name defaults to the
current theory (98–99); assumptions printed **1-based**, sets joined
with "and", alternatives with "or" (84–92: "`name`: unnecessary
assumption 1 and 3 or 2"); header "Found N theorems with
(potentially) superfluous assumptions:" (107–109) and footer "Checked
M theorems with assumptions (T total) in the theory \"thy\""
(110–112).

Command syntax (121–125): `find_unused_assms` with an optional theory
name (`Scan.option Parse.name`), a diagnostic `Toplevel.keep`.

Cost model: for a theorem with m premises of which s are singly
droppable: m single probes + Σ_levels |candidate sets| probes; worst
case exponential in s but s is typically 0–2, so in practice ≈ m
probes per theorem, each a full multi-tester quickcheck bounded by
the 30 s timeout. `abort_potential` cheapens each probe (first hit
wins). Parallelism at both levels (theorems, and testers within
`test_terms`).

### 1.2 HOL4 design space

Interface (mirroring the three-level Isabelle signature, 7–12):

```
check_unused_assms : config -> string * thm -> string * int list list option
find_unused_assms  : config -> string -> (string * int list list option) list
print_unused_assms : config -> string option -> unit   (* NONE = current_theory() *)
```

- Theory sweep source: `DB.thms : string -> (string * thm) list`
  (`src/postkernel/DB.sig:22`); `DB.theorems`/`DB.definitions`/
  `DB.axioms` (28–30) allow excluding definitions — Isabelle's
  `all_thms_of thy false` includes everything with a name, so
  `DB.thms` is the parity choice. There is no `Long_Name.count`
  analog needed: `DB.thms` already yields flat per-theory names.
- Premise decomposition: HOL4 stored theorems are closed;
  `boolSyntax.strip_forall` then `boolSyntax.strip_imp` on the
  conclusion. Note the existing preprocessing already strips outer
  `∀` and treats frees as test variables (PLAN_M1.md:90–93;
  `Refute_Core.sml:686–688, 871–874`), so the weakened statement can
  be passed with frees, no re-generalisation required. Curried vs
  conjunctive premises: `p ∧ q ⇒ r` is one premise to `strip_imp`
  but two in Isabelle's meta-implication form; `normal_rewrites`
  includes `AND_IMP_INTRO` (`Refute_Core.sml:690–696`) in the
  *currying* direction, so splitting top-level premise conjunctions
  before indexing gives Isabelle-parity granularity (owner decision
  1.d below).
- Probe = `Refute.refute cfg weakened` (`Refute.sig:42`;
  `Refute_Core.sml:1615–1616` wraps `refute_problem`,
  1532–1613). Config: start from the caller's `config`, force
  `upd_abort_potential true` (`Refute.sig:83`; consumed by
  `decisive`, `Refute_Core.sml:1391–1398`, and the QC candidate loop,
  `Refute_QC.sml:228–231`) and `expect = NoExpectation` (else
  `check_expect` raises, `Refute_Core.sml:1525–1530`). The per-call
  `timeout` field (default 30.0, `Refute_Core.sml:200`) already
  matches Isabelle's per-probe budget; `run_backend` applies it via
  `Timeout.apply` (1437–1443).
- Quiet: today the only mechanism is the global trace ref
  (`Feedback.register_trace ("Refute", trace, 4)`,
  `Refute_Core.sml:919–926`; levels documented PLAN_M1.md:59–63,
  level 0 = "results returned, not printed"). A sweep must
  save/restore it around every probe (including the mid-search
  potential-counterexample print, `Refute_QC.sml:233–234`). This is
  exactly the per-call quiet gap of §2.4 — implement that first and
  `find_unused_assms` gets quiet for free.
- Outcome mapping: `Counterexample _` ⇒ needed; `NoCounterexample` ⇒
  droppable. `Unknown` is the fork: Isabelle's `SOME NONE` conflates
  "tested clean" and "could not test/timeout" ⇒ droppable. Verbatim
  parity would report non-executable theorems as having all
  assumptions "(potentially) superfluous" — pure noise for theories
  full of non-executable constants. Recommended deviation: `Unknown`
  ⇒ *not* droppable, with the theorem counted separately
  ("skipped: <reason>"); the `Unknown` reasons list
  (`Refute_Core.sml:1594–1602`) is already informative.
- Parallelism: `ParList.get_some/get_first` is already used for
  backends (`Refute_Core.sml:1577–1583`). A sequential `List.map`
  over theorems is the safe first cut; theorem-level `ParList.map`
  is an optimisation whose interaction with the Cv substrate's
  theory snapshot/revert bracket (src/HolRefute/CLAUDE.md, theory
  hygiene) is untested — recommend sequential in M5 (owner decision
  1.c).
- Subset algorithm: port `singles`/`build`/`do_while`/
  `find_max_subsets` literally — it is ~30 lines of pure list code
  with no Isabelle dependencies.

### 1.3 Selftest coverage

Follow the house pattern (`tprint` + `require_msg (check_result f)`,
src/HolRefute/CLAUDE.md testing guidelines; `diemode := Remember`):

- Unit tests on `check_unused_assms` with synthetic theorems (no
  need to save them): e.g. `⊢ ∀x y. x < y ⇒ 0 < y ⇒ 0 < y` (drop 1
  survives ⇒ `SOME [[0]]`), `⊢ ∀n. n < 3 ⇒ n ≤ 3` (dropping the
  bound admits a counterexample at the default `num` instance ⇒
  `SOME []`), a premise-free theorem ⇒ `NONE`, and a pair-drop case
  pinning the `multiples`/`find_max_subsets` antichain (e.g. two
  independently redundant premises ⇒ `SOME [[0,1]]`, not
  `[[0],[1]]`).
- One sweep test against the selftest's own scratch theory
  (`DB.thms (current_theory())` after `save_thm` of 2–3 fixtures),
  asserting the exact result alist. Gate the sweep at
  `selftest_level >= 2` if it exceeds ~seconds; the unit probes are
  cheap (bool/small-num goals) and stay ungated.
- A quiet test: assert the sweep produces no `Feedback.HOL_MESG`
  output (the existing trace-capture precedent at
  `selftest.sml:10133` — "QC backends excluded: not executable"
  output check — shows the harness can assert on emitted messages).

### 1.4 Open questions / owner decisions

- **1.a Unknown mapping**: Isabelle parity (Unknown ⇒ droppable
  candidate) vs the recommended not-droppable + skipped-count
  deviation. Recommendation: deviate; parity output is misleading
  under HolRefute's much stricter executability gate.
- **1.b Probe backend set**: full registry (kodkod probes at 30 s
  each make sweeps very slow when configured) vs QC-only
  (`upd_backends (SOME ["exhaustive", "random"])`, the
  `Refute.quickcheck` selection, `Refute.sml:42–44`). Recommendation:
  QC-only by default (that is what Isabelle's Quickcheck-based tool
  is), full set opt-in via the passed config.
- **1.c Theorem-level parallelism**: sequential (recommended for M5,
  Cv-bracket safety) vs `ParList.map`.
- **1.d Premise granularity**: split top-level `∧` in premises
  before indexing (Isabelle-parity granularity) or index HOL4
  implications as written. Recommendation: as written (indexes then
  match what the user sees in the theorem), document the difference.
- **1.e Naming/location**: new `Refute_Unused.sml` module re-exported
  through `Refute` vs directly in `Refute.sml`. Recommendation:
  separate module, facade re-export (matches the thin-facade rule,
  src/HolRefute/CLAUDE.md architecture).

---

## 2. `try_refute` polish

### 2.1 Isabelle `try.ML` protocol, verified

- Tool record `{name, weight, auto_option, body}` with
  `body : bool -> Proof.state -> bool * (string * string list)`
  (12, 28–29); the `bool` argument is *auto mode*. Registry is an
  `Ord_List` ordered by `(weight, name)` (31–32, 34–43).
- `try_tools` (48–62): prints "Trying \"a\" and \"b\"..." (53–56),
  `Par_List.get_some` over the weight-ordered tools calling
  `body false`; success is `SOME (true, (outcome_code, _))`, result
  is `SOME (name, outcome_code)`; prints "Tried in vain" on `NONE`
  (62). The command is a `Toplevel.keep_proof` (64–67).
- Quiet/silent: there is no quiet flag in `try_tools` itself — the
  *auto* print-function path (72–94) makes the context invisible
  (`Context_Position.set_visible false`, 85), runs `body true` under
  `auto_time_limit` (86–90), and routes the tool's returned message
  list through `Output.information` (90); priority is `~weight`
  (78). I.e. quietness is each tool's obligation, signalled by the
  auto flag, and the result protocol is the returned
  `(success, (outcome_code, messages))` — never parsed printed text.
- PLAN.md §2.3 (272–278) adopts this minus PIDE: weights
  solve_direct 10 / quickcheck 20 / nitpick 50.

### 2.2 Current HolRefute front-end state

- **`try_refute` does not exist.** `Refute.sig` exports exactly
  `refute`, `refute_def`, `refute_goal`, `refute_top`, `quickcheck`,
  `nitpick`, `REFUTE_TAC` (`Refute.sig:42–48`); nothing else in the
  tree references `try_refute` (grep).
- Printing: every entry point funnels through
  `refute_problem`, whose `finish` calls `report_outcome` =
  `Private.say 1 (format_outcome cfg result)`
  (`Refute_Core.sml:1376–1377, 1532–1535`); `say` is gated on the
  global trace ref `"Refute"` (919–926). Additional print sites: the
  mid-search potential-counterexample report inside the QC candidate
  loop (`Refute_QC.sml:233–234`, "…continuing search for a genuine
  counterexample", wording at `Refute_Core.sml:1340–1342`), excluded-
  backend reasons at level 2 (`Refute_Core.sml:1555–1557`), plan
  dumps at level 3 (`Refute_QC.sml:339–344`). So a *global* quiet
  mode exists (`Feedback.set_trace "Refute" 0`), but no per-call one.
- `REFUTE_TAC` (`Refute.sml:50–56`): raises
  `HOL_ERR {origin_structure="Refute", origin_function="REFUTE_TAC"}`
  carrying `format_outcome` text when a counterexample is found;
  `ALL_TAC` otherwise (including `Unknown`). `refute_top` reads the
  goalstack (`Refute.sml:39–40`).
- Weights in the registry: `backend` record field `weight : int`
  (`Refute_Core.sml:132–138`). Used in exactly two places:
  (i) registry insertion order — `backend_before` orders by weight
  then name (1055–1059, `insert_backend` 1061–1064), which fixes the
  order jobs are launched (and, under `sequential = true`,
  `ParList.get_first` evaluation order, 1577–1583);
  (ii) tie-breaking equally-ranked counterexamples from different
  backends after a non-decisive run — `best_counterexample_result`
  prefers lower weight at equal certainty rank (1400–1420, the
  comparison at 1409–1412). Values: exhaustive 20
  (`Refute_QC.sml:467–468`), random 30 (475–476), kodkod 50
  (`Refute_ModelFinder.sml:948`) — the try.ML parity ladder
  (PLAN_M1.md:64–66). So weights are already try-shaped; nothing
  needs to change in the registry for M5.

### 2.3 Structured results already available

`outcome` is fully structured (`Refute.sig:7–25`): each
counterexample carries `backend`, `substrate`, `certainty`,
`bindings`, `evals`, `cert : thm option`, `scope`, `model`, `stats`.
What is *not* structured: which backend produced a
`NoCounterexample`/`Unknown` verdict (reasons are prefixed with the
backend name as strings, `Refute_Core.sml:1453–1463`), and there is
no `(name, outcome)` pair at the top like `try_tools` returns.

### 2.4 Concrete gaps for external meta-tools

A holyhammer-style caller (`Refute` invoked programmatically inside
another tool's time slice) needs, in order of pain:

1. **Per-call quiet.** Printing is controlled only by the global
   trace ref (`Refute_Core.sml:919–926`); a meta-tool must
   save/mutate/restore `Feedback` trace state, which is not
   exception-safe by default and races if the host is threaded.
   Fix: a `quiet : bool` (or `verbosity : int`) field in `config`,
   consulted by `Private.say` alongside the trace (trace retained
   for interactive debug levels 2–4). All four print sites in §2.2
   are already funneled through `say`, so the change is one
   predicate.
2. **Whole-call time budget.** `#timeout` is applied *per backend
   run* (`run_backend`, `Refute_Core.sml:1437–1443`). Under the
   default parallel `get_some` (1582) wall clock ≈ timeout, but with
   `sequential = true` (needed for determinism, below) the worst
   case is `timeout × #backends`, and QC-internal schedule loops
   plus certification are inside each budget. A meta-tool wants
   `try_refute` to guarantee an overall deadline (one outer
   `Timeout.apply` returning `Unknown ["refute timed out"]`).
3. **Determinism.** With `seed = NONE` the random backend draws from
   the mutating `session_seed` (`Refute_QC.sml:320–329`), and the
   parallel `get_some` winner depends on scheduling when two
   backends both find decisive results. A meta-tool profile must set
   `seed = SOME k` and `sequential = true`; `try_refute` should do
   this by default (Isabelle's `try` accepts nondeterminism; a
   premise-selection-style consumer must not).
4. **Result protocol.** Return `(string * outcome) option`-shaped
   data (winning tool name + structured outcome), not text; text
   stays available via `format_outcome` (`Refute_Core.sml:1356–1374`
   — note it appends `#tag cfg`, 1373, which selftest uses; keep).
   Since each `counterexample` already names its backend, the
   minimal version is `try_refute : config -> goal ->
   outcome` with the convention that callers read
   `#backend (hd cexs)`; the explicit pair is friendlier.
5. **No-throw contract.** `refute_problem` already converts internal
   exceptions to `Unknown` (`Refute_Core.sml:1605–1610`) and
   `Interrupt` passes through (1609) — correct. The only remaining
   throw is `check_expect` (1525–1530), inert at the default
   `NoExpectation`; `try_refute` should force `expect =
   NoExpectation` so a caller-supplied config cannot arm it.
6. **Cheap-first ordering is already right** (weights §2.2); no
   `auto_option`/background analog is needed — PLAN.md §2.3 excludes
   the PIDE async part explicitly (278).

Proposed M5 surface (for the plan, not decided here):

```
val try_refute : config -> goal -> (string * outcome) option
(* quiet, sequential, seeded, expect=NoExpectation, whole-call
   Timeout; SOME (backend, Counterexample …) iff a cex was found *)
```

### 2.5 Open questions / owner decisions

- **2.a Quiet representation**: `quiet : bool` config field
  (recommended; composes with `find_unused_assms` and doc examples)
  vs a scoped `with_trace 0` combinator only.
- **2.b `try_refute` result**: `(string * outcome) option` (try.ML
  parity, recommended) vs bare `outcome`.
- **2.c Defaults**: should `try_refute` force
  `sequential/seed/expect` (recommended) or honor the passed config
  verbatim with documentation?
- **2.d Whole-call timeout semantics**: outer `Timeout.apply` around
  `refute_problem` (recommended, simple) vs deadline threading into
  backends (Nitpick-style `Time.time` deadline — larger change,
  m4-driver.md covers the Isabelle precedent).

---

## 3. Documentation

Findings below were produced by a delegated inventory pass;
load-bearing citations re-verified directly are marked ✓.

### 3.1 The `.smd` chapter pipeline

- `Manual/Description/` holds 18 chapter/sub-file `.smd` sources
  (incl. `HolSat.smd`, `HolQbf.smd`, `HolSmt.smd`) plus build config
  and hand-written LaTeX front matter; `holCheck.tex` is the one
  legacy raw-`.tex` chapter.
- `.smd` = markdown + polyscripter `>>` executed-REPL directives +
  raw `{=latex}` blocks. Two consumers: PDF path `.smd → .md`
  (polyscripter, `Manual/Description/Holmakefile:30` `PS_NOUMAP`,
  pattern rule `%.md: %.smd` at 178–179 ✓) `→ .tex` (pandoc with
  `--top-level-division=chapter`, `PANDOC_MD` at 37, rule 181–182 ✓)
  `→ description.pdf`; and the mdbook/HTML path (`mdbook` target at
  90–92 ✓, post-build `smdpp check-html/check-refs/check-links`
  gates in that recipe).
- **Auto-discovery**: `SMDS = $(wildcard *.smd)`
  (`Manual/Description/Holmakefile:48` ✓) — adding a file needs no
  Holmakefile stanza for pickup.
- **Chapter wiring** (two places, both required):
  - `Manual/Description/chapters.txt` ✓ — un-indented lines are
    chapters, indented lines nested sub-files; the `libraries` block
    currently nests `simplifier`, `PatternMatchesLib`, `HolSat`,
    `HolQbf`, `HolSmt`, `QuantHeuristics`, `enumfset`. Feeds both
    `chapters-include.tex` (rule 141–142 ✓; included from
    `description.tex:159` ✓) and the mdbook `SUMMARY.md` (rule
    137–139 ✓).
  - The parent's `\input`: nested sub-files are pulled into the PDF
    by the parent `.smd`'s raw block — `libraries.smd:2773`
    `\input{HolSat}`, `:2777` `\input{HolQbf}`, `:2781`
    `\input{HolSmt}` ✓ (each inside a ```{=latex} fence).
- **Sub-file conventions** (HolSat.smd): starts at H2
  (`## The `HolSat` Library`, line 1 — H2 → `\section` under the
  parent chapter; top-level chapters start with H1 → `\chapter`,
  per the chapters.txt header comment ✓); `###` subsections; raw
  LaTeX `\label`/`\ref` and `\index{...|(}`/`\index{...|)}` range
  entries inline; executed ```repl fences with `>>`/`>>_`/`>>__`
  directives (evaluate-and-show / hide-output / hide-all).
- **Solver-gated precedent**: `HolSmt.smd` does *not* execute its
  examples — its sessions are non-executed
  ```{=latex} \begin{session}\begin{verbatim} transcripts
  (`HolSmt.smd:135–160` ✓), because Z3 may be absent at manual-build
  time. HolSat (bundled minisat) uses live ```repl blocks.
- Per-chapter theory-build deps are recipe-less extra prerequisites,
  e.g. `HolSat.md: zchaff.cnf` (`Holmakefile:211` ✓) and `$(dprot
  …Theory.uo)` lines for chapters whose repl blocks load theories
  (the stanza above 211 ends with a `cv_stdTheory.uo` dep ✓).

### 3.2 Help-doc entries

- "Help doc entries" = per-identifier files in **`help/Docfiles/`**,
  the single documentation directory
  (`tools/documentation-directories` contains exactly the line
  `help/Docfiles` ✓). Current canonical format is **`.smd`** (1580
  files), named `Structure.entry.smd`
  (`help/Docfiles/HolSatLib.SAT_PROVE.smd` exists ✓); the legacy
  `\DOC…\ENDDOC` `.doc` format (`help/src-sml/ParseDoc.sml:58–86`)
  survives only in orphaned `src/res_quan/help`, `src/string/help`
  and is not consumed by the current build. No library ships docs
  in-tree: `src/HolSmt`, `src/holyhammer`, `src/HolSat` have none —
  entries go directly into `help/Docfiles/`.
- Entry shape (`help/Docfiles/Abbrev.conv.smd` pattern): optional
  `>>__` priming line; H2 `` ## `name` ``; a ```hol4 fenced
  signature block; `----` separator; prose sections; `### See also`
  with `[`Structure.entry`](#Structure.entry)` links. YAML
  front-matter `aliases:`/`canonical:` stubs must satisfy
  `AliasGen.exe --check` (enforced at
  `tools/build/buildutils.sml:1095–1097`).
- Build: `help/src-sml/process_docfiles.sml` scans `*.smd`
  (`find_smd_bases`, 60–73), polyscripts each entry (parse errors
  **abort the build**, 141–143; `>>` directives execute real ML,
  `buildutils.sml:401`), pandoc-renders to per-entry `.txt` for the
  in-session `help` command and into the Reference manual
  (`Manual/Reference/Holmakefile:37–38, 45–51`; wildcard prereq at
  46 picks new entries up automatically).
- Doc gates in the build: polyscripter parse gate (above); AliasGen
  check; mdbook `smdpp check-html`/`check-refs` hard gates
  (`Manual/Reference/Holmakefile:75–77`; `check-links` is `|| true`
  there). There is no separate selftest for docs.

### 3.3 Exact stanza list for the Refute chapter + help docs

1. `Manual/Description/Refute.smd` — new sub-file, starts with a
   single H2 (`## The HolRefute library` or similar), `\label` +
   `\index{HolRefute|(} … |)}` per HolSat conventions. Given
   HolRefute is Poly/ML-only, needs the boss-band heap, and its MF
   backend needs Kodkodi, follow the **HolSmt precedent**:
   non-executed `{=latex} session/verbatim` transcripts, no ```repl
   blocks — then no theory-dep stanza and no polyscripter/heap
   constraint (OPEN below if live repl is wanted instead).
2. `Manual/Description/chapters.txt` — add an indented `  Refute`
   line inside the `libraries` block (position choice: after
   `HolSmt`, before `QuantHeuristics`, keeping the
   external-solver libraries adjacent).
3. `Manual/Description/libraries.smd` — add the matching
   ```{=latex} `\input{Refute}` ``` block at the corresponding
   position (cf. `:2781`), plus a short intro sentence in the
   parent's prose if desired.
4. `help/Docfiles/Refute.<entry>.smd` — one per documented export.
   Minimum useful set given `Refute.sig`: `Refute.refute`,
   `Refute.refute_goal`, `Refute.refute_top`, `Refute.quickcheck`,
   `Refute.nitpick`, `Refute.REFUTE_TAC`, `Refute.try_refute` (§2),
   `Refute.the_config`/`Refute.show_config`, and one umbrella entry
   for the `upd_*` config surface rather than 60 stubs (owner
   decision 3.b). Each with `hol4` signature block and cross `### See
   also` links; aliases front-matter for e.g. `REFUTE_TAC`.
5. No Holmakefile edits anywhere (wildcards cover both locations);
   no selftest hooks exist for docs — correctness is enforced by the
   manual build itself (parse gate, AliasGen, smdpp checks), so the
   M5 acceptance command for docs is building
   `Manual/Description` + `Manual/Reference` (mdbook targets), not
   `Holmake` in `src/HolRefute`.

### 3.4 Open questions / owner decisions

- **3.a Executed examples?** Live ```repl blocks would need
  polyscripter to load `Refute` (Poly-only, boss-band heap;
  refuteheap exists but polyscripter's heap selection for
  Description chapters is via the `$(dprot …)` dep + its own
  buildheap — whether it can use `--holstate=refuteheap` is
  unverified: OPEN). Recommendation: HolSmt-style static
  transcripts for M5; revisit if the manual build's heap story
  allows more.
- **3.b Help-doc granularity**: umbrella `Refute.config` entry vs
  per-`upd_*` entries. Recommendation: umbrella + individual entries
  only for the 7 public entry points and the 8 `register_*`
  functions.
- **3.c Chapter position**: nested under `libraries` (recommended;
  matches HolSat/HolSmt) vs a top-level chapter (holCheck-style
  weight seems unwarranted).

---

## 4. Bounded-num patterns

### 4.1 Current embedded-quantifier handling, exact

- `normalize` (`Refute_Core.sml:698–701`) rewrites with
  `normal_rewrites` (690–696: `NOT_EXISTS/NOT_FORALL`,
  `AND_IMP_INTRO`, `FUN_EQ_THM`, `PULL_EXISTS/PULL_FORALL`
  conjuncts) — an unproved-result rewriting step whose output is the
  tested `goal`; soundness of *Genuine* verdicts is nevertheless
  anchored to the untouched term because certification re-evaluates
  `#original` (`Refute_QC.sml:221–223` passes `#original instance`;
  `Refute_Cert.sml:62–64`).
- `expand_quantifiers` (`Refute_Core.sml:703–748`): bottom-up walk;
  `∀x:τ. b` / `∃x:τ. b` become explicit conjunction/disjunction of
  `b[v/x]` over `Refute_Gen.enumerate τ = SOME values` (711–717,
  724–730); `NONE` keeps the binder.
- The recognizer `Refute_Gen.enumerate` (`Refute_Gen.sml:497–567`):
  cached per type; `SOME` iff `cardinality ty = SOME _` (558–560),
  which requires total cardinality ≤ `enum_cap = 256`
  (`Refute_Gen.sml:6`, 440–470; PLAN_M1.md:74–79). `GenNum Num` and
  `GenNum Int` are `NONE` unconditionally (547–548) — **num is never
  enumerable**, hence M1-D3's deferral.
- The gate `has_unexpanded_binder` (`Refute_Core.sml:750–769`): true
  for any remaining `∀`/`∃`/`select` (751–753) — and, note, for
  **any λ whose bound variable has a non-enumerable type** (754–761:
  `not (isSome (enumerate τ)) orelse …`). `preprocess_forms` then
  sets `qc_gate = SOME ["not executable: unexpanded binder"]`
  (877–885); `refute_problem` excludes `ExecutableGoal` backends
  (`requires` check 1497–1500, filtering 1542–1554) and, if nothing
  remains, returns `Unknown excluded_reasons` (1559–1560). Both QC
  backends are `requires = ExecutableGoal`
  (`Refute_QC.sml:470, 478`); kodkod is `AnyGoal` and unaffected.
- Regression anchors: `selftest.sml:9738–9750` (`q (!n:num. n = 0)`
  ⇒ exactly `Unknown ["not executable: unexpanded binder"]`),
  9790–9811 (reason merging with an AnyGoal backend), 10133 (trace
  output form).

### 4.2 What Isabelle actually does

Two separate mechanisms, neither of which is a Quickcheck-side
premise recognizer:

1. **`bounded_forall` is not bounded-num.** It is a type class
   `bounded_forall :: ('a ⇒ bool) ⇒ natural ⇒ bool`
   (`Quickcheck_Exhaustive.thy:633–634`) with instances derived for
   datatypes by the `quickcheck_bounded_forall` plugin
   (`exhaustive_generators.ML:539–544`, equations 129–132, template
   213–216). It is used only when the `quickcheck_bounded_forall`
   config (declared :45, dispatched :473) is set, to compile a
   *validator*: `mk_validator_expr` (413–428) closes **every free
   variable** with `bounded_forall … depth` instead of `exhaustive`
   search, and `mk_bounded_forall_generator_expr` (430–441) wraps it
   to return dummy terms (no witness values). I.e. it is a
   depth-bounded universal *checking mode* (used for batch
   validation), not a treatment of `n < k ⇒ P n` premises.
2. **Bounded numeric quantifiers execute via the code generator's
   `[code_unfold]` preprocessing**, so Quickcheck (whose testers
   compile goals through `Code_Runtime`,
   `exhaustive_generators.ML:476–479`) inherits them for free.
   Verified in the Isabelle2025-2 installation's
   `src/HOL/List.thy`: `forall_less_iff [code_unfold]`
   `(∀n<b. P n) ⟷ (∀n∈{..<b}. P n)` (8242), with `≤`,`>`,`≥` and
   `∃` variants (8234–8265, in `context preorder`); the `interval`
   class (8268) supplies an executable enumerator `interval a b`
   (definition 8295, recursive code equation 8306) with
   `{a..<b} = … set (interval …)` `[code]` (8338),
   `all_interval` + `all_interval_code [code]` (8351, 8354) and
   `forall_atLeastAtMost_iff [code_unfold]`
   `(∀n∈{a..b}. P n) ⟷ all_interval P a b` (8358), `∃` dual (8362);
   instances `nat :: interval_bot` (8421), `int :: interval` (8424).
   Explicit-list membership goes through `Ball_set [code]`
   `Ball (set xs) P ⟷ list_all P xs` (8593) / `Bex_set` (8597).
3. **Smart quantifiers do not special-case bounds.**
   `mk_smart_test_term'` (`exhaustive_generators.ML:260–315`)
   special-cases only *equality* premises (`optimise_equality`,
   263–311); every other premise, including `n < k`, becomes a guard
   `if ¬assm then None else …` after generating the premise's
   variables (297–301). Top-level `nat` frees enumerate `0..depth`
   via `exhaustive_natural'` (`Quickcheck_Exhaustive.thy:47–60`) —
   size-bounded, not premise-bounded.

Conclusion: Isabelle's parity point for M5 is the **equivalence-
rewrite** approach (mechanism 2), performed by a trusted rewriting
pass with proved lemmas — not a new generator class.

### 4.3 Design space for HOL4

**Where it belongs.** The same place as the existing finite-type
expansion: the `normalize`/`expand_quantifiers` preprocessing in
`Refute_Core.preprocess_forms` (`Refute_Core.sml:872–874`), i.e.
before plan compilation. This keeps all three substrates and the
candidate stream untouched (no lockstep obligation from
src/HolRefute/CLAUDE.md's determinism rule: generation is
unaffected; only the tested term changes), and Genuine soundness is
untouched because certification targets `#original` (§4.1). Two
compiler strategies:

- **(a) Static expansion** (extend `expand_quantifiers`): recognize
  `∀n. n < e ⇒ P`, evaluate `e` (must be *closed*:
  `Term.free_vars e = []`, and reduced by `computeLib.EVAL_CONV` to
  a numeral, `numSyntax.dest_numeral`), and expand to
  `P[0] ∧ … ∧ P[k−1]`, capped at `enum_cap`-style size (reuse 256,
  PLAN_M1.md:74–79; beyond the cap keep the binder). Purely
  syntactic, zero new executable machinery — but cannot handle the
  most common HOL4 idiom, variable-dependent bounds.
- **(b) Executable rewrite** (Isabelle mechanism-2 parity): rewrite
  to list combinators evaluable by all substrates, e.g.
  `(∀n. n < e ⇒ P n) = EVERY P (COUNT_LIST e)` and the `∃`/`∧`
  dual, where `e` may mention *outer* variables (including generated
  test variables) — `EVAL` computes the bound per candidate. HOL4
  already has the building blocks: `COUNT_LIST` with
  `MEM_COUNT_LIST` (`src/list/src/rich_listScript.sml:3579`),
  `COUNT_LIST_COUNT` (`set`/`count` bridge, 3593) and
  `COUNT_LIST_compute` (`[compute]` equation, 4641). The rewrite
  lemmas (`∀/∃ × < / ≤ / IN count / MEM`) are one-line proofs from
  `EVERY_MEM`/`EXISTS_MEM` + `MEM_COUNT_LIST`; stating them as
  equalities lets them join `normal_rewrites`
  (`Refute_Core.sml:690–696`) or a dedicated
  `Ho_Rewrite.REWRITE_CONV` pass immediately after `normalize`.

Recommended: (b) as the mechanism, with (a)'s closed-bound case
falling out for free (a closed `COUNT_LIST 3` just EVALs); this is
also what makes `∀i. i < LENGTH l ⇒ P (EL i l)` — the dominant
`arithmeticTheory`/`listTheory` goal idiom — testable, which (a)
never can.

**Patterns worth supporting** (recognizers all exist):

| pattern | recognizer | rewrite target |
|---|---|---|
| `∀n. n < e ⇒ P` / `∃n. n < e ∧ P` | `numSyntax.dest_less` (`src/num/theories/numSyntax.sig:79`) | `EVERY/EXISTS P (COUNT_LIST e)` |
| `∀n. n ≤ e ⇒ P` (and `∃` dual) | `numSyntax.dest_leq` (:78) | bound `e+1` |
| `∀n. lo ≤ n ∧ n < hi ⇒ P` | both above | `GENLIST`-shifted / `COUNT_LIST (hi−lo)` with offset |
| `∀n. n IN count e ⇒ P` | `pred_setSyntax.dest_in` (`src/pred_set/src/pred_setSyntax.sig:85`), `dest_count` (:110) | same as `<` |
| `∀x. MEM x l ⇒ P` (and `∃` dual) | `listSyntax.dest_mem` (`src/list/src/listSyntax.sig:104`) | `EVERY/EXISTS P l` (`x` any type; `l` any list term) |

Restricted quantifier sugar (`∀n::count e. P`) parses to the `IN`
form after `RES_FORALL` unfolding — worth a `res_quanTheory.RES_FORALL`
conjunct in the rewrite set (OPEN: confirm the M5 corpus actually
contains restricted-quantifier goals before adding it).

**Soundness conditions.**

- The rewrite is by proved equivalences, so no new trust; the only
  care point is the existing unproved-rewriting precedent: like
  `normalize`, an error in the pass could cause a *spurious
  NoCounterexample/Unknown* (completeness), never a spurious Genuine
  (certification against `#original`). A wrong rewrite could produce
  an uncertifiable candidate ⇒ `Discarded` — the existing safe path
  (`Refute_QC.sml:224–227`).
- For strategy-(b) rewrites no closedness condition is required at
  all — a stuck `EVERY P (COUNT_LIST e)` at test time is the
  existing stuck-`Test`/`Guard` case (PLAN_M1.md:80–86). The
  *executability gate*, however, must still see the result as
  executable, which raises the one real blocker:
- **The λ clause of `has_unexpanded_binder`**
  (`Refute_Core.sml:754–761`) currently marks *any* abstraction over
  a non-enumerable type (so any `λn:num. …`) as non-executable. The
  rewrite `EVERY (λn. P n) (COUNT_LIST e)` therefore stays gated
  unless this clause is relaxed. Options: drop the λ clause (EVAL
  handles β fine — but the clause presumably also guards
  function-valued *free variables* and `select`-encodings: rationale
  not documented anywhere I could find — OPEN); or keep it and beta-
  free the rewrite by only firing when `P` is a first-order body,
  emitting `EVERY (λn. …)` and whitelisting λs that appear as
  arguments of the known combinators `EVERY/EXISTS/GENLIST/MAP/…`.
  This must be settled with the owner — it decides how much of the
  existing conservatism survives (note: today even
  `EXISTS (λn. n > 3) l` with `l : num list` free is gated
  non-executable by this clause; the M5 work naturally fixes that
  class of goals too if the clause is relaxed).
- Expansion caps: strategy-(a) style static blowup only occurs if
  the rewrite is followed by static evaluation; under (b) the cost
  is runtime per candidate, already bounded by the existing
  schedule/timeout machinery (`Refute_QC.sml:174–189`,
  `Refute_Core.sml:1437–1443`). `instance_size_matters`
  (`Refute_Core.sml:851–854`) is unaffected (frees unchanged).

### 4.4 Selftest coverage

- Extend the M1-D3 anchors: `q (∀n:num. n = 0)` must *stay*
  `Unknown` (selftest.sml:9738–9750 unchanged); add
  `(∀n. n < 3 ⇒ n * n < 7)` ⇒ Genuine cex `n = 2` on exhaustive;
  `(∀i. i < LENGTH l ⇒ EL i l ≤ 5)` with `l` free ⇒ cex (dependent
  bound); `∃`/`MEM`/`≤`/`count` variants; a true bounded statement ⇒
  `NoCounterexample` under `ExpectNone` (soundness spot-check per
  PLAN.md §5, 729–730); cross-substrate conformance for one bounded
  goal at level 2 (all three substrates must agree — the rewrite
  happens before substrate dispatch so this is a cheap sanity, not a
  lockstep requirement).
- Preprocessing unit tests via the existing `preprocess` hooks
  (pattern at selftest.sml:9700–9722): assert `qc_gate = NONE` and
  the exact rewritten `#goal` for each supported pattern.

### 4.5 Open questions / owner decisions

- **4.a Mechanism**: equivalence-rewrite to `EVERY/EXISTS` over
  `COUNT_LIST` (recommended, Isabelle mechanism-2 parity, handles
  dependent bounds) vs static numeral expansion only.
- **4.b The `has_unexpanded_binder` λ clause**: relax globally (all
  λ-over-num goals become QC-eligible — bigger behavioral change,
  needs a corpus sweep for new stuck-evaluation noise) vs
  combinator-whitelist (surgical, more code). The clause's original
  rationale is undocumented (OPEN) — needs an owner call before
  touching.
- **4.c Pattern set**: the five-row table above; is `MEM` in scope
  for M5 (it is not "bounded-num" strictly, but identical machinery
  and high corpus value)? Recommended: yes.
- **4.d Interval/offset forms** (`lo ≤ n ∧ n < hi`): include in M5
  or defer (plain `<`/`≤`/`count`/`MEM` cover the corpus bulk)?
- **4.e Lemma home**: new conjuncts in `refuteTheory`
  (`refuteScript.sml`) vs citing `rich_listTheory` directly in
  `normal_rewrites`. Recommendation: prove the exact quantifier-form
  equalities in `refuteScript.sml` (keeps `normal_rewrites`'
  shapes pinned by our own selftests and avoids depending on
  upstream statement forms).
