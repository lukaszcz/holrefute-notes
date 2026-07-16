# M2 claim verification (empirical)

Every load-bearing claim in `../PLAN_M2.md` that is testable without
implementing M2 was verified by experiment before implementation
start (owner directive 2026-07-16: "We leave no gaps in the plan").
Method: HOL scripts run through `bin/hol` (stdin-redirect, scratchpad
cwd) plus batch-mode Holmake theories; the runs and their adversarial
audit were executed by Opus subagents. Raw scripts/logs live in the
session scratchpad (`m2expA.sml`/`A.log`, `m2expB.sml`/`B.log`,
`throughputV.sml`, `interruptV.sml`, `rc*.sml`, `exp[AB].sml`,
`exportchk/`, `expresidue/`); this report is the durable record.

Environment: HOL4 Trindemossen 2 (stdknl), Poly/ML **5.9.2 Release**
(RTS Arm64-5.9.2), ARM Neoverse-V2 (aarch64, 32 cores, 1 thread/core),
Linux. Worktree `nitpick` at e5d70250a.

Verdict table:

| # | Claim (plan ref) | Verdict |
|---|---|---|
| A1 | `DefnBase.lookup_userdef` yields STDEQNS (§7) | VERIFIED |
| A2 | cv per-goal translation latency small (§9.2, §15) | VERIFIED, measured |
| A3 | `cv_auto_trans` handles list equality (§9.2) | VERIFIED |
| A4 | `cv_eval_raw` keeps `to_τ <cv literal>` form (§9.2) | VERIFIED |
| A5 | curried `cv_computeLib.cv_compute` reuse (§9.2) | VERIFIED |
| A6 | datatype from/to derivation + datatype equality (§9.2) | VERIFIED |
| A7 | LCG cv-translates; HOL stream = SML stream (§6, M2-D4) | VERIFIED |
| A8 | plain-function full revert: zero residue, healthy (§9.3) | VERIFIED |
| A9 | encoder deletion + re-derivation (M2-D3 sharp edge) | **DISPROVEN** → root-caused, fix adopted (§C) |
| A10 | export cleanliness after revert (§11.4) | VERIFIED (batch mode) |
| A11 | `Thm.compute` interruptible under `Timeout.apply` (§11.4) | VERIFIED |
| B1 | PolyML.compiler compile/install/error-capture protocol (§3.6, §8) | VERIFIED |
| B2 | native throughput ≥10⁵ tests/sec (§8) | VERIFIED, 170–210× margin |
| B3 | goal-set-sized compile latency negligible (§8) | VERIFIED, 2 ms warm |
| B4 | interrupts land only at allocation points (§3.7 premise) | **DISPROVEN** — they land at loop back-edges |

## A. cv substrate claims (script `m2expA.sml`)

Prerequisite finding (plan §12): `src/num/theories/cv_compute/
automation` is in **no** build sequence (`tools/sequences/*` has only
`cv_compute` proper, in base-hol), so a standard build never builds
it or links it into `sigobj`. A plain `Holmake -j8` there builds all
24 targets in ~41 s. `load` (tools-poly/poly/poly-init2.ML) resolves
bare names via `findUo` over `loadPath` (default: sigobj only), and
`HFS_NameMunge.HOLtoFS` rewrites `<dir>/foo.ui` to
`<dir>/.hol/objs/foo.ui` for non-sigobj dirs — so pointing `loadPath`
at `.hol/objs` double-munges and fails. Interactive use requires
sigobj links (created by hand for this experiment, mimicking
`bin/build`: `.ui`/`.uo` → `.hol/objs/`, lib `.sig` → source);
HolRefute's `INCLUDES` triggers the on-demand build in the real
deliverable. Session scaffolding: loading `cv_stdTheory` pulls
`ratTheory` (numeral parsing hijack → `numLib.prefer_num()`) and
`integerTheory` (`Num : int->num` shadows `cv$Num` →
`Parse.overload_on` if `cv$Num` is quoted).

- **A1**: `USERDEF: STDEQNS present for find_xs`.
- **A2** latencies (`cv_trans`/`cv_auto_trans`): plain recursive defs
  63–125 ms each (`count_down` 63, `upto` 94, `cons_all` 92,
  `cons_each` 125, `exh_list` 89, `search` 83, `rand_next` 98,
  `rand_below` 78, `draws` 86, `find_xs` 92 ms); datatype-encoder
  derivation (`mirror` over a fresh binary tree type) 304 ms;
  `prop_t` 61 ms. A realistic synthesized loop (~10 defs) ⇒ ~1 s
  one-time translation.
- **A3**: `cv_auto_trans` of `find_xs` (body `if REVERSE l = l …`)
  succeeds — list equality handled by cv_rep automation.
- **A4**: `cv_eval_raw ``search 3``` ⇒
  `⊢ search 3 = to_option (to_list c2n) (Pair (Num 1) …)` — the RHS
  stays a `to_τ` application over a raw cv literal (full decoding is
  `cv_eval`'s job), exactly the split §9.2.4 relies on.
- **A5**: `cv_eqs_for` gave 9 eqs; curried build ≈0 ms; repeated
  calls on `cv_search (Num 3/4)` ≈0 ms each.
- **A6**: `cv_auto_trans mirror` auto-derives `from_m2exp_mtree/
  to_mtree` (304 ms) and `cv_auto_trans (prop_t t = (mirror (mirror
  t) = t))` succeeds — **datatype equality needs no workaround**;
  `cv_eval_raw` on a concrete tree ⇒ `c2b (Num 1)` (T).
- **A7**: all three LCG defs `cv_trans` without obligations;
  `cv_eval ``draws 5 1``` ⇒ `[423; 509; 648; 382; 795]`, bitwise
  equal to the IntInf reference stream (B3 below).
- **A8**: full revert of `refute_cv_junk1` + its cv translation
  (2 consts, 3 bindings) leaves residue `[]`/`[]`; subsequent
  `Define` + `cv_trans` + `cv_eval` all healthy.
- **A9**: see §C.
- **A10**: `export_theory` is a **no-op interactively**
  (`Theory.sml:1130` gates on `!Globals.interactive`) — export claims
  must be tested batch-mode. A Holmake Script exercising the A8
  revert exported a theory with the reverted names entirely absent
  (0 hits in `.sig`/`.sml`/`.dat`) and the kept function present.
- **A11**: `cv_eval` of a 10⁷-step recursion: 0.358 s. `Timeout.apply
  (2 s)` around a ~10¹²-step `cv_eval`: `TIMEOUT` raised at 2.00 s,
  and the session stayed healthy (`cv_eval` fine afterwards).
  **`Thm.compute` is interruptible** — resolves the one assertion
  m2-cv-substrate §6 had flagged unverified; no chunked-evaluation
  fallback needed.

## B. Native substrate claims (script `m2expB.sml` + audit)

- **B1**: quse-string reader loop with `CPOutStream (fn _ => ())` +
  `CPErrorMessageProc` capture: good compile returns true and the
  closure lands in the typed hook ref (`f 41 = 42`); bad input
  returns false with 2 captured error chunks. Caveat: the *first*
  prettyPrint chunk can be blank framing — join all chunks when
  building an `Inapplicable` reason.
- **B2** (adversarially re-verified with fresh runs): exhaustive
  CPS enumeration of `rev (rev l) = l`, alphabet 8, sizes 0–7
  (Σ 8^s = 2,396,745 candidates, count independently checked):
  17.3 / 20.5 / 20.8 M tests/sec over three runs (first un-warmed
  run ~15 % slower). Control property `length (rev l) = length l`:
  ~41 M tests/sec — the property is genuinely evaluated (different
  properties give different rates; `fails=0` printed). ≈180× the
  ≥10⁵ target. Scope caveat: element values are tagged short ints,
  so this evidences list-structure throughput, not bignum cost.
- **B3**: compiling the goal-set-sized generated program through the
  B1 protocol: 0.002 s (warm compiler). Reference LCG stream on
  IntInf, seed 1, `rand_below 1000` ×5: `[423; 509; 648; 382; 795]`.
- **B4**: `Timeout.apply` delivered `TIMEOUT` at 1.00 s (1 s budget)
  and 0.501 s (500 ms budget) in **allocation-free** Word-recursive
  and while-loop spins and an IntInf-recursive spin alike. Mechanism
  confirmed in the Poly/ML 5.9.2 sources: the code generator emits a
  stack-limit check on loop back-edges
  (`Arm64ICodeToArm64Code.ML:448` "Put in stack-check code to allow
  this to be interrupted"; `Arm64CodetreeToICode.ML:3345` for
  `JumpLoop`), and `InterruptCode()` (libpolyml/arm64.cpp) makes the
  timer thread set `stackLimit = top-1` so the next check traps into
  `ProcessAsynchRequests`. So interrupt polling is per-iteration,
  independent of allocation — the plan's compiled-in deadline checks
  are belt-and-braces (portability insurance), not required
  (PLAN_M2 §3.7 revised).

## C. Encoder revert failure: root cause and resolution (M2-D3)

**Failure (A9)**: after `cv_auto_trans` over a fresh datatype,
deleting *all* new constants+bindings (incl. `from_<thy>_<ty>`,
`to_<ty>`) and re-translating a new function over the same datatype
fails: `Theory.gen_save_thm: "cv_<fn>_thm" is out-of-date!`.

**Root cause**: `cv_memLib.register_ThmSetData_list`
(cv_memLib.sml:60-73) registers all four cv sets (`cv_rep`, `cv_pre`,
`cv_inline`, `cv_from_to`) with **`uptodate_delta = K true`**
(line 70), exempting them from the kernel's automatic `DelConstant`
invalidation (`ThmSetData.revise_data`). The stale encoder theorems
survive in-memory (probed: 4 `cv_rep` + 1 `cv_from_to` entries with
`uptodate=false` and deleted-constant names), still match by type at
`cv_typeLib.sml:162/184` (`cv_from_to_thms`/`find_first`) and
`cv_repLib.sml:24` (`match_memory`), so re-translation silently
reuses them and the new theorem depends on deleted constants. The
`compute` set, registered with a genuine check, was observed to
self-heal (`invalidated by DelConstant` kernel warning). The
"uncaught Match" seen alongside was a probe artifact:
`General.exnMessage` itself raises `Match` on cv_repLib's custom
`NeedsTranslation` exception.

**Blast radius (tolerable)**: the failure leaves the theory healthy —
unrelated `Define`/`save_thm`/`cv_trans`/`export_theory` all work;
residue is the half-built function's own artifacts (deletable); but
the datatype stays untranslatable for the session. A `HOL_ERR` guard
turning translation failure into cv-`Inapplicable` fully contains it.

**No flush without a patch**: the sets expose only appending
updaters; `remove` deltas are ignored (`apply_delta` handles only
`ADD`). Re-running `rec_define_from_to` un-wedges translation but
re-creates the encoder constants — full residue-free revert plus
stale-cache reuse is fundamentally impossible (translation needs the
encoders to exist), so the choice is re-derivation vs keeping them.

**Keep-encoders works but is FORBIDDEN**: verified that reverting
only the function layer (keep `from_/to_` consts + `…_def`,
`from_to_<ty>_thm`, `cv_rep_<thy>_<ty>_datatype` bindings) leaves
translation healthy with encoder *reuse*, and batch export leaks
exactly 2 constants + ~6 bindings per datatype. Owner directive
(2026-07-16, absolute): **no Refute-originated definition may ever
enter a user's theory** — this path is not a fallback under any
circumstances; unsafe paths must become cv-`Inapplicable`.

**Adopted resolution (owner decision, M2-D3 amendment)**: full revert
stays, enabled by a **cv_memLib fix** shipped with the M2 PR that
keeps stale theorems out of the sets' *live* lists, so the next call
re-derives encoders freshly (~300 ms/datatype/call). The exact form
was determined empirically in §D.

## D. cv_memLib fix verification (patched builds)

**Round 1 — one-line `uptodate_delta` fix: FALSIFIED.** Replacing
`uptodate_delta = K true` with a genuine
`fn ThmSetData.ADD(_,th) => Theory.uptodate_thm th | _ => true`
compiles, loads, and passes the automation selftests (exit 0,
`theory_tests` OK, cv_eval smoke OK) — but changes nothing at
runtime: after full revert, the second `cv_auto_trans` over the same
datatype fails with the byte-for-byte identical
`"cv_<fn>_thm" is out-of-date!`, no re-derivation, third attempt
identical; the batch translate→revert→re-translate theory does not
even build. Reason: `export_with_ancestry` routes `uptodate_delta`
through `AncestryData.fullmake`/`gen_other_tds`
(src/parse/AncestryData.sml:194-226), where it prunes only the
persistent `.deltas` segment store; the list consumers actually read
(`cv_rep_thms()` etc.) is `AncestryData`'s `global_value_ref`
(:246-248), mutated only by add/merge and never pruned on
`delete_const`. The `compute` set self-heals via a different path
entirely (legacy `ThmSetData.new`/`revise_data`,
src/1/ThmSetData.sml:153-184, whose `DelConstant` hook revises the
data its consumers read).

**Round 2 — lookup-time filtering: VERIFIED (adopted form).**
`register_ThmSetData_list` gains a per-set `uptodate` predicate and
applies it in the returned getter closure, so stale entries stay in
the live global list but become unmatchable and fresh re-derivation
shadows them. Per-set wrinkle: `cv_rep` stores `(term * thm)` pairs
(its `update_fun` is `prepare`), so its predicate is
`Theory.uptodate_thm o snd`; the other three sets use
`Theory.uptodate_thm`. Neither the delete-hook variant nor the
genuine `uptodate_delta` is needed. The exact verified diff
(re-apply during implementation, cv_memLib.sml):

```diff
-fun register_ThmSetData_list tag_name update_fun = let
+fun register_ThmSetData_list tag_name uptodate update_fun = let
   fun update_fun_append th ths = update_fun th @ ths
   fun apply_delta (ThmSetData.ADD(_, th)) xs = update_fun_append th xs
     | apply_delta _                       xs = xs;
@@
                      initial_value = [],
                      apply_delta = apply_delta}
       };
-  in (the_list, fn th => updater (update_fun_append th)) end;
+  (* Filter out entries that reference deleted constants/types: a full
+     revert (delete_const/delete_binding/scrub) leaves stale ADD deltas
+     in the live global list, which export_with_ancestry never prunes.
+     Screening at lookup time makes them unmatchable, so a later
+     translation over the same datatype cleanly re-derives fresh ones. *)
+  fun uptodate_list () = List.filter uptodate (the_list ())
+  in (uptodate_list, fn th => updater (update_fun_append th)) end;
@@
 fun insert_cv_rep th = prepare th;
-val (cv_rep_thms, _) = register_ThmSetData_list "cv_rep" insert_cv_rep;
+val (cv_rep_thms, _) =
+    register_ThmSetData_list "cv_rep" (Theory.uptodate_thm o snd)
+                             insert_cv_rep;
@@
-val (cv_pre_thms, cv_pre_add) = register_ThmSetData_list "cv_pre" insert_cv_pre;
+val (cv_pre_thms, cv_pre_add) =
+    register_ThmSetData_list "cv_pre" Theory.uptodate_thm insert_cv_pre;
@@
 val (cv_inline_thms, cv_inline_add) =
-    register_ThmSetData_list "cv_inline" insert_cv_inline;
+    register_ThmSetData_list "cv_inline" Theory.uptodate_thm
+                             insert_cv_inline;
@@
 val (cv_from_to_thms, cv_from_to_add) =
-    register_ThmSetData_list "cv_from_to" insert_cv_from_to;
+    register_ThmSetData_list "cv_from_to" Theory.uptodate_thm
+                             insert_cv_from_to;
```

Verified with the patch applied and the automation dir rebuilt:

- **Cycle test** (interactive; fresh `mtree5`): after full revert
  the filtered views drop exactly the stale entries (`cv_rep`
  mtree5-mentioning 4→0, `cv_from_to` 4→3) and residue is `[]`/`[]`;
  the second `cv_auto_trans` **re-derives** the encoders
  (`from_..._def` freshly stored, `from_/to_` constants reappear)
  and `cv_eval` computes correct values; a second full revert is
  again residue-free and a third translation succeeds — the
  translate⇄revert cycle is stable, not one-shot.
- **Batch export** (translate → full revert → re-translate → full
  revert → export): builds; the exported `.sig`/`.dat` contain zero
  function-layer or encoder-layer residue — only the user's own
  datatype artifacts; the `cv_rep.deltas`/`cv_from_to.deltas`
  segments in the `.dat` are **empty**.
- **Persistent-delta question**: a no-revert control theory records
  non-empty `cv_rep.deltas`/`cv_from_to.deltas`, while the
  full-revert theory's are empty even with `uptodate_delta = K true`
  — `delete_binding` + `scrub` already prunes the persistent store,
  so the genuine-`uptodate_delta` change is unnecessary for export
  cleanliness.
- **Regressions**: automation `selftest.exe` exit 0 (RoseTree line is
  the deliberate negative test), `theory_tests/` both OK, `cv_eval`
  smoke OK.

The worktree was restored pristine afterwards (patch reverted,
automation rebuilt, `git status` clean); the diff above is the
authoritative copy to re-apply in M2 step 5.
