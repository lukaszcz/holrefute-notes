# Refute M3 — Kodkod core: implementation plan

Detailed plan for milestone M3 of `.agent-files/PLAN.md` §4. Researched
against the Isabelle2025-2 snapshots in `.agent-files/source/` (all of
`kodkod.ML`, `kodkod_sat.ML`, `nitpick_tests.ML`, `nitpick.ML`,
`nitpick_commands.ML`, `nitpick_hol.ML`, `nitpick_util.ML`,
`nitpick_preproc.ML`, `nitpick_scope.ML`, `nitpick_rep.ML`,
`nitpick_nut.ML`, `nitpick_peephole.ML`, `nitpick_kodkod.ML`,
`nitpick_model.ML` read in full), the current HolRefute implementation
at the M2 tip, and this repository's infrastructure. The primary
`file:line` evidence lives in the eight M3 research reports
(`research/m3-*.md`, see `research/INDEX.md`); this plan cites them as
`[report §n]`. Facts marked **[deviation]** intentionally differ from
Isabelle; each names its reason. The plan assumes the M2 working-tree
diff (conformance suites + cv nested-datatype rejection) is committed.

## 0. Prepared offline execution environment (verified 2026-07-17)

M3's external runtime prerequisites are already installed and verified
locally. The implementation agent will have no network access and must
**not download or install anything**. It must use this configuration:

- host: Linux `aarch64`;
- Java executable: `$HOME/.local/bin/java`, a symlink to
  `$HOME/.local/opt/Isabelle2025-2/contrib/jdk-21.0.9/arm64-linux/bin/java`
  (verified OpenJDK `21.0.9`, Zulu `21.46+19-CA`);
- Kodkodi component:
  `$HOME/.local/opt/Isabelle2025-2/contrib/kodkodi-1.5.7`;
- standalone diagnostic launcher: `$HOME/.local/bin/kodkodi` (direct
  JVM launcher; it does not depend on Isabelle's `$ISABELLE_TOOL`);
- persistent shell configuration in `$HOME/.zshenv`:

  ```sh
  export PATH="$HOME/.local/bin:$PATH"
  export HOL4_JAVA_EXECUTABLE="$HOME/.local/bin/java"
  export HOL4_KODKODI="$HOME/.local/opt/Isabelle2025-2/contrib/kodkodi-1.5.7"
  ```

`HOL4_KODKODI_EXEC` is deliberately unset: the M3 tests must exercise
the own-launcher component contract in M3-D7. The standalone `kodkodi`
command is for preflight diagnosis only. The component contains the
four required jars (`antlr-runtime-3.1.1.jar`, `kodkod-1.5.jar`,
`kodkodi-1.5.7.jar`, `sat4j-2.3.jar`). The upstream component's JNI
directories are x86_64-only, but an ARM64 MiniSat 2.2.0 JNI library has
now been built and installed at
`$HOL4_KODKODI/jni/arm64-linux/libminisat.so`. Its complete offline
rebuild tree and provenance are retained at
`$HOME/.local/src/kodkodi-minisat-jni-arm64/` (`build.sh` needs no
network). The installed library's SHA-256 is
`a47187ace77f16442a0b8eea6b57bbb4b7d389eb1be012567d3233fcff008e09`.
`MiniSat_JNI` is therefore configured; `Lingeling_JNI` and
`CryptoMiniSat_JNI` are not configured because their ARM64 libraries
are absent. Generic `smart` keeps the portable SAT4J default, while the
prepared-host JNI tests and MF acceptance run select `MiniSat_JNI`
explicitly.

Preflight verification completed successfully from a fresh shell:
`java -version`, `kodkodi -version` (1.5.7), a SAT solve of the bundled
`examples/weber3.kki`, and a nontrivial UNSAT pigeonhole solve with
`solver: "DefaultSAT4J"`. After the ARM64 JNI installation, Kodkodi was
re-verified with `solver: "MiniSat"` on SAT, nontrivial UNSAT, and
incremental three-solution enumeration; an offline rebuild of the
retained source tree passed SAT and UNSAT again. Before starting
implementation, the agent only needs to rerun `java -version`,
`kodkodi -version`, and
`printenv HOL4_JAVA_EXECUTABLE HOL4_KODKODI`, then execute
`$HOME/.local/src/kodkodi-minisat-jni-arm64/verify.sh` (offline SAT,
UNSAT, and incremental JNI verification). Any failure is a local
environment regression, not permission to use the network.

## 1. Scope

M3 delivers the model-finder (MF) backend core: the complete
HOL → nut → FORL → Kodkodi → model → counterexample pipeline for

- plain datatypes (SUA axioms + acyclicity NFA + datatype symmetry
  breaking), records (flat single-constructor datatypes),
- unary nat/int (tabulated `Suc`/`+`/`*`/`<`/… relations),
- sets and functions (sets are `'a -> bool`; `Func`/`Vect`/`Opt` reps),
- wf-recursive functions (DefnBase equations as definitional axioms),
- skolemization, `eval` terms, model reconstruction with structured
  bindings,
- sound/unsound problem pairs and the full
  genuine / quasi-genuine / potential / none / unknown verdict logic,
- the `Refute_Forl`/`Refute_ForlSat` Kodkod bridge with `HOL4_KODKODI`
  configuration, batching, caching, and JVM-free serializer/parser
  regression tests,

plus the front-end restructure that lets a non-executable-goal backend
participate at all (M3-D1/D2/D6 below).

Out of scope (M4 per PLAN §4, all verified cleanly severable):
monotonicity calculus (`Refute_ModelFinder_Mono`), specialization,
boxing/uncurrying, binary ints (`bits`), inductive-predicate
translation (wf-check/unroll/star), codatatypes/bisimulation,
quotients, `need`/`whack` semantics, incremental multi-model
(`max_potential`/`max_genuine` > 1), typedef support beyond TypeBase.

**Hard invariant (PLAN §0.1)** binds M3 trivially by design: the MF
backend performs **no runtime theory mutation whatsoever** — its
pipeline is pure ML over terms, all Refute-internal term elements are
reserved free variables (M3-D5), and all theory content (`refuteScript`
part 3) is static build-time ancestry. A `theory_tests` regression
still pins this (§13.5).

## 2. Owner decisions for M3 (settled 2026-07-16; D7 refined 2026-07-17)

| # | Decision | Choice |
|---|----------|--------|
| M3-D1 | Orchestration seam | **Per-backend gate**: `Refute_Core.preprocess` keeps only backend-agnostic work (assumption folding, monomorphization over rf types) as the shared pass; the QC-specific artifacts (normalized/quantifier-expanded goal, EVAL-executability verdict with reasons) become per-instance *data*. Each backend declares the form it consumes: QC backends require a positive executability verdict (reason strings unchanged — selftests assert them); MF consumes the pre-normalization `original` goal and ignores the gate. `NotExecutable` no longer short-circuits `refute_problem`; it excludes only the QC backends from the race. Rejected: moving preprocess wholly into QC backends (larger refactor of working code, recreates the gate one level down); an MF-only `run_raw` bypass (two parallel backend interfaces, gate suppression through the back door). |
| M3-D2 | Race verdicts | **Reachable-certainty decisive**: a backend result wins the race iff its best certainty reaches the maximum declared reachable by any selected backend (or `abort_potential` is set, in which case any nonempty counterexample result is decisive). Legacy backend registrations conservatively declare `Genuine`; precise backends may register a configuration- and instance-sensitive ceiling. This degenerates to Genuine-only whenever any selected backend may return Genuine, including an uncertified but genuine MF model. Potential-only results are recorded and merged by certainty and backend weight if no result reaches the ceiling. See `PLAN_M3_RACE.md`. |
| M3-D3 | Preproc scope | **Specialization and boxing/uncurrying deferred to M4** (binarization already M4). Verified safe: `specialize=false`/`box=false` are supported Isabelle configurations — option-gated identity passes; grep-verified zero `FunBox`/`PairBox`/`special_prefix` dependence in nut/rep/kodkod [m3-preproc §4, §9]. The M3 pipeline is exactly Isabelle's under that configuration (§8). The `mf.specialize`/`mf.box` config fields exist from day one; setting the unimplemented value raises a clear "not implemented until M4" error. Cost accepted: function/pair scopes are full products in M3 (slower HO goals, honest `skipped scopes` reporting — never wrong answers). |
| M3-D4 | Scope strategy without mono | **Fundamental-mono shortcut**: port Isabelle's actual decision structure minus one disjunct — user `mono` override *orelse* `is_type_fundamentally_monotonic` (datatypes/records/numbers, TypeBase recognizers only) *orelse* the calculus **stubbed to `false`** (Isabelle's own timeout path, nitpick.ML:363). Only type variables become extra Cartesian scope factors; all choices here are sound (mono never enters the genuineness formula — [m3-scope-rep-nut §3]). Card default stays `1-10`; the `skipped > 0` warning is kept. M4 is purely additive: the calculus module replaces the stub; nothing is reverted, no test re-pinning. Rejected: no-mono-at-all (postpones recognizers M4 needs anyway, 10–1000× more scopes for nothing), all-mono/Auto_Try default (incomplete; overridden by M4). |
| M3-D5 | Non-theory term elements | **Reserved free variables** for both pipeline-fabricated constants (synthesized selectors/discriminators `refute$sel<n>$C`/`refute$is$C`, skolems `refute$sk<k>@<j>$x`, internal numerals) and model display markers (`?` unknown, `…` unrepresented, `_` irrelevant, `a1,a2,…` fake atoms), owned by **one smart-constructor module** (`Refute_ModelFinder_Names`, inside `Refute_ModelFinder_HOL`) porting Nitpick's prefix/`name_sep` discipline verbatim so `is_sel`/`is_skolem_name`/`sel_no_from_name`/`original_name` port 1:1, plus a variant-renaming pass that renames colliding goal variables first. Zero theory footprint; every HOL term utility works; certification interplay is automatic (a marker variable blocks EVAL ⇒ Potential falls out for free — precedent `Refute_Cert.sml:39`). Rejected: static constant families (cannot carry per-constructor identity in the name; markers leak into copy-pasted terms), a wrapper IR (duplicates term utilities across the whole pipeline). |
| M3-D6 | `expect` granularity | **Refine the core `expectation` type**: `ExpectCex` (any certainty) plus new `ExpectGenuine | ExpectQuasiGenuine | ExpectPotential`, checked by `check_expect` against the best counterexample's certainty. One mechanism for all backends; the QC selftests' ad-hoc `cex_is_genuine_certified` predicate becomes declarative; mirrors Nitpick's five-way expect. Rejected: an MF-internal expect string (two vocabularies), direct certainty inspection in tests (loses the declarative corpus style). |
| M3-D7 | Kodkodi invocation contract | **Own launcher + override**: `HOL4_KODKODI` points at a Kodkodi component directory; `Refute_Forl` builds the JVM argv itself — `<java> -cp <antlr-runtime:kodkod-1.5:kodkodi-1.5.7:sat4j-2.3 jars> -Djava.library.path=$HOL4_KODKODI/jni/<platform> isabelle.kodkodi.Kodkodi <args>` — with `<java>` resolved from `HOL4_JAVA_EXECUTABLE`, else `$JAVA_HOME/bin/java`, else `java` on `PATH`. JNI solver gating is **per native artifact**, not per directory: `MiniSat_JNI` requires `libminisat`, `CryptoMiniSat_JNI` requires `libcryptominisat`, and `Lingeling_JNI` requires `liblingeling` with the platform's shared-library suffix under `jni/<platform>`. This intentional tightening is required by §0's ARM64 directory, which contains MiniSat only; directory-only gating would falsely advertise two unusable solvers. Escape hatch `HOL4_KODKODI_EXEC` names a user launcher invoked verbatim. Unix-only (`Unix.execute` for exit codes and child kill); `is_configured()` is lazy, memoized, and never execs at build time; Windows ⇒ not configured (QC unaffected). Rationale: the component's own `bin/kodkodi` requires `$ISABELLE_TOOL` and does not work outside Isabelle [m3-forl-kodkod §7.4]; the standard mirror tarball must work with one env var. Rejected: executable-only contract (relocates the same launch knowledge into per-user wrapper scripts), try-both probing (conflates configuration errors with solver errors). |

## 3. Minor decisions settled by this plan

Grouped by area. Each is a recorded default, not an open question.

### Front end and driver

1. **Timeout budgeting**: the MF driver computes its own absolute
   `deadline = now + timeout − ε` (ε = 1 s, Isabelle's `timeout_bonus`
   inverted) and returns its timeout verdict (`potential` if
   `met_potential > 0`, else `unknown`, nitpick.ML:930–932) *before*
   `Refute_Core`'s `Timeout.apply` fires; the core wrapper stays as
   backstop. Kodkodi receives the remaining time minus the 250 ms JVM
   fudge, exactly as upstream [m3-driver Q1].
2. **Sound/unsound pairs and batching from day one**: the
   two-problems-per-scope discipline (sound first, unsound sibling
   adjacent), the `co_js` UNSAT-sibling pruning, the per-problem
   `delay` (min(200 ms, 2%)), the `problems_equivalent` dedup, and
   `batch_size` default smart (= 50; 1 under `debug`) are all M3 —
   required by the potential-only acceptance criterion and structurally
   cheap [m3-driver Q2]. `max_potential`/`max_genuine` exist but are
   clamped to 1 (values > 1 raise "M4") — the incremental-SAT path is
   degenerate as in upstream.
3. **Subprocess lifecycle**: invocation via `Unix.execute`; on
   `Interrupt`/`Timeout.TIMEOUT` in the driver thread the Kodkodi child
   is killed (`Unix.kill` … SIGTERM, then reaped) in an
   uninterruptible cleanup, so REFUTE_TAC interrupts never orphan JVMs
   [m3-driver Q3, m3-forl-kodkod Q14]. Exit codes: 0/SAT ⇒ `Normal`,
   2 ⇒ `TimedOut`, 130 ⇒ re-raise `Interrupt`, else `Error` — parsed
   from `Posix.Process.fromStatus`.
4. **Verified upstream dead code is simplified, with citations**: the
   potential-model promotion filter (nitpick.ML:718–721, dead because
   `print_and_check_model` always pairs with `NONE`) and the
   `is_some (!checked_problems)` guard (879) are dropped;
   `print_and_check_model`'s *shape* (returning
   `genuine_means_genuine`) is kept [m3-driver Q4]. Comments cite
   `m3-driver.md`.
5. **`falsify` kept** in the mf sub-record, default true, undocumented
   until a `find_model` entry point is wanted — it gates only the
   negation and wording [m3-driver Q6]. Negation (`goal ⇒ F`) is done
   by the MF backend itself from the instance's `original`
   (Refute_Core does not negate; verified [m3-integration-state §10]).
6. **`NoCounterexample` mapping**: MF maps Nitpick's `none` verdict
   (nothing found, `donno = 0`, `skipped = 0` — all scopes checked)
   to `NoCounterexample`; anything weaker is `Unknown` with the
   `excipit`-style scope accounting in the reasons. The formatter
   wording is generalized to "no counterexample found within the
   tested finite bounds" so it covers both QC exhaustion and MF scope
   exhaustion. The existing merge rule (any `NoCounterexample` beats
   `Unknown`s) is kept — both are bounded-exhaustion claims.
7. **Inductive predicates are refused in M3**: a goal mentioning a
   constant in `IndDefLib.rule_induction_map()` (or the coinductive
   registry, empty in M3) makes the MF backend return
   `Unknown ["inductive predicate <c>: unsupported until M4"]` rather
   than silently unfolding the impredicative closure definition into a
   weak encoding. Precision over surprise; QC still covers executable
   such goals.
8. **MF certainty/certification protocol** (realizes PLAN §3.2 with
   [m3-model §10.3]'s certifiability rule):
   - reconstruct bindings; if the goal instance is EVAL-executable and
     every binding value is closed and marker-free (function bases:
     the `_`-marker base is replaced by `ARB` on the certification
     copy — cert-side rewrite, display keeps the marker), attempt
     `Refute_Cert.certify`;
   - `Certified` ⇒ `Genuine` with `cert = SOME thm` (sound or unsound
     problem alike — certification upgrades);
   - certification `Discarded` (EVAL says the instance is *true*) on a
     **sound**-problem model ⇒ a Refute soundness bug: report the model
     as `Potential ["certification refuted the model — please report"]`
     and emit a trace-1 warning; on an unsound-problem model it is the
     expected spurious case ⇒ drop, continue searching (Isabelle
     parity);
   - non-certifiable or non-executable: the Nitpick verdict formula
     decides — sound ∧ `genuine_means_genuine` ⇒ `Genuine` with
     `cert = NONE` (a legitimate M3 outcome; bindings may contain
     markers — TAP 2010 Thm 5.2 soundness is per-instance, not
     per-binding); sound ∧ ¬gmg ⇒ `QuasiGenuine reasons` (reasons =
     the "Try again with …" option hints, nitpick.ML:655–666);
     unsound ⇒ `Potential reasons`.
   - `genuine_means_genuine` in M3 collapses to
     `got_all_mono_user_axioms ∧ no_poly_user_axioms ∧ none_true wfs ∧
     total_consts ≠ SOME true` (finitize/codata conjuncts vacuous)
     [m3-driver §7].
9. **MF stats keys** (all cheap counters): `msec`, `scopes`,
   `scopes_skipped`, `scopes_checked`, `problems`, `batches`,
   `kodkod_calls`, `donno`, `met_potential`; the per-model card
   assignment fills the existing `scope` field of `counterexample`
   [m3-driver §4]. `substrate = "kodkod"`.

### Kodkod bridge (Refute_Forl / Refute_ForlSat)

10. **Temp files**: `kodkodi<pid>_<counter>.{kki,out,err}` (pid +
    session counter — greppable, collision-free) in the system temp
    directory; `overlord = true` keeps them (in the current directory,
    stable names, no serial) and disables the cache — Nitpick's
    semantics, kept as a real config field distinct from trace levels
    [m3-forl-kodkod Q2/Q3]. Invocation keeps write-file-then-`< file`
    (not stdin piping) and keeps the `cd <tempdir>` — load-bearing for
    external SAT solvers' relative `.cnf` paths [Q4, Q13].
11. **stderr**: `2> err` capture with the `first_error` line filter
    verbatim; `Error` outcomes become backend `Unknown
    ["kodkod error: …"]`; warnings print at trace ≥ 2 [Q5].
12. **`is_configured` probe**: lazy, memoized
    (`Synchronized.var : bool option`), checks env var + component
    layout (jars present, a java resolvable per M3-D7) — no exec; a
    deeper live probe only happens on first real use, and its failure
    reasons flow into `Unknown`. Never runs anything at structure load
    or Holmake time (the HolSmt `Z3version` load-time-exec
    anti-pattern is explicitly avoided) [Q7].
13. **`max_threads = 0`** (default) omits `-max-threads` (Kodkodi's own
    default); the selftest pins `max_threads = 1` for determinism
    (nitpick_tests precedent) [Q8].
14. **The single-slot problem cache is kept** (keyed on
    `(max_solutions, problems_equivalent)`, only clean `Normal`
    results cached, disabled by debug/overlord) — a ~25-line straight
    port [Q9].
15. **Deterministic serializer header**: the `//` comment header
    (timestamp) is a parameter of `write_problem`; production supplies
    "generated by HOL4 Refute" + timestamp, golden tests inject a
    constant [Q10].
16. **SAT solver surface**: full `static_list` port. Default `smart` ⇒
    SAT4J (always available — pure Java on the component classpath).
    External-solver env vars keep Isabelle's names (`MINISAT_HOME`,
    `CRYPTOMINISAT_HOME`, …) so existing installations work; JNI
    gating checks each solver's exact shared library under
    `$HOL4_KODKODI/jni/<platform>` per M3-D7 (not merely the directory,
    and not `KODKODI_JAVA_LIBRARY_PATH`) [Q11, Q12]. On the prepared
    ARM64 host this advertises `MiniSat_JNI` only; the JNI regression
    selects it explicitly while `smart` remains the portable default.
17. **Parser**: hand-rolled ~40-line recursive-descent over
    `char list` for the instance grammar (no Scan library exists in
    HOL4 — verified); `signed_string_of_int` is a custom local
    (SML `~` vs Kodkodi `-` is correctness-critical); `Lib.index`'s
    raising behavior wrapped where Isabelle expects `~1`
    [m3-forl-kodkod §7.3].

### Preprocessing and tables

18. **M3 pass list** = Isabelle's pipeline under the supported
    configuration `specialize=false, box=false, binary_ints=false,
    needs=NONE, max_bisim_depth=~1, no raw inductive predicates`
    [m3-preproc §10]: `unfold_defs_in_term` → `close_form` →
    `skolemize_term_and_more` (depth 3; the inductive-pred branch
    609–633 dead by decision 7) → `axioms_for_term` (class/sort,
    quotient, bisim branches deleted) → `do_middle` = identity →
    `do_tail` = destroy_set_Collect → pull-out constrs →
    destroy_pulled_out_constrs → curry_assms →
    destroy_universal_equalities → destroy_existential_equalities →
    simplify_constrs_and_sels → distribute_quantifiers →
    push_quantifiers_inward → close_form, with the frac/FunBox/PairBox
    sub-cases omitted. Axiom-side skolemize depth `~1` replicated
    (source FIXME preserved as comment) [m3-preproc Q2];
    `destroy_constrs` stays a user option with the `strong=false`
    internal path [Q3].
19. **Definitional tables** [m3-nitpick-hol §2, Q3/Q9]: fallback def
    table from `DefnBase` userdefs (STDEQNS — the clean,
    post-termination equations; this is how wf-recursive functions
    enter M3 with **no termination-tactic call at all**) first, raw
    `DB.definitions` only for constants without userdefs;
    `refute_unfold` overrides both; "last wins" precedence kept.
    Simp/psimp tables from `refute_simp`/`refute_psimp` ThmSetData
    sets + userdefs, through `equationalize_term`. Nondefs =
    `DB.axioms` of non-core ancestor theories (rare in HOL4 ⇒ verdict
    flags usually true), poly test = residual type variables. Oracle
    tags ignored; `temp` axioms treated as axioms.
20. **Choice specs in M3**: definitional theorems that raise
    `DefnBase.constants_of_defn`'s `nonstdform` are classified into
    the choice-spec table (semantically exact: HOL4
    `new_specification` = Isabelle's `specification` minus axiom
    status; the close-form round-trip check is dropped — it has no
    HOL4 analog) [m3-nitpick-hol §2.5, Q13]. This is required for
    everyday constants like `pred_set$CHOICE`.
21. **Descriptions**: `is_descr = {min$@, refute$safe_The}`; an
    `Eps_psimp` analog (from `SELECT_AX`) ships in `refuteScript` as a
    `refute_psimp` entry [m3-nitpick-hol Q10]. `?!` unfolds via
    `EXISTS_UNIQUE_DEF`.
22. **Dropped**: `ground_thm_table` and the ground-`If` optimization
    (rebuilding an all-theorems hash per invocation is not worth it;
    revisit on benchmarks) [Q4]; `merge_type_vars`, all mode
    machinery, spy, PIDE plumbing [m3-driver §5]; `pseudo_frees`
    (hardwired `[]` upstream) [m3-scope-rep-nut Q3];
    `unrolled_preds` (verified vestigial) [m3-nitpick-hol §1];
    `min$ind` unsupported; raw typedefs beyond TypeBase unsupported in
    M3 (registration API reserved) [Q5, Q15]; WFREC ersatz deferred
    (userdef-first precedence keeps WFREC out of M3 goals) [Q14].
23. **Const-table keying**: `KNametab` on `{Thy,Name}` (IndDefLib
    precedent); `wf_cache`-style pairs key on the constant instance
    term [Q2]. `simp_table` stays a ref (faithful; only M4 paths
    mutate) [Q11]. Codatatype/quotient/frac/ersatz registries are
    session-level ML refs with the M4-ready record shapes, empty in M3
    except ersatz [Q12; m3-nitpick-hol §5].
24. **Numerals**: direct syntax recognition —
    `numSyntax.dest_numeral` / `intSyntax.int_of_term` produce
    `Cst (Num j)` at the nut layer; `NUMERAL/BIT1/BIT2/ZERO` join the
    built-in list so they are never unfolded (their definitions
    explode to unary) **[deviation** from Isabelle's
    preproc-time constant mangling; same observable behavior, avoids
    fabricating numeral tokens**]** [m3-nitpick-hol §8.2,
    m3-scope-rep-nut Q6]. `literal_case` is β-reduced like `Let`.
25. **Case constants**: `case_names` from `TypeBase.elts` +
    `case_const_of`; the unfold site accounts for HOL4's
    scrutinee-first argument order, with a dedicated conformance test
    (nested and partially-applied cases) [Q6]. Records:
    `optimized_record_get/update` over `TypeBase.fields_of` — flat,
    no "more"-chain recursion [m3-nitpick-hol §4.4].
26. **Sets**: `bool$IN` is built-in (the `Set.member` analog);
    `'a set` *is* `'a -> bool` so all Isabelle `set`-type rerouting
    collapses; `GSPEC` unfolds via `GSPECIFICATION` where applicable,
    else the goal is MF-`Unknown` with a reason; other pred_set
    constants go through the normal definitional path.
    `relation$Id/inv/TC/O` are ordinary constants in M3 (the
    binary-relation Kodkod special cases `Converse`/`Closure`/
    `Composition` are ported but only `Closure` is reachable —
    keyed off `relationTheory` constants in M4)
    [m3-nitpick-hol Q7/Q8, m3-kodkod-translation Q5].

### Scope / rep / nut / kodkod

27. **Facto pair structure kept** (`complete`/`concrete` as
    `bool * bool` with `finitizable_dataTs = []` making both
    components equal in M3) so M4 finitization slots in without type
    changes [m3-scope-rep-nut Q2]. The three upstream FIXMEs
    (`is_concrete` strength, `less_eq ↦ ¬(swap <)`, fun/pair card-row
    repair scanning only `mono_Ts`) are ported bug-for-bug with the
    comments preserved [Q4].
28. **The Triad/three-valued layer is fully in M3** — sound/unsound
    pairs require the polarity machinery, `Op2 Triad`, and all three
    `unsound` switches in `choose_reps_in_nut` (Unknown/Unrep boolean
    polarity flip; positive equality on non-concrete types; the
    omitted unrepified quantifier guard) [m3-scope-rep-nut §8, Q7].
29. **Datatype symmetry breaking**: ported with
    `should_tabulate_suc_for_type = K true` (always tabulate the suc
    relation; table ≤ card², removes the incompatible-orders
    spurious-model trap flagged in kodkod.ML:1616–1618)
    **[deviation**, cited in code; revisit only if profiles show table
    blowup**]**; the `max_squeeze_card = 49` index-encoding trick is
    kept [m3-kodkod-translation Q2/Q3]. `datatype_sym_break = 5`,
    `kodkod_sym_break = 15`, `sharing = 3`, `flatten = false`, `delay`
    all carried unchanged [Q7].
30. **`FINITE` on opt-rep sets is conservative** **[deviation]**:
    where upstream translates `Op1 Finite` at `Neut` as `True` with a
    "sound?" comment (kodkod 785–793), M3 treats `Finite` of an
    opt-rep argument exactly like `Cst Unknown` at bool (three-valued
    unknown; sound problems can never affirm it). Exact-rep arguments
    translate as upstream (`True` is then correct: the represented
    set is the whole set). Costs completeness only; protects the
    Genuine-without-cert verdict [m3-kodkod-translation Q6].
31. **`need` hooks ported with `need_us = []` hard-wired** (stripping
    them from `bound_for_sel_rel` would make M4 reinstatement
    error-prone) [Q1]. The `check_arity`-failure retry with an empty
    offset table is kept [Q4]. The `nat_j0 = int_j0 = main_j0` shared
    trailing-block invariant is preserved (offset table with the
    distinguished-default key) [Q10]. Dead upstream code
    (`to_set_bool_op`/`kk_vect_set_bool_op`) is omitted with a comment
    [Q8].

### Model / reporting

32. **`Refute_ModelFinder_Model.reconstruct` returns structured data**:
    `{bindings, evals, skolems, consts, types, codatatypes_ok}`
    (codatatypes_ok = true in M3); all pretty-printing goes through
    the §3.6 formatter, extended with optional "Types:" / "Skolem
    constants:" / "Constants:" blocks gated by
    `show_types`/`show_skolems`/`show_consts` (all three in M3)
    [m3-model Q2, Q6]. Skolem values are display-only, never in
    `bindings` (certification needs only the outer universals'
    witnesses).
33. **Marker details**: `?` for unknown *and* for `undefined`
    (rep `Any`) — `ARB` would wrongly suggest a determined value; the
    `?` vs `_` distinction stays visible (upstream currently collapses
    both to `_` at print time — information loss we don't replicate);
    `make_map`/option-range polishing dropped in M3 (UPDATE chains are
    readable); printer behavior for a variable literally named `"_"`
    is checked during implementation with `…`→`"..."` ASCII fallback
    [m3-model Q3/Q4/Q5/Q9]. Atom numbering is per-reconstruction
    (Isabelle parity) [Q8].
34. **evals**: faithful def-axiom port (`refute$eval<j>` reserved
    variables equated to the terms; the solver assigns them); when
    certification succeeds, the EVAL-recomputed value replaces the
    model-decoded one (exact), falling back to model decode when EVAL
    is stuck [m3-model Q7, m3-preproc Q6].

## 4. Deliverable file map

```
src/HolRefute/
  refuteScript.sml                 -- + part 3 (M3 subset of PLAN
                                      §3.4): new_constant unknown :
                                      'a, is_unknown, safe_The,
                                      card' ersatz; refute_psimp:
                                      Eps_psimp analog;
                                      refute_unfold/simp: num-case
                                      unfold, one-case unfold,
                                      list_size simp (NOT FunBox/
                                      PairBox/word/bisim — M4)
  Refute_ModelFinder_Util.sml      -- port of nitpick_util.ML:
                                      exceptions (ARG/BAD/TOO_SMALL/
                                      TOO_LARGE/NOT_SUPPORTED/SAME),
                                      polarity, combinatorics,
                                      reasonable_power,
                                      double/triple_lookup
  Refute_Forl.sml                  -- port of kodkod.ML: FORL AST,
                                      .kki serializer, output parser,
                                      Kodkodi launcher (M3-D7),
                                      batching, cache, is_configured
  Refute_ForlSat.sml               -- port of kodkod_sat.ML: solver
                                      table, availability gating,
                                      smart selection
  Refute_ModelFinder_HOL.sml       -- port of nitpick_hol.ML (M3
                                      subset): mf_context record,
                                      Refute_ModelFinder_Names (D5
                                      naming module), recognizers,
                                      tables, ersatz, sel/discr
                                      synthesis, cardinality
                                      arithmetic, registries
  Refute_ModelFinder_Preproc.sml   -- port of nitpick_preproc.ML
                                      (§3.18)
  Refute_ModelFinder_Scope.sml     -- port of nitpick_scope.ML (D4)
  Refute_ModelFinder_Peephole.sml  -- port of nitpick_peephole.ML
                                      (31 smart constructors, name
                                      pool, atom codecs)
  Refute_ModelFinder_Rep.sml       -- port of nitpick_rep.ML
  Refute_ModelFinder_Nut.sml       -- port of nitpick_nut.ML (nut
                                      IR, nut_from_term, choose_reps,
                                      renaming)
  Refute_ModelFinder_Kodkod.sml    -- port of nitpick_kodkod.ML
                                      (bounds, SUA + acyclicity NFA
                                      + sym break, nat/int tables,
                                      to_f/to_r)
  Refute_ModelFinder_Model.sml     -- port of nitpick_model.ML
                                      (structured reconstruction,
                                      markers, atom naming)
  Refute_ModelFinder.sml           -- port of nitpick.ML driver:
                                      scope loop, batch loop,
                                      verdicts, certification
                                      protocol (§3.8), backend
                                      registration {name="kodkod",
                                      weight=50}
  Refute_Core.sml                  -- seam restructure (D1/D2), mf
                                      config sub-record + updaters,
                                      expectation refinement (D6),
                                      formatter extensions
  Refute.sig / Refute.sml          -- mf updaters re-export,
                                      Refute.nitpick preset, MF
                                      load-time registration hook
  selftest.sml                     -- + FORL serializer goldens,
                                      parser transcript tests, MF
                                      unit sections, Kodkodi-gated
                                      MF corpus, QC-vs-MF
                                      differential
  tests/                           -- NEW: golden .kki files +
                                      captured Kodkodi output
                                      transcripts (JVM-free parser
                                      tests)
  theory_tests/                    -- + MF export-cleanliness script
                                      pair
```

Module load order mirrors Nitpick.thy's (dependency DAG): Util →
Forl → ForlSat → then Refute_ModelFinder_{HOL → Preproc → Scope →
Peephole → Rep → Nut → Kodkod → Model} → the Refute_ModelFinder
driver. `Refute_ModelFinder_Util` is new relative to PLAN §3's file
map but *restores* the 1:1 correspondence (PLAN's map omitted
nitpick_util.ML). No Holmakefile module-list changes needed (Holmake
compiles the directory); no new INCLUDES.

## 5. Front-end restructure (Refute_Core)

### 5.1 Preprocess split (M3-D1)

`preprocess` is refactored into:

- **shared pass** (all backends): assumption folding
  (`no_assms`, `original = list_mk_imp (assumptions, goal)`),
  monomorphization (unchanged rf-type instantiation, one instance per
  replacement, `card` = index) applied to `original` and evals;
- **QC pass** (per instance, computed once, carried as data):
  `normalize` + `expand_quantifiers` producing the QC `goal`, and the
  executability verdict
  `qc_gate : unit_ok | NotExecutable of string list` (same checks,
  same reason strings as today).

The instance record becomes

```sml
type instance =
  { original : term,           (* monomorphic, pre-normalization *)
    goal : term,               (* QC form (normalized/expanded)   *)
    qc_gate : string list option,  (* NONE = executable            *)
    evals : term list, card : int, size_matters : bool }
```

and the backend record gains one declaration:

```sml
type backend =
  { name : string, weight : int,
    configured : unit -> bool,
    requires : requirement,          (* ExecutableGoal | AnyGoal *)
    run : config -> instance list -> outcome }
```

`refute_problem` computes instances unconditionally, then filters the
selected backends by `requires` against the gate: QC backends drop out
of the race when `qc_gate = SOME reasons` (reasons logged at trace ≥ 2
and merged into the final `Unknown` if nothing else answers — so a
QC-only configuration reproduces today's messages exactly); MF always
receives the instances and reads `#original`. The QC selftest corpus
must stay green unchanged.

### 5.2 Race semantics (M3-D2)

`decisive` compares the result with the static reachable-certainty ceiling
computed over the selected backend registrations:

```sml
fun decisive cfg ceiling (Counterexample cs) =
      not (null cs) andalso
      (#abort_potential cfg orelse
       (case best_certainty cs of
            SOME certainty =>
              certainty_rank certainty >= certainty_rank ceiling
          | NONE => false))
  | decisive _ _ _ = false
```

Each backend ceiling is a function of the actual config and instance list.
`register_backend` supplies the conservative default `Genuine`;
`register_backend_with_ceiling` permits a tighter declaration without
changing the backend record or breaking existing registrations.  A ceiling
is an upper-bound contract: overestimates only miss a short-circuit, whereas
underestimates can suppress a stronger result.  (`Potential`-only results
are stored in the job ref as today.)  Outcome merging when no decisive
result: if any job holds a counterexample,
report the best list (certainty rank Genuine > QuasiGenuine >
Potential, ties by backend weight); else the existing
NoCounterexample/Unknown rules (§3.6). The QC backends already only
return Potential-bearing outcomes as *final* results (they keep
searching internally), so their observable behavior is unchanged;
the selftest gains cases pinning the new rule (an MF potential must
not interrupt a QC genuine, exercised via a stub backend).

### 5.3 Expectation refinement (M3-D6)

```sml
datatype expectation =
    NoExpectation | ExpectNone | ExpectUnknown
  | ExpectCex                      (* any certainty *)
  | ExpectGenuine | ExpectQuasiGenuine | ExpectPotential
```

`check_expect` compares against the best reported certainty. The QC
corpus migrates `ExpectCex`+`cex_is_genuine_certified` cases to
`ExpectGenuine` (declarative; behavior identical).

## 6. Config: the `mf` sub-record

Added beside `qc`, with the established updater pattern (`map_mf`,
`upd_mf`, per-field `upd_*`, defaults, `show_config`, sig/facade
re-exports, updater-locality selftest extension — the mechanical cost
is known [m3-integration-state §2.2]). Names keep Isabelle vocabulary;
defaults are Isabelle's [m3-driver §3].

M3-live fields: `card : (hol_type option * int list) list` (default
row `1-10`; per-type overrides), `max : (term option * int list) list`
(per-constructor caps; PLAN §3.1 gap closed), `mono`, `wf` (override
alists — override + verdict input only in M3), `sat_solver` ("smart"),
`batch_size` (smart ⇒ 50), `falsify` (true), `user_axioms` (smart),
`destroy_constrs` (true), `total_consts` (smart), `peephole_optim`
(true; PLAN §3.1 gap closed), `datatype_sym_break` (5),
`kodkod_sym_break` (15), `max_potential` (1), `max_genuine` (1),
`atoms`, `format` (fixed default in M3), `show_types` (false),
`show_skolems` (true), `show_consts` (false), `debug` (false),
`overlord` (false), `max_threads` (0), `tac_timeout` (0.5 — reserved,
no consumer until M4).

Reserved M4 fields, present but non-default values raise
`"<field>: not implemented until M4"`: `specialize`, `box`,
`binary_ints`/`bits`, `star_linear_preds`, `iter`, `bisim_depth`,
`finitize`, `whack`, `need`, and `max_potential`/`max_genuine` > 1.
Core-level fields reused (not duplicated): `timeout`, `evals`,
`expect`, `no_assms`, trace. Dropped entirely: `merge_type_vars`,
`spy`, modes.

`Refute.nitpick` preset = `backends := SOME ["kodkod"]` (the missing
PLAN §3.1 twin of `Refute.quickcheck`); `Refute.sml` forces
`Refute_ModelFinder.register_backends ()` at load (the QC precedent).

## 7. Kodkod bridge (Refute_Forl, Refute_ForlSat)

Straight port of the FORL AST (all constructors), serializer
(precedence table, naming schemes, `out_outmost_f` conjunct
splitting), parser (markers, instance grammar, `strip_blanks`,
UNSAT-before-SAT ordering), batching with reindexing and the
trivially-true/false short-circuits, the 250 ms fudge, and the cache —
per [m3-forl-kodkod §§1–5] and minor decisions 10–17. Launch per
M3-D7. `write_problem` streams to the outstream (no Buffer — the
Scala path's in-memory requirement is gone). Facility mapping (fold/
`#>` locals, `Synchronized`, `AList`, `Portable.finally`,
`Systeml.protect`, `Unix.execute`) per the verified table
[m3-forl-kodkod §7].

`Refute_Forl.is_configured` gates the backend's `configured`;
"kodkod not configured" surfaces exactly like HolSmt's Z3 pattern.

## 8. Refute_ModelFinder_HOL, preprocessing, tables

`Refute_ModelFinder_HOL` hosts: the `mf_context` record (hol_ctxt minus
`thy`/`ctxt`/`unrolled_preds` [m3-nitpick-hol §1]); the
`Refute_ModelFinder_Names` fabricated-element module (M3-D5: prefixes,
`name_sep = "$"`, `original_name`, `is_sel`/`sel_no_from_name`/
`is_skolem_name`, the variant-renaming pass, and an invariant check
that no reserved-prefix variable escapes into user-visible theorems);
recognizers and constructor enumeration over TypeBase (+ empty
registries per minor decision 23); sel/discr synthesis
(`discriminate_value`, `select_nth_constr_arg`, `construct_value`,
`constr_expand`, `optimized_case_def`, `optimized_record_get/update`);
built-in and ersatz tables with the verified HOL4 constant mapping
(incl. the full nat/int table and numeral built-ins)
[m3-nitpick-hol §3, §7, §8]; cardinality arithmetic incl. exact
`:'a word`/finite-type cards via `fcpLib`/`wordsSyntax`;
`equational_fun_axioms` per minor decision 19.

`Refute_ModelFinder_Preproc` implements §3.18's pass list, returns
`(nondef_ts, def_ts, got_all_mono_user_axioms, no_poly_user_axioms)`
(binarize dropped from the tuple — always false in M3), with the
skolem-ref protocol kept (name scheme + enclosing-universal list) so
model display and the non-opt skolem rep rule work [m3-preproc §6].

## 9. Scope, rep, nut, translation

Straight ports per [m3-scope-rep-nut] and [m3-kodkod-translation],
with M3-D4's mono partition, minor decisions 27–31, and the M4-only
inventory stubbed exactly as tabulated (word/bit branches, gcd/lcm/
frac, bisim, iterator types dead by construction; `co` always false;
`binarize` flag dropped from signatures where it was pure threading).
The M3 closure proofs in both reports (no M3 path reaches an M4-only
helper, given preprocessing never emits word/rat/real constants and
`Less` only at num/int) are the porting contract — each stub site
cites the report.

Pipeline per scope × unsound ∈ {false, true}: choose_reps (free vars →
non-opt; consts per the total/skolem/set/default rules; deep-datatype
selectors), arity/univ guards with the `TOO_LARGE` recovery ladder,
choose_reps_in_nut (polarity, Triad, the three unsound switches),
rename to FreeRels/BoundRels, `kodkod_formula_from_nut`, bounds
(`bound_for_plain_rel`, `bound_for_sel_rel` with cycle-breaking
bounds for singly-recursive types), SUA + NFA/SCC acyclicity axioms +
sym break, nat/int tabulated bounds, settings, problem assembly.

## 10. Model reconstruction and reporting

Per [m3-model]: `term_for_rep` over all five reps, datatype
reconstruction from discr/sel tuples, `UPDATE`-chain functions
(`combinSyntax.mk_update`), insert-chain sets, unary nat/int atom
decoding; markers per M3-D5/minor decision 33; atom naming with the
`atoms` override; skolem/eval blocks; structured result per minor
decision 32. The formatter prints the MF header with
`substrate = "kodkod"`, the scope line ("card 'a = 3, card num = 4"),
markers, and QuasiGenuine/Potential reasons incl. the "Try again
with …" hints.

## 11. The driver (Refute_ModelFinder)

Faithful port of `pick_them_nits_in_term`'s structure under M3's
degeneracies, per [m3-driver §1.13 pseudocode] and minor decisions
1–9: goal setup (negation per instance from `#original`), table/
mf_context assembly, preprocess, nut conversion + name extraction
(once), mono partition (D4), solver selection, `all_scopes`,
`chunk_list batch_size`, `run_batches`/`run_batch`/
`solve_any_problem` with the sound/unsound pair discipline and
`co_js` pruning, per-model reconstruction + certification protocol
(§3.8), verdict table mapped to
`Counterexample`/`NoCounterexample`/`Unknown` (§3.6), deadline
threading (§3.1), stats (§3.9).

Per-instance iteration: MF runs the monomorphic instances in `card`
order (rf1 first) under the shared deadline, stopping at the first
decisive-per-D2 result; instance-level `card` is reported in `stats`
alongside the MF scope.

## 12. refuteScript.sml part 3

Static additions (all M3-needed, per minor decisions 18–21 and
[m3-nitpick-hol §3.3]): `new_constant`s `unknown : 'a`,
`is_unknown : 'a -> bool` (with `is_unknown unknown = T` char.
theorem if needed by the translation — decide at implementation
against nut's `IsUnknown` semantics), `safe_The : ('a -> bool) -> 'a`;
`card'` ersatz definition; `Eps_psimp` analog into `refute_psimp`;
case-unfold lemmas (`num`, `one`) and `list_size` simp into
`refute_unfold`/`refute_simp`. The `refute` theory ancestry stays
cv-free and unchanged in parents (extend the pinned-ancestry selftest
only if a new ancestor proves necessary — none is expected: all cited
theorems live in existing ancestors).

## 13. Testing

### 13.1 JVM-free unit tests (always run)

- FORL serializer goldens: hand-built problems → `.kki` byte-compare
  against `tests/*.kki` (deterministic header, minor decision 15).
- Parser tests on captured Kodkodi transcripts checked into `tests/`
  (SAT with instance, UNSAT, timeout, error, batch with mixed
  outcomes) — PLAN §5's "parser tests run without a JVM".
- Preproc golden forms on a small corpus (unfold/skolemize/destroy
  output pinned as terms).
- Table-construction zoo: def/simp/psimp/choice-spec classification
  over representative constants (TotalDefn function, primitive
  recursion, `new_specification` constant, case constants, records,
  mutual recursion).
- Rep/scope arithmetic: card/arity/offset computations; scope
  enumeration counts + cost ordering on fixed inputs; card repair
  cases (`card unit = 3` ⇒ 1, unfillable datatype decrements).
- Naming-module invariants: prefix round-trips, variant renaming,
  no-escape check.

### 13.2 Kodkodi-gated tests (`is_configured`, HolSmt skip pattern)

- Prepared-host native preflight: assert that `configured_sat_solvers`
  includes `MiniSat_JNI` but excludes `Lingeling_JNI` and
  `CryptoMiniSat_JNI`; solve SAT and nontrivial UNSAT problems plus a
  three-solution incremental problem with the solver set to
  `MiniSat_JNI`. This pins both file-level gating and actual JNI load.
- nitpick_tests port: the 22 rep-conversion round-trips
  (negate-and-expect-UNSAT batch protocol, `max_threads = 1`)
  [m3-forl-kodkod §6].
- The MF acceptance corpus (expect-driven, level-gated like the QC
  corpus): classic Nitpick demos with `ExpectGenuine` (`hd`/`tl`
  non-theorems, `REVERSE xs = xs`-class list goals, tree properties,
  record goals, set/function goals, wf-recursive function goals,
  unary nat/int arithmetic non-theorems); `ExpectPotential` for
  essentially-existential goals over num (M3 acceptance names this);
  `ExpectNone` for true theorems within small scopes; `ExpectUnknown`
  for refused inputs (inductive predicates §3.7, GSPEC fallback).
- On this prepared host the MF acceptance corpus runs with
  `sat_solver = "MiniSat_JNI"`; a smaller smoke subset repeats with
  `SAT4J` to retain the portable fallback contract.
- Certification: every `ExpectGenuine` case on an executable goal
  must carry `cert = SOME _`; at least one non-executable
  `ExpectGenuine` case pins Genuine-with-`cert = NONE`.

### 13.3 Differential testing (PLAN §5(b))

QC-vs-MF agreement on executable finite-scope goals: both backends
run sequentially on a shared corpus; they must agree on
counterexample existence (bindings may differ). The M2 conformance
driver is the template. Soundness corpus runs on MF too: any MF
counterexample on a true theorem fails the build (and the §3.8
`Discarded`-on-sound telemetry backs this at runtime).

### 13.4 Front-end restructure regressions

The full existing QC selftest must pass unchanged after D1/D2/D6 land
(step 1 below); new cases pin: gate-excluded-QC reason merging,
genuine-decisive racing (stub backends), refined expectations,
`Refute.nitpick` preset, "kodkod not configured" outcome.

### 13.5 Theory hygiene

`theory_tests/` gains an MF pair (script calls `Refute.refute` with
`backends := SOME ["kodkod"]` on a small goal — gated on
`is_configured` — and the checker asserts zero new constants/bindings
in the export). Expected to be trivially green (the MF pipeline is
pure ML); the regression guards against future drift.

## 14. Build and packaging

- No new INCLUDES; no new theory (refuteScript grows in place);
  `refuteheap` unchanged in ancestry (new lemmas ride refuteTheory).
- `tests/` transcripts are plain data files (EXTRA_CLEANS untouched);
  h4pedant-clean from the first commit (transcripts exempt if they
  carry solver-emitted whitespace — verify h4pedant's file coverage
  and, if needed, name them `.txt`/`.kki` outside its glob).
- README gains the Kodkodi section: obtaining `kodkodi-1.5.7`
  (Isabelle components mirror), `HOL4_KODKODI`/`HOL4_JAVA_EXECUTABLE`/
  `HOL4_KODKODI_EXEC` contract (M3-D7), JVM requirement, Unix-only
  note, solver env vars. It also records §0's already-prepared local
  paths for this worktree; installation instructions are for other
  machines only.
- Poly-gating unchanged; non-Poly builds see none of this.

## 15. Implementation order (bisectable, single PR)

The reachable-certainty refinement of step 1 is implemented in the order
recorded in `PLAN_M3_RACE.md` §8.

1. **Front-end restructure** (D1 + D2 + D6, §5) with QC-only
   regression green — the riskiest refactor lands first, alone.
2. **mf config sub-record** (§6) — fields inert, updater-locality
   test extended, `show_config` updated.
3. **Refute_ModelFinder_Util + Refute_Forl + Refute_ForlSat** (§7) with
   serializer goldens, parser transcript tests, `is_configured`,
   and the gated nitpick_tests round-trips — the bridge is proven
   before any translation exists.
4. **refuteScript part 3 + Refute_ModelFinder_HOL** (§8, §12) with the
   table/recognizer/naming unit tests.
5. **Refute_ModelFinder_Preproc** (§3.18) with golden-form tests.
6. **Refute_ModelFinder_Scope + Refute_ModelFinder_Peephole +
   Refute_ModelFinder_Rep + Refute_ModelFinder_Nut** (§9) with
   arithmetic/enumeration unit tests.
7. **Refute_ModelFinder_Kodkod** (§9) — first end-to-end SAT problems via the
   gated harness (hand-driven scope → formula → Kodkodi → tuples).
8. **Refute_ModelFinder_Model** (§10) + certification wiring (§3.8).
9. **Refute_ModelFinder driver + registration + reporting** (§11) —
   `Refute.nitpick` works end to end.
10. **MF corpus + differential + hygiene tests** (§13), README,
    `bin/build -t --seq=tools/sequences/upto-parallel`, h4pedant.

## 16. Acceptance criteria (M3 exit)

- MF refutes the classic Nitpick demo corpus with `ExpectGenuine`
  verdicts (certified whenever executable); correct
  `ExpectPotential`-only behavior on essentially-existential goals
  over num; `ExpectNone` on scope-exhausted true goals — all under
  `HOLSELFTESTLEVEL = 2` with Kodkodi configured, using `MiniSat_JNI`
  on the prepared ARM64 host.
- JVM-free suites (serializer, parser, preproc, tables, scope/rep,
  naming) green without Kodkodi; with Kodkodi absent the MF backend
  reports not-configured and every QC behavior is byte-identical to
  M2.
- QC-vs-MF differential agreement on the shared executable corpus;
  MF soundness corpus clean; every `Genuine` from an executable goal
  carries `cert`.
- Genuine-decisive racing and per-backend gating pinned by selftests;
  no orphaned JVMs after interrupt (smoke test).
- Zero theory footprint from MF runs (`theory_tests` green); no
  oracle tags anywhere.
- `bin/build -t --seq=tools/sequences/upto-parallel` green;
  `tools/h4pedant` clean; non-Poly builds unaffected.

## 17. Risks and mitigations

- **Port volume** (~9 kLOC of Isabelle ML in M3 scope): mitigated by
  the strict 1:1 module map, the per-stage unit tests landing with
  each step (§15), the M3-closure proofs in the research reports as
  porting contracts, and Isabelle's corpus as executable spec.
- **Verdict soundness** (Genuine without cert): guarded four ways —
  the verdict formula ported exactly, the conservative `FINITE`
  deviation (§3.30), the sound-model `Discarded` telemetry (§3.8),
  and the differential + soundness corpora. Certification remains the
  only path to Genuine on executable goals.
- **Front-end refactor regressions**: step 1 lands alone against the
  full M2 selftest; instance/backend record changes are additive.
- **Kodkodi/JVM availability**: all translation-layer tests are
  JVM-free (transcripts/goldens); CI without Java loses only the
  gated corpus. Kodkodi 1.5.7 is frozen upstream — the launcher owns
  a stable layout; `HOL4_KODKODI_EXEC` covers exotic setups.
- **Fabricated-variable collisions**: single naming module with
  variant renaming and an invariant check; the reserved prefix is
  asserted absent from user goals at entry.
- **Scope blowup without mono** (multi-tyvar goals): cost ordering +
  truncation keep the useful region first; the `skipped` warning
  keeps it honest; M4's calculus is the real fix and its slot is
  prepared (D4).
- **Windows**: MF is Unix-only in M3 (D7); `configured = false`
  degrades gracefully. Revisit only on demand.
