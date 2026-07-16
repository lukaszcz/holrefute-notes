# Research reports index

Reports produced during the Refute planning session (2026-07-14/15).
These are the raw investigation results behind `../PLAN.md` §2.

| File | Subject | Method |
|---|---|---|
| `nitpick-implementation.md` | Complete Nitpick implementation map: file-by-file modules, end-to-end pipeline, per-HOL-feature handling, scope model, Kodkod interface, full option table, model reconstruction, Nitpick.thy scaffolding | Direct reading of Isabelle2025-2 sources |
| `quickcheck-implementation.md` | Complete Quickcheck implementation map: framework/registry, random/exhaustive/narrowing strategies, smart quantifiers, generator derivation plugins, counterexample presentation, integration, known limitations | Direct reading of Isabelle2025-2 sources |
| `kodkod-try-integration.md` | How Isabelle runs Kodkod (Kodkodi CLI vs Scala path, .kki format, bundled SAT solvers, JVM details), the try/auto-tools framework, relevant NEWS entries 2023–2025 | Direct reading of Isabelle2025-2 sources |
| `hol4-infrastructure.md` | HOL4 assets Refute builds on: computeLib/cv_compute/EmitML, TypeBase/IndDef introspection, HolSat/HolSmt/HolQbf solver patterns, mlibModel, library conventions, coalgebras/fcp/pred_set | Direct reading of this repository |
| `hol4-collisions-and-runtime.md` | refuteLib name collision, PolyML.compiler runtime-compilation idiom, process/timeout facilities, JVM precedent (none), mosml support status | Direct reading of this repository |
| `literature-synthesis.md` | Adversarially verified findings from the published literature (Blanchette, Bulwahn, Torlak & Jackson, Kuncak & Jackson theses/papers) with citations and caveats | deep-research workflow (100 agents, 3-vote verification per claim) |

## M1 planning session (2026-07-15)

Function-level reports behind `../PLAN_M1.md` (owner decisions
M1-D1..D4 recorded in `../PLAN.md` §1.1).

| File | Subject | Method |
|---|---|---|
| `m1-quickcheck-framework.md` | `quickcheck.ML`/`quickcheck_common.ML`/`try.ML`: full option table with defaults, tester registry, goal→test-term flow, finite-type instantiation and the (card,size) `card+size` schedule, genuine/potential retry flow, Match-catching location, reporting, try tooling | Direct reading of `../source/` snapshots |
| `m1-exhaustive-generators.md` | `exhaustive_generators.ML` + `Quickcheck_Exhaustive.thy`: CPS classes/instances (incl. `fun` and `check_all`), datatype derivation with uniform `size−1` threading, complete `mk_smart_test_term'` pseudocode, config flags, function-type-recursion rejection rule | Direct reading of `../source/` snapshots |
| `m1-random-generators.md` | `random_generators.ML` + `Quickcheck_Random.thy` + `abstract_generators.ML`: distributions per type, two-parameter `random_aux` scheme (`beyond`, weights, shortest-path size floor), `random_fun` memoized function generator with in-closure `fun_upd` display, testing loop/seed notes, `quickcheck_generator` semantics | Direct reading of `../source/` snapshots |
| `m1-hol4-infrastructure.md` | API-level verification for M1: Timeout/Standard_Thread/no-race-combinator finding, Random LCG, computeLib introspection caveats, testutils (no `test` fn), EnumType, ThmSetData, traces, HolSmt build precedent, `[poly]`/`ifdef POLY` gating, src/refute case-clash, TypeBase/word/quotient details | Direct reading of this repository |
| `m1-papers-qc-semantics.md` | CPP 2012 / LPAR-18 / PhD 2013 / SEFM 2004: exhaustive/random semantics, the four layers of premise-directed transformation, genuine-vs-spurious treatment, throughput and default-value evidence, paper-vs-source discrepancies (size convention!) | Direct reading of `../papers/` texts |

## M2 planning session (2026-07-16)

Reports behind `../PLAN_M2.md` (owner decisions M2-D1..D5 recorded in
`../PLAN.md` §1.2).

| File | Subject | Method |
|---|---|---|
| `m2-m1-implementation-state.md` | Ground truth of the M1 implementation: plan IR / substrate seam / genspec / config / certification as actually frozen (with line refs), all deviations from PLAN_M1.md, the strategy-substrate conflation, M2 insertion points, performance profile, selftest internals | Full reads of `src/HolRefute/*` + ParList at git tip e5d70250a |
| `m2-isabelle-qc-codegen.md` | Isabelle Quickcheck's compiled-execution path: one-compile-per-goal-set discipline, cookie/put_counterexample protocol, `(unit -> term)` reconstruction thunks, `catch_match` placement + genuine flag, seed threading, parametric cardinality dispatch, batch validators, what depends on the Isabelle code generator vs. what a HOL4 port keeps; snapshot gaps stated explicitly | Direct reading of `../source/` snapshots |
| `m2-hol4-extraction-assets.md` | HOL→SML extraction assets: EmitML architecture + reusable pieces (num is ZERO/BIT1/BIT2, not Arbnum!), ConstMapML as a primitives checklist, the PolyML.compiler idiom (quse_string, global-ref channel; execompile.ML discrepancy flagged), DefnBase/compset introspection with pitfalls, type mappings (Arbnum=IntInf), Thm.compute finding, interrupt/timing facts, runtime-compilation precedents | Direct reading of this repository |
| `m2-cv-substrate.md` | cv_transLib as a substrate: full API + persistent side effects of cv_trans (no temp mode), translatable fragment, the runtime-definition feasibility question answered (delete_const/scrub revert protocol, ThmSetData self-healing), Thm.compute evaluator mechanics + curried-evaluator reuse, PRNG feasibility, interruptibility, precedents (Keccak, bootstrap) | Direct reading of this repository |
| `m2-claim-verification.md` | Empirical verification of every testable PLAN_M2 claim before implementation: cv translation latencies, datatype equality, revert protocol, LCG stream identity, Thm.compute + native interruptibility (allocation-point premise disproven), 17–21 M tests/sec native throughput, encoder-revert failure root cause (`cv_memLib` `uptodate_delta = K true`) and the adopted one-line fix (M2-D3 amendment) | Experiments via bin/hol + Holmake, run/audited by Opus subagents |

Related directories:
- `../source/` — snapshots of the Isabelle sources cited by the reports.
- `../papers/` — the cited papers as PDF + extracted text (see `papers/INDEX.md`).
- `../PLAN.md` — the implementation plan these reports feed.
