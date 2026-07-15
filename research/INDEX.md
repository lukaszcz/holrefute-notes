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

Related directories:
- `../source/` — snapshots of the Isabelle sources cited by the reports.
- `../papers/` — the cited papers as PDF + extracted text (see `papers/INDEX.md`).
- `../PLAN.md` — the implementation plan these reports feed.
