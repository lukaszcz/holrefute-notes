# M5 task index

Implementation tasks for `.agent-files/PLAN_M5.md` (parity
completion). Each task is sized for one agent in a 200k context
window and lists its own bounded reading list. Order below is a
linearization of PLAN_M5 §12's bisectable sequence, with the big
steps split (smart generators in five, narrowing in ten, Frac in
four).

| Task | Title | Plan step | Depends on |
|------|-------|-----------|------------|
| [TASK_01](TASK_01.md) | Bounded-quantifier lemmas in refuteTheory | §12.1 | — |
| [TASK_02](TASK_02.md) | Bounded-num rewrite pass + λ-gate relaxation | §12.1 | 01 |
| [TASK_03](TASK_03.md) | Bounded-num/λ corpus sweep gate | §12.1 | 02 |
| [TASK_04](TASK_04.md) | `certify` and `quiet` config fields | §12.2 | 03* |
| [TASK_05](TASK_05.md) | `try_refute` | §12.2 | 04 |
| [TASK_06](TASK_06.md) | `Refute_Unused` (find_unused_assms) | §12.2 | 05 |
| [TASK_07](TASK_07.md) | Seam widening: `qc_problem` (pure refactor) | §12.3 | 06* |
| [TASK_08](TASK_08.md) | SmartGen 1: Horn recognizer + intro conversion | §12.4 | 07 |
| [TASK_09](TASK_09.md) | SmartGen 2: mode inference + reordering | §12.4 | 08 |
| [TASK_10](TASK_10.md) | SmartGen 3: `Enum` node + native substrate | §12.4 | 09 |
| [TASK_11](TASK_11.md) | SmartGen 4: compute/cv + conformance + hygiene | §12.4 | 10 |
| [TASK_12](TASK_12.md) | SmartGen 5: payoff pins + reach probe | §12.4 | 11 |
| [TASK_13](TASK_13.md) | Narrowing 1: `ffun`/`cfun` theory content | §12.5 | 12* |
| [TASK_14](TASK_14.md) | Narrowing 2: lazy extraction mode | §12.5 | 13 |
| [TASK_15](TASK_15.md) | Narrowing 3: core types + refinement algebra | §12.5 | 14 |
| [TASK_16](TASK_16.md) | Narrowing 4: plain engine + prenexing + selection | §12.5 | 15 |
| [TASK_17](TASK_17.md) | Narrowing 5: PNF engine | §12.5 | 16 |
| [TASK_18](TASK_18.md) | Narrowing 6: backend registration + hole display | §12.5 | 17, 14, 07 |
| [TASK_19](TASK_19.md) | Narrowing 7: function finitization | §12.5 | 18, 13 |
| [TASK_20](TASK_20.md) | Narrowing 8: `ground_and_certify` | §12.5 | 19 |
| [TASK_21](TASK_21.md) | Narrowing 9: `certify_case_tree` (replay) | §12.5 | 20, 17, 01 |
| [TASK_22](TASK_22.md) | Narrowing 10: needle set + deviation pins | §12.5 | 21 |
| [TASK_23](TASK_23.md) | MF 1: `path_case` upstream (pathScript) | §12.6 | 22* |
| [TASK_24](TASK_24.md) | MF 2: lbtree/path codatatype registration | §12.6 | 23 |
| [TASK_25](TASK_25.md) | MF 3: lazy typedef/quotient DB harvest | §12.6 | 24 |
| [TASK_26](TASK_26.md) | MF 4: `merge_type_vars` | §12.6 | 25 |
| [TASK_27](TASK_27.md) | MF 5 (Frac 1): ersatz suite in refuteTheory | §12.6 | 26 |
| [TASK_28](TASK_28.md) | MF 6 (Frac 2): registration + nut/Kodkod | §12.6 | 27 |
| [TASK_29](TASK_29.md) | MF 7 (Frac 3): display + postprocessor registry | §12.6 | 28 |
| [TASK_30](TASK_30.md) | MF 8 (Frac 4): ExpectNone corpus + default | §12.6 | 29 |
| [TASK_31](TASK_31.md) | MF 9: mono `inv`/`O` coverage | §12.6 | 30 |
| [TASK_32](TASK_32.md) | Docs 1: Manual chapter | §12.7 | 31 |
| [TASK_33](TASK_33.md) | Docs 2: help Docfiles | §12.7 | 32 |
| [TASK_34](TASK_34.md) | Text refresh + full M5 acceptance sweep | §12.7 | 33 |

\* Starred edges are sequencing-only (no code dependency): PLAN_M5
§12 makes tracks 1/2, 4, 5, 6 mutually independent after the seam
step (TASK_07), but the chain is kept linear on purpose — every
task edits `selftest.sml` and several share the same modules, so
parallel execution would conflict, and §12's bisectable single-PR
ordering assumes this sequence. True cross-track code dependencies
are listed explicitly (e.g. TASK_18 ← 14/07, TASK_21 ← 01).

Progress is tracked in [PROGRESS.md](PROGRESS.md).
