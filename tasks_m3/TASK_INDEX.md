# M3 task index

Implementation tasks for `.agent-files/PLAN_M3.md` (Kodkod core).
Each task is sized for one agent in a 200k context window and lists
its own bounded reading list. Order below is the dependency order
(a linearization of PLAN_M3 §15's bisectable sequence, with the big
steps split).

| Task | Title | Plan step | Depends on |
|------|-------|-----------|------------|
| [TASK_01](TASK_01.md) | Front-end preprocess split (M3-D1) | §15.1 | — |
| [TASK_02](TASK_02.md) | Race semantics (M3-D2) + expectations (M3-D6) | §15.1 | 01 |
| [TASK_03](TASK_03.md) | `mf` config sub-record | §15.2 | 02 |
| [TASK_04](TASK_04.md) | Refute_ModelFinder_Util port | §15.3 | 03* |
| [TASK_05](TASK_05.md) | Refute_Forl: FORL AST + serializer + goldens | §15.3 | 04 |
| [TASK_06](TASK_06.md) | Refute_Forl: output parser + transcripts | §15.3 | 05 |
| [TASK_07](TASK_07.md) | Refute_Forl launcher/cache + Refute_ForlSat + gated bridge tests | §15.3 | 06 |
| [TASK_08](TASK_08.md) | refuteScript part 3 + Refute_ModelFinder_Names (M3-D5) | §15.4 | 04 |
| [TASK_09](TASK_09.md) | Refute_ModelFinder_HOL 1: mf_context, recognizers, tables | §15.4 | 08 |
| [TASK_10](TASK_10.md) | Refute_ModelFinder_HOL 2: sel/discr, built-ins, cardinality | §15.4 | 09 |
| [TASK_11](TASK_11.md) | Refute_ModelFinder_Preproc + golden forms | §15.5 | 10 |
| [TASK_12](TASK_12.md) | Refute_ModelFinder_Scope (M3-D4) | §15.6 | 10 |
| [TASK_13](TASK_13.md) | Refute_ModelFinder_Peephole + Refute_ModelFinder_Rep | §15.6 | 12 |
| [TASK_14](TASK_14.md) | Refute_ModelFinder_Nut | §15.6 | 11, 13 |
| [TASK_15](TASK_15.md) | Refute_ModelFinder_Kodkod 1: bounds, axioms, sym break | §15.7 | 07, 14 |
| [TASK_16](TASK_16.md) | Refute_ModelFinder_Kodkod 2: to_f/to_r + first end-to-end | §15.7 | 15 |
| [TASK_17](TASK_17.md) | Refute_ModelFinder_Model + certification protocol | §15.8 | 16 |
| [TASK_18](TASK_18.md) | Refute_ModelFinder driver + registration + `Refute.nitpick` | §15.9 | 17 |
| [TASK_19](TASK_19.md) | MF acceptance corpus (gated) | §15.10 | 18 |
| [TASK_20](TASK_20.md) | Differential, soundness, hygiene, interrupt smoke | §15.10 | 19 |
| [TASK_21](TASK_21.md) | README, full build, h4pedant, acceptance sweep | §15.10 | 20 |

\* TASK_04 has no hard code dependency on 01–03; it is sequenced
after them only to avoid concurrent edits to `selftest.sml`.
Likewise TASK_08 can start once 04 is done, in parallel with the
05–07 bridge chain, provided the two lines don't edit the same
selftest region concurrently.

Progress is tracked in [PROGRESS.md](PROGRESS.md).
