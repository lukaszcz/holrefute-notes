# M1 task index

Tasks implementing `.agent-files/PLAN_M1.md` (Refute milestone M1).
Each task is sized for one agent in a 200k context window; each task
file is self-describing (context, spec, acceptance criteria).
Progress is tracked in `PROGRESS.md`.

Mapping to PLAN_M1.md §9 implementation order: steps 5 and 8 are each
split in two; step 11 is split into corpus (13) and integration (14).

| Task | Title | Plan §§ | Depends on |
|------|-------|---------|------------|
| [TASK_01](TASK_01.md) | ParList racing combinator | 6.3, M1-D4 | — |
| [TASK_02](TASK_02.md) | HolRefute skeleton + build wiring | 4, 7 | — |
| [TASK_03](TASK_03.md) | Support theory `refuteScript.sml` | 5 | 02 |
| [TASK_04](TASK_04.md) | Core types, config, registry, reporting | 6.1, 6.2, 6.11 | 02 |
| [TASK_05](TASK_05.md) | Genspec derivation from TypeBase | 6.4 | 02, 03 |
| [TASK_06](TASK_06.md) | Enumeration, cardinality, registries | 6.4, 3.6, 3.7 | 05 |
| [TASK_07](TASK_07.md) | Preprocessing, monomorphization, executability | 6.6, 6.8 | 03, 04, 06 |
| [TASK_08](TASK_08.md) | Plan IR + smart plan compiler | 6.5, M1-D2 | 04, 05, 06 |
| [TASK_09](TASK_09.md) | Interpreter, exhaustive strategy, schedule | 6.5, 6.7, 6.8 | 06, 07, 08 |
| [TASK_10](TASK_10.md) | Random strategy | 6.7, 3.1 | 09 |
| [TASK_11](TASK_11.md) | Certification + potential/retry flow | 6.9 | 09 |
| [TASK_12](TASK_12.md) | Orchestration + public API | 6.10 | 01, 07, 10, 11 |
| [TASK_13](TASK_13.md) | Full selftest corpus | 8 | 12 |
| [TASK_14](TASK_14.md) | Integration, full build, M1 exit checklist | 7, 10 | 13 |
