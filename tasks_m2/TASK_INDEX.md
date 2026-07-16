# M2 task index

Tasks implementing `.agent-files/PLAN_M2.md` (Refute milestone M2 —
fast substrates). Each task is sized for one agent in a 200k context
window; each task file is self-describing (context, spec, acceptance
criteria). Progress is tracked in `PROGRESS.md`.

Mapping to PLAN_M2.md §13 implementation order: step 3 (extraction)
is split in two (03, 04); step 5 (cv) is split in five (06-10: memLib
fix, build-time theory, bracket+synthesis, loop+wiring, regressions);
step 7 is split into conformance (12) and integration (13).

| Task | Title | Plan §§ | Depends on |
|------|-------|---------|------------|
| [TASK_01](TASK_01.md) | Substrate seam refactor | 5, M2-D1 | — |
| [TASK_02](TASK_02.md) | Unified PRNG | 6, M2-D4 | 01 |
| [TASK_03](TASK_03.md) | Extraction: types + constants | 7.1-7.3 | 01 |
| [TASK_04](TASK_04.md) | Extraction: generators + plans | 7.4 | 02, 03 |
| [TASK_05](TASK_05.md) | Native substrate harness | 8, 11.5 | 04 |
| [TASK_06](TASK_06.md) | cv_memLib stale-list fix | 9.3, M2-D3 | — |
| [TASK_07](TASK_07.md) | Build-time cv theory + wiring | 9.1, 12 | 02 |
| [TASK_08](TASK_08.md) | cv bracket + generator synthesis | 9.2-9.3 | 06, 07 |
| [TASK_09](TASK_09.md) | cv loop, evaluation, wiring | 9.2, M2-D2 | 08 |
| [TASK_10](TASK_10.md) | cv regressions + theory_tests | 11.4 | 09 |
| [TASK_11](TASK_11.md) | Auto selection + reporting | 10 | 05, 09 |
| [TASK_12](TASK_12.md) | Conformance + stream matrix | 11.1-11.3 | 11 |
| [TASK_13](TASK_13.md) | Integration + M2 exit checklist | 12, 14 | 10, 12 |
