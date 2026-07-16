# M2 task progress

## Task status for each task

- TASK_01 Substrate seam refactor — done
- TASK_02 Unified PRNG — done
- TASK_03 Extraction: types + constants — unblocked (in progress; mutual-definition extraction incomplete)
- TASK_04 Extraction: generators + plans — blocked (03)
- TASK_05 Native substrate harness — blocked (04)
- TASK_06 cv_memLib stale-list fix — done
- TASK_07 Build-time cv theory + wiring — done
- TASK_08 cv bracket + generator synthesis — done
- TASK_09 cv loop, evaluation, wiring — unblocked (not started)
- TASK_10 cv regressions + theory_tests — blocked (09)
- TASK_11 Auto selection + reporting — blocked (05, 09)
- TASK_12 Conformance + stream matrix — blocked (11)
- TASK_13 Integration + M2 exit checklist — blocked (10, 12)

## Next unblocked task

TASK_09.md

## Completion log

- TASK_01 completed: substrate seam refactored with compute parity.
- TASK_02 completed: unified PRNG specified, implemented, and pinned.
- TASK_06 completed: cv theorem-set lookups now filter stale live entries.
- TASK_07 completed: build-time cv generators translated with build wiring.
- TASK_08 completed: added the residue-free cv bracket and cached per-goal generator synthesis.
