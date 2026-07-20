# M4 task progress

## 1. Task status for each task

- TASK_01 — done
- TASK_02 — done
- TASK_03 — done
- TASK_04 — done
- TASK_05 — done
- TASK_06 — done
- TASK_07 — done
- TASK_08 — done
- TASK_09 — done
- TASK_10 — done
- TASK_11 — done
- TASK_12 — done
- TASK_13 — done
- TASK_14 — done
- TASK_15 — done
- TASK_16 — done
- TASK_17 — done
- TASK_18 — done
- TASK_19 — unblocked (in progress; reopened: level-2 selftest still fails the exact unregistered-typedef Unknown diagnostic)
- TASK_20 — blocked (on 19; task-specific sound-SAT and solver checks pass, but the full acceptance gate is not green)
- TASK_21 — blocked (on 20)
- TASK_22 — blocked (on 21)
- TASK_23 — blocked (on 22)
- TASK_24 — blocked (on 23)
- TASK_25 — blocked (on 24)

## 2. Next unblocked task

.agent-files/tasks_m4/TASK_19.md

## 3. Completion log

- TASK_01 — verified input dispatch, naming, polymorphic MF certification, Holmake, selftests, and h4pedant.
- TASK_02 — verified PropSat/CDCL, JVM-free tests, Holmake, selftest, and h4pedant.
- TASK_03 — verified mtypes, cache repair, regressions, solver tests, Holmake, selftest, and h4pedant.
- TASK_04 — verified traversal, Mono_Nits, timeout degradation, scope fusion, driver hookup, Holmake, selftest, and h4pedant.
- TASK_05 — verified finitization plumbing, scope rows, hints, config unlock, Holmake, and h4pedant.
- TASK_06 — verified specialization pass, reserved-name/config tests, Holmake, and h4pedant.
- TASK_07 — verified uncurry/boxing, card transfer, theory pins, config unlock, Holmake, and h4pedant.
- TASK_08 — verified binarize, bit types, threading, guarded options, theory tests, and h4pedant.
- TASK_09 — verified binary integers, bit scopes/translation/decoding, gated tests, Holmake, selftest, and h4pedant.
- TASK_10 — verified inductive recognition, wf prover, equations, refusals, Holmake, selftest, and h4pedant.
- TASK_11 — verified unrolling, iterators, scope repair/display, config unlock, Holmake, selftest, and h4pedant.
- TASK_12 — verified TC/inv/O built-ins, star gates, fallback, config unlock, Holmake, selftest, and h4pedant.
- TASK_13 — verified joint groups, wf/equations/unrolling, bounds, polarity, gates, Holmake, selftest, and h4pedant.
- TASK_14 — verified CoIndDefLib registry, gfp recognition/unrolling, mutual support, refusals, Holmake, selftest, and h4pedant.
- TASK_15 — verified codatatype registration, bisimulation axioms, scope/printing, config unlock, Holmake, selftest, and h4pedant.
- TASK_16 — verified cyclic models, bisimulation recheck/verdicts, config unlock, Holmake, selftest, and h4pedant.
- TASK_17 — verified quotient/typedef APIs, axioms, guard, displays, hygiene tests, Holmake, selftest, and h4pedant.
- TASK_18 — verified need preprocessing, pinning/overflow/sym-break behavior, config unlock, full level-2 selftest, Holmake, and h4pedant.
- TASK_19 — reopened: level-2 selftest still fails at the exact unregistered-typedef diagnostic; whack/format checks otherwise pass.
- TASK_20 — blocked on TASK_19; current source passes the sound-SAT checked-scope and solver-selection checks, but the full acceptance gate remains open.
