# M4 task index

Implementation tasks for `.agent-files/PLAN_M4.md` (Nitpick depth).
Each task is sized for one agent in a 200k context window and lists
its own bounded reading list. Order below is the dependency order —
a linearization of PLAN_M4 §14's bisectable sequence, with the big
steps split (the mono port in two, binarize in two, inductive
predicates in five, codata in two, the corpus in four).

| Task | Title | Plan step | Depends on |
|------|-------|-----------|------------|
| [TASK_01](TASK_01.md) | Front-end `input` field: native tyvars (M4-D1) | §14.1 | — |
| [TASK_02](TASK_02.md) | Refute_PropSat: prop layer + cdclite (M4-D2) | §14.2 | 01* |
| [TASK_03](TASK_03.md) | Mono 1: mtypes + constraint solving (M4-D3 fix) | §14.2 | 02 |
| [TASK_04](TASK_04.md) | Mono 2: traversal, driver hookup, Mono_Nits | §14.2 | 03, 01 |
| [TASK_05](TASK_05.md) | Finitization plumbing + `finitize` unlock | §14.3 | 04 |
| [TASK_06](TASK_06.md) | Specialization + `specialize` unlock | §14.4 | 05 |
| [TASK_07](TASK_07.md) | Uncurry + boxing + `box` unlock (M4-D4) | §14.5 | 06 |
| [TASK_08](TASK_08.md) | Binarize pass (preproc) + bit types (M4-D5) | §14.6 | 07 |
| [TASK_09](TASK_09.md) | Binary ints end-to-end + `binary_ints`/`bits` | §14.6 | 08 |
| [TASK_10](TASK_10.md) | Inductive 1: recognition, wf prover, direct eqs | §14.7 | 09 |
| [TASK_11](TASK_11.md) | Inductive 2: unrolling + iterators + `iter` | §14.7 | 10 |
| [TASK_12](TASK_12.md) | Star trick + TC/inv/O built-ins | §14.7 | 11 |
| [TASK_13](TASK_13.md) | Joint mutual groups (M4-D6) | §14.7 | 12 |
| [TASK_14](TASK_14.md) | CoIndDefLib registry + coinductive (M4-D7) | §14.7 | 13 |
| [TASK_15](TASK_15.md) | Codata 1: registration, bisim axioms, scope (M4-D8) | §14.8 | 14 |
| [TASK_16](TASK_16.md) | Codata 2: cyclic models, recheck, `bisim_depth` | §14.8 | 15 |
| [TASK_17](TASK_17.md) | Quotients + typedefs + hygiene pair (M4-D9) | §14.9 | 16 |
| [TASK_18](TASK_18.md) | `need` unlock | §14.10 | 17 |
| [TASK_19](TASK_19.md) | `whack` unlock + `format` | §14.10 | 18 |
| [TASK_20](TASK_20.md) | Incremental multi-model (M4-D10) | §14.11 | 19 |
| [TASK_21](TASK_21.md) | Corpus 1: harness + Induct/Special/Pattern + flips | §14.12 | 20 |
| [TASK_22](TASK_22.md) | Corpus 2: Integer/Datatype/Record/Typedef | §14.12 | 21 |
| [TASK_23](TASK_23.md) | Corpus 3: Core/Refute/Manual/Hotel | §14.12 | 22 |
| [TASK_24](TASK_24.md) | Supplements, differential + soundness, timing | §14.12 | 23 |
| [TASK_25](TASK_25.md) | README, bookkeeping, full build, §15 sweep | §14.12 | 24 |

\* TASK_02 has no code dependency on TASK_01; it is sequenced after
it only to avoid concurrent `selftest.sml`/Holmakefile edits. The
chain is otherwise kept linear on purpose: every task edits
`selftest.sml` and most edit the same MF modules, so parallel
execution would conflict; §14's unlock discipline (each step ends
selftest-green, guard deletion paired with the feature's tests)
also assumes this order.

Progress is tracked in [PROGRESS.md](PROGRESS.md).
