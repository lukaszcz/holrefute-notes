# Smart-generator corpus reach probe

Date: 2026-07-22.

## Method and result

The probe covered `src/HolRefute/selftest.sml`, `src/HolRefute/tests/`,
the distribution `src/` and `examples/` trees, and the wider examples
used by earlier milestones. There are 158 `Hol_reln` occurrences in 77
distribution files. No distribution file outside `src/HolRefute/`
currently invokes `REFUTE_TAC`, `Refute.refute`, or
`Refute.quickcheck`; the directly reachable corpus is therefore the
main selftest.

## Directly reachable findings and adopted needles

- `src/HolRefute/selftest.sml` contains the first-order `Hol_reln`
  goal `zoo_sg_linear n ==> n < 3`. At size 1 and depth 4, `Enum`
  finds and certifies `n = 3`, while generate-then-test at the same
  budget ends with the expected incomplete no-hit result.
- The Horn-function goal
  `ALL_DISTINCT (xs : bool list) ==> LENGTH xs < 1` is a compact
  public example. At size 1 and depth 8, `Enum` finds and certifies a
  nonempty distinct list while the old path has the expected
  incomplete no-hit result.
- The existing `SORTED` premise corpus degrades because `SORTED` has
  a function-valued relation argument; other `ALL_DISTINCT` entries
  put it inside an equivalence and do not trigger premise compilation.

Both worthwhile goals above are pinned as TASK_12 payoff tests.

## Distribution documentation candidates

- `src/list/src/listScript.sml` (`ALL_DISTINCT l ==> nub l = l`) is
  the best stock Horn-premise source; a false variant can demonstrate
  constrained list generation.
- `examples/misc/balancedParensScript.sml` relations `S` and `T`, and
  `examples/logic/modal-models/chap2_7Script.sml` predicate `PE`, are
  promising first-order examples but lack a convenient executable
  certification view.
- Operational-semantics relations in
  `examples/ind_def/opsemScript.sml` and
  `examples/pl-semantics/small-step/forSmallScript.sml` are realistic
  but require heavier finite-map generators and side conditions.
- `src/list/src/indexedListsScript.sml` (`LIST_RELi`) is excluded by
  its higher-order relation parameter. Coalgebraic `LFINITE` and
  `llength_rel` examples in `src/coalgebras/llistScript.sml` require
  lazy-list generation/certification beyond the current needle set.

No further distribution goal was adopted: candidates either degrade
under the first-order mode restriction, lack an executable
certification view, or require substantially heavier generators.
