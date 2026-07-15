# TASK_01 — ParList racing combinator (portableML)

## Context

This task is one step of milestone M1 of the **Refute** project: a HOL4
library `Refute` providing counterexample generation with feature parity
to Isabelle's Quickcheck and Nitpick, improved in two ways —
counterexamples are EVAL-certified into theorems (`⊢ ¬instance`, no
oracle tags), and a single front-end / result type / option set covers
all backends. M1 delivers the QC backend (random + exhaustive strategies
with smart-quantifier premise pruning) on the computeLib/EVAL substrate,
plus framework, generator derivation, public API, support theory, build
wiring, and selftest. Full plans: `.agent-files/PLAN.md` (project),
`.agent-files/PLAN_M1.md` (M1 — **read it before starting**).

All work must be a step toward these goals, but the ultimate plan goals
are NOT acceptance criteria for this task — only the criteria below are.

## Dependencies

None. This task is independent of all others.

## Objective

Implement the `ParList` racing primitive per PLAN_M1.md §6.3 and
decision M1-D4: Isabelle `Par_List.get_some` semantics (fork all, first
`SOME` wins, losers interrupted), built on `Standard_Thread` +
interrupts, independent of `Multithreading.max_threads`.

## Specification

Files: `src/portableML/poly/concurrent/ParList.sig` and `ParList.sml`.

```sml
signature ParList = sig
  val get_some  : ('a -> 'b option) -> 'a list -> 'b option
  val get_first : ('a -> 'b option) -> 'a list -> 'b option  (* sequential *)
end
```

Follow §6.3 exactly:
- `get_some f xs`: one `Standard_Thread` per element
  (`{stack_limit = NONE, interrupts = true}`); results go into a
  `Mutex`/`ConditionVar`-protected cell; first `SOME` signals the
  waiter, which interrupts remaining threads using the
  `smlTimeout.interruptkill` discipline (interrupt → poll `isActive` →
  `Thread.kill` last resort; see
  `src/AI/sml_inspection/smlTimeout.sml:21-33`). All `NONE`/raised ⇒
  return `NONE` (worker exceptions swallowed — Par_List first-success
  semantics).
- Empty and singleton lists never fork.
- `get_first` = deterministic sequential twin.
- Study neighbours in the same directory (`Timeout`, `Multithreading`,
  `Standard_Thread` under `src/portableML/poly/`) for idiom; do NOT use
  `Future` (it honors `Multithreading.max_threads`, which is 1 in
  interactive sessions).
- Update the directory's build metadata if needed so the new files
  compile with the rest of the directory (the sequence entry
  `[poly]src/portableML/poly/concurrent` already covers new files).

## Verification

- Build the directory:
  `bin/Holmake --poly_not_hol` in `src/portableML/poly/concurrent/`
  (this band is pre-`src/boss`, hence `--poly_not_hol`).
- Exercise semantics with a throwaway Poly/ML script in the scratchpad
  (not committed): first-`SOME` wins with slow losers; losers are
  interrupted (observe via side-effect flags); all-`NONE` ⇒ `NONE`;
  worker exceptions swallowed; empty/singleton paths; `get_first`
  ordering. Permanent regression coverage lands later in
  `src/HolRefute/selftest.sml` (TASK_13) — do not create a new selftest
  directory in portableML.

## Acceptance criteria

- `ParList.sig`/`ParList.sml` compile in place; directory builds clean.
- Ad-hoc semantic checks above all pass (report the script + output).
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_01 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
