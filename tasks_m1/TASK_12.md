# TASK_12 — Orchestration and public API (Refute facade)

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

- TASK_01 (ParList), TASK_07 (preprocessing), TASK_10 (both backends),
  TASK_11 (certification).

## Objective

Implement orchestration in `Refute_Core.sml` and the public facade
`Refute.sig`/`Refute.sml`, including `REFUTE_TAC`, `refute_goal`, and
`expect` checking (PLAN_M1.md §6.10).

## Specification

`Refute.refute : config -> term -> outcome` (§6.10):
1. Preprocess + monomorphize + compile plans; non-executable ⇒
   `Unknown` immediately with reasons.
2. Select backends: `cfg.backends` ∩ registry ∩ `configured()`, in
   weight order.
3. `sequential` ⇒ `ParList.get_first`, else `ParList.get_some`; each
   backend under `Timeout.apply cfg.timeout` (portableML `Timeout`,
   wall-clock `TIMEOUT` exn); first `Counterexample` wins, losers
   interrupted. No winner: merge per-backend `Unknown` reasons;
   `NoCounterexample` beats `Unknown` (it is decisive).
4. Certify/classify, assemble report, check `expect` (mismatch raises
   `HOL_ERR` — this drives the selftest), return outcome (trace ≥ 1
   prints the §6.11 report).

Facade (`Refute.sig`, §6.10):
```sml
val refute        : config -> term -> outcome
val refute_def    : term -> outcome          (* !the_config *)
val refute_goal   : config -> goal -> outcome
val refute_top    : unit -> outcome          (* proofManagerLib.top_goal *)
val quickcheck    : term -> outcome          (* QC backends, default cfg *)
val REFUTE_TAC    : tactic
val register_backend / register_generator / abstract_generator
val export_refute_simp / _psimp / _unfold : string -> unit
val default_config / the_config / show_config / upd_* …
```
- `refute_goal (asl, w)`: test `asl₁ ⇒ … ⇒ aslₙ ⇒ w` unless
  `no_assms` (§3.10); `refute tm`: frees are test variables, an
  explicit outer `∀` prefix stripped first.
- `REFUTE_TAC (asl, w)`: run `refute_goal`; `Counterexample` ⇒ raise
  `mk_HOL_ERR "Refute" "REFUTE_TAC" (formatted report)`; otherwise
  behave as `ALL_TAC` (`Unknown` prints reasons at trace ≥ 1 and
  proceeds — must not block on inconclusiveness).
- `export_refute_*`: re-export the ThmSetData entry points from the
  theory (TASK_03).

## Verification

- `bin/Holmake` in `src/HolRefute/` green.
- Selftest section (sequential mode, explicit seed, short timeout):
  end-to-end `Refute.quickcheck ``REVERSE xs = xs``` → Genuine cex
  with cert; `expect = ExpectNone` on that goal raises `HOL_ERR`;
  `REFUTE_TAC` fails (HOL_ERR) on a refutable goal and acts as
  `ALL_TAC` on `Unknown` and on an unrefuted true goal;
  `refute_goal` folds assumptions in (and `no_assms` doesn't);
  `backends = SOME ["random"]` restricts selection; a tiny
  `get_some` parallel run (`sequential := false`) on one refutable
  goal completes (full parallel corpus is TASK_13).

## Acceptance criteria

- Facade signature complete per §6.10; orchestration races under
  timeout with ParList; expect checking works; selftest green.
- Style: no tabs, no trailing whitespace, < 80 columns.

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_12 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
