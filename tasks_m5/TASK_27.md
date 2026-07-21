# TASK_27 — MF parity 5 (Frac 1): ersatz operation suite in refuteTheory

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick/Quickcheck-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends, M3 the Kodkod model-finder (MF) core, M4 full Nitpick
depth. M5 — specified in `.agent-files/PLAN_M5.md` — completes
parity: (1) native narrowing engines (plain + PNF) with
certification of hits; (2) smart generators — mode inference over
`Hol_reln`/Horn premises compiled to `Enum` plan nodes on all three
substrates; (3) bounded-num quantifier rewrites + the λ-gate
relaxation; (4) deferred MF parity (lbtree/path codatatypes, lazy DB
harvest, merge_type_vars, Frac/rat, inv/O coverage); (5) front-end
polish (`find_unused_assms`, `try_refute`, `certify`/`quiet`);
(6) documentation. Hard invariant (PLAN.md §0.1): Refute defines
nothing at runtime. M5 exit criteria are PLAN_M5 §13.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_26 (sequencing in the MF track).

## Objective

M5-D11's theory half — `refuteScript.sml` part 5: the ersatz
operation suite over HOL4's existing `frac` typedef (`int # int`,
`0 < SND`), ports of Nitpick.thy:122-194, all normalizing by
construction.

## Steps

1. Read PLAN_M5 M5-D11, §7.4 item 1; `research/m5-mf-parity.md`
   §4; `.agent-files/source/Nitpick.thy` (:122-194).
2. Define in `refuteScript.sml`: `norm_frac`, `frac`, `plus_frac`,
   `times_frac`, `uminus_frac`, `number_of_frac`, `inverse_frac`,
   `less_frac`, `less_eq_frac`, `of_frac`, plus
   `nat_gcd`/`nat_lcm` — over the `frac` carrier from
   `src/rational`'s existing typedef. Every result funnels through
   `norm_frac` (normalizing by construction).
3. Write the normalization-faithfulness argument **once** as the
   part's header comment: all ersatz results funnel through
   `norm_frac`, so atoms are 1-1 with rationals. (The ExpectNone
   corpus that pins it is TASK_30.)
4. Selftest: statement-shape pins; EVAL sanity for each operation
   on closed fractions (including a non-normalized input
   normalizing).

## Out of scope

Registration, nut/Kodkod plumbing, display, the corpus, the
default-on decision (TASK_28–30).

## Acceptance criteria

- Full suite defined + exported with the faithfulness comment;
  EVAL sanity pins green.
- `Holmake` + selftest green; h4pedant clean.

## Read first (context budget)

- `.agent-files/PLAN_M5.md` M5-D11, §7.4.
- `.agent-files/research/m5-mf-parity.md` §4.
- `.agent-files/source/Nitpick.thy` (:122-194).
- `src/rational/fracScript.sml` (the frac typedef and its ops),
  `src/HolRefute/refuteScript.sml`.
