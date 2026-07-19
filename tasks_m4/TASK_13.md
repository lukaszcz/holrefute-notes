# TASK_13 — Joint unrolling of mutual groups (M4-D6)

## Context

HolRefute (`src/HolRefute/`) brings Isabelle Nitpick-style
counterexample search to HOL4. M1/M2 delivered the Quickcheck (QC)
backends; M3 the model-finder (MF) Kodkod core. M4 — specified in
`.agent-files/PLAN_M4.md` — delivers full Nitpick depth: the
monotonicity calculus with datatype finitization, native type
variables in the MF backend, the specialize/box/binarize
preprocessing passes, (co)inductive predicates (wf check, unrolling,
star trick, mutual groups), codatatypes with bisimulation, quotients
and typedefs, `need`/`whack`, incremental multi-model, `format`, and
the ported `Nitpick_Examples` acceptance corpus. Hard invariant
(PLAN §0.1): Refute defines nothing at runtime — fabricated
constants/types use the reserved-name discipline, registrations are
session-level ML state, theory content is static in `refuteTheory`
only. M4 exit criteria are PLAN_M4 §15.

Any work done in this task must be a step toward these plan goals —
but the plan goals are NOT this task's acceptance criteria. Only the
task-specific acceptance criteria below gate completion.

## Depends on

TASK_12.

## Objective

Joint unrolling of mutual (co)inductive groups (PLAN_M4 §7.6 —
**designed new code, not a port**; Isabelle never faces mutual
groups). Lfp groups only in this task; the coinductive duals land
with TASK_14. The mutual refuse-with-reason path from TASK_10 is
replaced for lfp groups.

## Steps

1. Read PLAN_M4 §2 (M4-D6), §7.6 in full (including the soundness
   argument — it is part of the spec), minor decision 24 (group
   `iter` keying); `research/m4-inductive.md` §1.2, §3.1, §7.4.
2. Detection: located `_cases` theorem with n > 1 conjuncts ⇒
   group `{p_1 … p_n}` (all members key the same theorems in
   `rule_induction_map`).
3. Joint wf: one relation over the sum of the members' argument
   tuples (`sumSyntax` injections); constraints
   `∀vars. side ⟹ R (IN_j ⟨main-args⟩) (IN_i ⟨concl-args⟩)` for
   each member-i rule with a recursive premise about member j;
   candidate generator extended with `sum_CASE`-of-size measures.
   Success ⇒ every member gets its direct `_cases` equation.
4. Joint unroll: one iterator tyvar per group
   (`'refute$lfpit$<stem>`); equations for all members generated
   together, each substituting **every** member:
   `unroll$p_i it x̄ = casesRHS_i[p_j ↦ unroll$p_j (itersuc it),
   ∀j]`. Occurrences: Pos of any member ↦ its
   `unroll$p_i iterzero`; Neg ↦ `ubfp$p_i`, with the `ubfp`
   equations likewise substituting `ubfp$p_j` for every member.
   The group shares one iterator row; `iter` looked up per member,
   group takes the first member with an explicit row (document in
   the option help text).
5. Star trick: assert it never applies to groups (gate already
   singleton-only — add the test).
6. Tests (§13.1 + gated): joint-group equation goldens; the mutual
   even/odd pair from the `refuteTableZoo` `zoo_even/zoo_odd`
   fixtures — a wf-provable variant (direct equations) and a
   non-wf variant (joint unrolling), both refuting end-to-end
   (gated); soundness-corpus entries — true mutual theorems yield
   `ExpectNone` (any MF counterexample fails the build).

## Out of scope

Coinductive groups (TASK_14); the corpus mutual-group supplement
commits (TASK_24 references these tests as landed).

## Acceptance criteria

- Lfp mutual groups: joint wf attempted first; on failure joint
  unrolling produces the golden equations; both even/odd variants
  refute end-to-end (gated).
- Soundness entries green; star trick provably skipped for groups.
- `Holmake` green; full selftest green; h4pedant-clean.

## Read first (context budget)

- `.agent-files/PLAN_M4.md` M4-D6 + §7.6 (in full), minor
  decision 24.
- `.agent-files/research/m4-inductive.md` §1.2, §3.1 (soundness
  argument to lift), §7.4.
- `src/HolRefute/Refute_ModelFinder_HOL.sml` (TASK_10/11 tables,
  wf prover), `Refute_ModelFinder_Preproc.sml` (skolemize branch),
  the `refuteTableZoo` fixtures (zoo_even/zoo_odd).
