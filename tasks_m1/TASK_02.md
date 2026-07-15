# TASK_02 — src/HolRefute skeleton and build wiring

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

Create the `src/HolRefute/` directory skeleton: Holmakefile, README,
empty-but-building modules, a minimal selftest, and the
`parallel_builds` wiring (PLAN_M1.md §4, §7; implementation-order
step 2).

## Specification

Create in `src/HolRefute/`:
- `Refute_Core.sml`, `Refute_Gen.sml`, `Refute_QC.sml`,
  `Refute_Cert.sml`, `Refute.sig`, `Refute.sml` — minimal
  empty-but-compiling structures (a placeholder value or comment each;
  later tasks fill them). `Refute.sml` ascribes `Refute.sig`.
- `selftest.sml` — the driver skeleton per §8: `testutils` helpers,
  `diemode := Remember erc`, final `exit_count0 erc`, one trivial
  smoke check (`tprint`+`OK`). NOTE §3.9: there is no `testutils.test`;
  use `tprint` + `require_msg`/`check_result`. Later tasks append
  sections to this file.
- `README` — short: what the library is (QC backend M1; MF backend
  M3–M4), pointer to PLAN files not required (they are gitignored) —
  describe the module layout instead; note the `refute_simp`/`_psimp`/
  `_unfold` theorem sets are consumed by the M3 MF backend.
- `Holmakefile` — follow the `src/HolSmt/Holmakefile` pattern (§7.1):
  `INCLUDES` as needed (`$(HOLDIR)/src/portableML/poly/concurrent`,
  …); `all: $(DEFAULT_TARGETS) selftest.exe`;
  `selftest.exe: selftest.uo` via `$(HOLMOSMLC)`;
  `ifdef HOLSELFTESTLEVEL` → run selftest into
  `holrefute-selftest.log` with `$(tee …)`;
  `ifdef HOLBUILD` → `link-to-sigobj` + `$(HOL_LNSIGOBJ)`;
  `ifdef POLY` → `HOLHEAP` over `bossLib` + `wordsLib`.
- Wire into `src/parallel_builds/core/Holmakefile` under
  `ifdef POLY` (the existing pattern around lines 26-28,
  `floating-point/native`): `INCLUDES += ../../HolRefute`. Do NOT
  touch `tools/sequences/*`.

`refuteScript.sml` is TASK_03 — leave the theory out; the skeleton
modules must not depend on `refuteTheory` yet.

## Verification

- `bin/Holmake` in `src/HolRefute/` (plain Holmake — this directory is
  in the from-`src/boss`-onwards band) builds everything including
  `selftest.exe`; `./selftest.exe` exits 0.
- Confirm the parallel_builds edit is inside `ifdef POLY` so non-Poly
  builds never enter the directory.

## Acceptance criteria

- Directory builds clean with plain `Holmake`; selftest passes.
- parallel_builds wiring present and Poly-gated.
- Style: no tabs, no trailing whitespace, < 80 columns
  (`tools/h4pedant` enforces this).

## When done

Update `.agent-files/tasks_m1/PROGRESS.md`: mark TASK_02 done, refresh
the blocked/unblocked statuses and "next unblocked task", and append
exactly ONE line to the completion log.
