# M5 acceptance sweep

Date: 2026-07-24

Every `PLAN_M5.md` §13 exit item is green. No task was reopened.

## Item-by-item results

1. **Narrowing — green.** The level-2 run passed the core, backend,
   and all 27 narrowing example needles. Universal and existential
   Genuine results carry certificates when `certify = true`; opt-out,
   incomplete-domain Potential fallback, partial display, PNF potential
   propagation, function finitization, depth behavior, and default weight
   40 are pinned.
2. **Smart generators — green.** Horn recognition, mode inference,
   reordering, payoff pins, exact three-way Enum conformance, and Cv export
   cleanliness passed. The reach probe and adopted `Hol_reln` and
   `ALL_DISTINCT` examples are recorded in
   `tasks_m5/NOTES_smartgen_reach.md` and the manual chapter.
3. **Bounded quantifiers — green.** Universal and existential `<`, `≤`,
   `IN count`, and `MEM` rewrites, exact preprocessing/EVAL shapes,
   dependent bounds, original-goal certification, and the full corpus sweep
   passed. No combinator whitelist was needed.
4. **Model-finder parity — green.** `lbtree`/`path` registration and
   soundness, indexed lazy typedef/quotient harvest, merged goal/eval/need
   type variables, the 13-case rat ExpectNone corpus with default Frac
   registration, and all four `inv`/`O` coverage layers passed.
5. **Front end and documentation — green.** Unused-assumption and
   `try_refute` tests passed. `Refute.smd`, all 19 Refute Docfiles,
   AliasGen, polyscripter, smdpp source/label processing, and the complete
   65-updater documentation inventory passed. Rendered PDF/HTML gates were
   unavailable because pandoc, mdbook, and LaTeX are not installed; TASK_32
   permits the available smd source gates as the acceptance gate.
6. **Standard and hygiene gates — green.** Configured and no-Kodkodi
   level-2 suites, clean `theory-tests` including Cv Enum export hygiene,
   h4pedant, and `upto-parallel` all passed. No HolRefute source calls an
   oracle API.
7. **Text and inventories — green.** README and PLAN describe landed M5
   behavior. The six recorded follow-ups remain explicit: compute-hosted
   residual narrowing, full function flattening, higher-order/negative
   modes, real via Frac, offset intervals, and eager ancestry harvest. No
   task-number references remain in tracked `src/`.

## Commands

```sh
(cd src/HolRefute && env HOLSELFTESTLEVEL=2 ./selftest.exe)
(cd src/HolRefute && env -u HOL4_KODKODI -u HOL4_KODKODI_EXEC \
  HOLSELFTESTLEVEL=2 ./selftest.exe)
bin/Holmake -C src/HolRefute/theory_tests clean
env HOLSELFTESTLEVEL=2 bin/Holmake -C src/HolRefute theory-tests
tools/h4pedant/h4pedant --unicodeok src/HolRefute .agent-files
bin/build -t --seq=tools/sequences/upto-parallel
Manual/Tools/polyscripter < Manual/Description/Refute.smd
bin/Holmake -C Manual/Description Refute.md labels.tsv
(cd Manual/Description && ../Tools/smdpp dump-labels .)
help/src-sml/AliasGen.exe --check help/Docfiles
```
