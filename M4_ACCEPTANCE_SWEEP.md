# M4 acceptance sweep

Date: 2026-07-21

Every M4 exit item is green. No task was reopened.

## Item-by-item results

1. **Level-2 corpus and certification — green.** The configured
   `HOLSELFTESTLEVEL=2` run completed the full MiniSat_JNI corpus and the
   SAT4J smoke selection. All re-baselined verdict checks passed. The
   executable `ExpectGenuine` certificate pins passed and reject oracle-tagged
   certificates. Total model-finder corpus time was 245.66 seconds.
2. **Monotonicity — green.** The JVM-free Mono_Nits suite passed. The live
   two-type-variable check pinned fused and unfused scope counts at 3 and 9.
   The smart-finitization unit pin selected the shallow datatype, made its
   quantifier exact, and retained a Genuine verdict.
3. **(Co)inductive predicates — green.** JVM-free recognition, wf, direct
   equation, unroll, star, and mutual-group goldens passed. The configured
   Induct_Nits and supplemental runs covered well-founded and non-wf
   predicates, mutual even/odd, and `Hol_coreln` coinductive recognition and
   unrolling.
4. **Codatatypes — green.** The cyclic `llist` countermodel was Genuine and
   its displayed value contained omega. Manual_Nits pinned the cyclic,
   iterator, disabled-bisimulation, and checked-bisimulation cases, including
   the genuine/quasi-genuine/none split.
5. **Binary integers — green.** All Integer_Nits unary/binary paired
   invocations agreed. Both `bits = 9` overflow pins passed. The JVM-free
   preprocessing suite pinned the smart trigger on the Suc-free restatement
   set.
6. **Multi-model — green.** The incremental genuine suite returned at least
   two distinct models under `max_genuine = 3`. Separate potential-budget,
   genuine-stops-potential, solver-selection, and checked-scope accounting
   pins passed.
7. **M3 preservation — green.** The complete selftest passed both with
   Kodkodi and with `HOL4_KODKODI` and `HOL4_KODKODI_EXEC` unset. The latter
   ran all JVM-free suites and skipped only live solver suites. Full QC
   substrate outcome and candidate-stream conformance passed. Relative to
   the M3 close-out, QC implementation files are byte-identical; only the two
   required `input = MonoInstances` backend record fields were added. A clean
   rebuild of `theory_tests` passed all Cv, MF, and registration zero-delta
   checks. No HolRefute source calls an oracle API, and certificate tag-clean
   pins passed.
8. **Tree gates and portability — green.** The required partial full-tree
   build and h4pedant passed. HolRefute remains under `ifdef POLY` in the
   parallel build; the only M4 compile-time change outside guarded
   directories is the portable CoIndDefLib registry, which the full-tree
   build compiled and tested.

## Commands

```sh
(cd src/HolRefute && env HOLSELFTESTLEVEL=2 ./selftest.exe)
(cd src/HolRefute && env -u HOL4_KODKODI -u HOL4_KODKODI_EXEC \
  HOLSELFTESTLEVEL=2 ./selftest.exe)
bin/Holmake -C src/HolRefute/theory_tests clean
env HOLSELFTESTLEVEL=2 bin/Holmake -C src/HolRefute theory-tests
bin/build -t --seq=tools/sequences/upto-parallel
tools/h4pedant/h4pedant --unicodeok src/HolRefute .agent-files
```

The build ended with `Hol built successfully.` The pedant command emitted no
findings.
