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

## Spec supersessions

- **`total` superseded by `first_completion` (TASK_15, TASK_20).** M5-D3
  requires "`total`-style minimal completion". `TASK_15` steps 2 and 6 went
  further and named the `total` primitive itself (Engine 27-29), predicting
  TASK_20 would call it for grounding. It cannot be called: upstream relies
  on Haskell's laziness to make `head . total` cost a single completion,
  whereas a strict transliteration materialises the entire Cartesian
  product first — the same "Poly/ML is strict, the Haskell trick does not
  port directly" rule that `TASK_15` step 4 already applies to the `treeOf`
  spine walks. TASK_20's grounding therefore uses
  `Refute_Narrow.first_completion`, emitted into generated native code at
  `Refute_Extract.sml:4139`, and M5-D3 is met in substance.
  `total` is consequently not part of the engine: it is transliterated in
  `selftest.sml` as `all_completions`, serving as the reference that
  `first_completion` is checked against. `TASK_15`'s acceptance criterion
  "…and `total` in `Refute_Narrow.sml`" is superseded on that basis; its
  unit-test requirement (§11.1, "`total` grounding") stands unchanged and
  is met by `narrowing_total_grounding`, which now also pins the agreement
  between the two.

  Process note: this drifted because the later task replaced the earlier
  task's named mechanism without anything prompting a re-read of the
  earlier task's acceptance criterion, which stayed literally true (the
  function existed and was tested) while its stated purpose had lapsed.

- **Ten further `Refute_Narrow` vestiges deleted.** A reachability sweep of
  the same kind over the rest of the module found ten bindings with no
  production consumer, reached only from `selftest.sml`:
  `alternative_id`, `exact_term`, `derive_shape`, `exact_alternative_term`,
  `term_of_ground`, `minimal_term`, `refute_plain`, `search_plain`,
  `tree_of_types`, and `eval_finite_functions`, plus the `shape_result`
  (`NarrowingShape`/`Inapplicable`), `plain_search_result`
  (`PlainFound`/`PlainSearchExhausted`), and `plain_test` declarations and
  the `dest_type` helper that only they used. Each had been superseded:
  reconstruction and the depth loop now live in `Refute_Extract`'s emitted
  code and the QC scheduler, `refute_plain` is `refute_plain_avoiding` with
  a trivial accept, and `eval_finite_functions` is a domain-inferring
  wrapper of `eval_finite_functions_as`.

  Three of them (`refute_plain`, `search_plain`, `eval_finite_functions`)
  carried comments describing them as the upstream `Narrowing_Engine`
  spelling. That is not a reason to retain them: there is no upstream sync
  process, no vendored Haskell in the tree, and the committed
  documentation does not present HolRefute as a port, so the port audit
  trail is carried by the citation comments on the *live* code
  (`Refute_Narrow.sml` on `new`, `first_completion`, and `refute_from`) and
  by the tests, not by unused twins. `exampleOf` remains as a deliberate
  two-line alias with its own comment; it is a one-off, not a policy.

  Selftest coverage was preserved by re-pointing the assertions at the live
  entry points — `refute_plain_avoiding` with `accept = fn _ => fn _ =>
  true`, `eval_finite_functions_as` with the explicit function type,
  `shape_of` under `ShapeFailure` plus `inapplicable_message` (which is
  what production does), `tree_of` over `shape_of`, and `#id`/`#exact` of
  `alternative_of`. Three assertions were dropped as genuinely lost
  coverage of deleted behaviour: `term_of_ground`'s two reconstruction
  checks, and `plain_depth_retry`, whose depth loop the QC scheduler
  subsumed and whose behaviour the end-to-end narrowing examples cover.
  `narrowing_minimal_completion_pins` now pins that a minimal completion is
  ground — including for `char # char # char`, which must not be reached by
  enumeration — rather than pinning its reconstructed HOL term.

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
