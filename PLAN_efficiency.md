# Refute — efficiency fixes: implementation plan

Planned 2026-07-24 against the `nitpick` working tree (post-`/simplify`
sweep). Three findings that the sweep raised and deliberately skipped
because each sits on a trust-critical or result-determining path, where a
faster algorithm has to reproduce an existing invariant exactly rather than
merely be applied. Every line reference below was read at planning time.

## 0. Common constraints

- Gate for each step: `HOLSELFTESTLEVEL=2 Holmake` in `src/HolRefute`.
  Level 2 is not optional — cross-substrate conformance and Cv cleanliness
  only run there. `theory_tests/` must stay green.
- **No behaviour change is intended by any of the three.** Certification
  verdicts, refusal strings, and harvested-theorem sets must be identical
  before and after. Where a detection *order* changes (E1), the change is
  named and pinned by a test rather than left implicit.
- `tools/h4pedant/h4pedant --unicodeok src/HolRefute`; no tabs, no trailing
  whitespace, < 80 columns.

## 1. E1 — `validate_cover` must not materialise the ground domain

**Current shape.** `Refute_Cert.sml:256-275`.

- `ground_patterns` (`:179-184`) builds the full Cartesian product of
  ground patterns for a `CaseShape`.
- Check A (`:260-263`): every supplied branch pattern matches at least one
  ground value, else `"case tree has an extra branch"`.
- Check B (`:264-270`): every ground value is matched by exactly one
  supplied pattern, else `"case tree has a missing branch"` or
  `"case tree has overlapping branches"`.
- Check C (`:271-272`): `validate_term` per branch.

Cost is `|ground(shape)|` to build plus `|ground(shape)| × |branches|` to
check. For an existential over a wide or nested domain that product is the
whole domain — e.g. `char # char` is 65536 patterns built and rescanned per
branch, and the only reason the current selftests do not show it is that
they quantify over small datatypes.

**Replacement: exact counting plus structural disjointness.** A set of
pairwise-disjoint patterns covers a finite domain exactly once iff the sum
of their individual cover-counts equals the domain size. Both quantities
are computable from the shape without enumerating it.

1. `domain_size : CaseShape -> Arbnum.num` — sum over constructors of the
   product of field sizes. Memoise per `validate_cover` call, keyed on the
   shape. **Arbnum, not `int`**: nested character shapes overflow a 63-bit
   fixnum well before they exhaust memory, and a silent wrap here would
   turn a missing branch into a passing certificate.
2. `cover_size : CaseShape -> pattern -> Arbnum.num` —
   `CaseVariable` ↦ `domain_size shape`;
   `CaseConstructor (id, args)` ↦ product of `cover_size` over the zipped
   (field shapes, args); an `id` outside the shape's constructor range, or
   an arity mismatch, raises `"case tree has an extra branch"`.
3. `disjoint : pattern * pattern -> bool` — true iff at some aligned
   position the two patterns carry different constructor ids. Linear in
   pattern size; applied pairwise over branches, and the branch count is
   the case-tree width, not the domain size.
4. `validate_cover` becomes: compute `cover_size` per branch (raising
   "extra branch" as above); check pairwise disjointness, else
   `"case tree has overlapping branches"`; check the sum equals
   `domain_size shape`, else `"case tree has a missing branch"`; then run
   the existing `validate_term` pass (`:271-272`) unchanged.

Record the equivalence argument in a comment on `validate_cover`: patterns
are constructor trees over a finite shape, disjointness makes cover counts
additive, and additivity plus equality-with-total is exactly "every ground
value matched exactly once". This is the load-bearing claim; a reader
should not have to reconstruct it.

**Named behaviour change.** Today check A runs over all branches first,
then check B walks the ground enumeration and reports whichever of
missing/overlapping the *first* offending ground value exhibits — so the
relative priority of those two is an artefact of enumeration order. The
replacement fixes the priority as extra > overlapping > missing. Only one
of the three strings is currently observable in a golden (the existential
replay message `"case tree has a missing branch"`, visible in the
`selftest.sml` narrowing output); that case has no overlap, so the golden
is unaffected. Pin all three explicitly rather than relying on that.

**Tests.** Hand-build case trees that are (a) missing a branch,
(b) overlapping, (c) carrying an out-of-range constructor id, and assert
the exact message for each. Add a certification over an existential whose
domain is large enough that the old enumeration would dominate the run
(`char # char` or deeper) and assert it certifies — this is the test that
would have failed before the change and is the reason the change exists.

**Cleanup.** `ground_patterns` (`:179`) has exactly one caller, `:258`.
Delete it with this change.

## 2. E2 — `close_from` retries every refutation at every leaf

**Current shape.** `Refute_Cert.sml:277-297`. At each leaf, `Lib.get_first`
(`:278-280`) tries `MATCH_ACCEPT_TAC theorem goal` across the entire
refutation list, catching `HOL_ERR` per failure. With n branches the
`STRUCT_CASES_TAC` recursion (`:295-296`) produces n leaves, so the cost is
O(n²) tactic applications, each failure paying exception-driven matching.

**Key fact making this safe.** `validate_cover` has already established, at
`:335`, that the branch patterns are pairwise disjoint and exhaustive.
Therefore at most one refutation can match any leaf: the choice `get_first`
makes is *unique*, not merely first. Narrowing the candidate set cannot
change which theorem closes a goal, so the resulting certificate is
identical, not just equivalent. State this in the comment — it is what
distinguishes this from an ordinary "pick a faster search" change.

**Change.**

1. `close_from` currently receives only `refutations` (`:339`). Pass the
   branch pattern terms alongside them: `branches` already carries the
   pattern term at `#2` (see its use at `:271` and `:336`), so the call
   site at `:343` can zip them into `(pattern_term, theorem)` pairs.
2. Build, once per `prove_neg` existential node, a `Redblackmap` from the
   head-constant name of each pattern term
   (`boolSyntax.strip_comb` + `Term.dest_thy_const`) to its refutation.
3. At a leaf, take the head constructor of the goal conclusion and look it
   up.
4. **Keep the linear scan as a fallback** when the lookup misses. Leaves
   can be split more finely than the patterns (the recursion at `:295`
   splits on the first splittable free variable, not on the pattern
   structure), and a pattern need not be headed by a constructor. The
   fallback guarantees no case that certifies today stops certifying.
5. `MATCH_ACCEPT_TAC` remains the closer; only the candidate set shrinks.

**Tests.** Certify an existential over a datatype with at least eight
constructors and assert the certificate still has no hypotheses (the
existing check at `:360`). Add a case whose branch patterns are nested two
constructors deep, exercising the fallback path.

## 3. E3 — harvest session index rebuilt in full on every delete or replace

**Current shape.** `Refute_ModelFinder_HOL.sml`.

- `rebuild_harvest_session_index` (`:1874-1878`) folds the whole
  `harvest_binding_index` into a fresh `harvest_session_index`.
- It is called from `remove_harvest_binding` (`:1906`),
  `remove_harvest_theory` (`:1923`), and `note_harvest_binding` when the
  binding is a replacement (`:1943`).
- `harvest_db_hook` (`:1968`) routes `UpdBinding` through remove-then-add
  (`:1983-1984`) and `DelBinding` through remove (`:1989`).
  `index_harvest_theory` (`:1948`) does `remove_harvest_theory` followed by
  one `note_harvest_binding` per theorem, so a single `TheoryLoaded` costs
  one full rebuild plus one more per replaced binding.
- Net: k deletes or updates against an index of n bindings cost O(k·n),
  and the deltas arrive in bursts during ordinary script execution.

**Why the rebuild exists.** The session index aggregates per-operator
`theorem_theories` / `constant_theories` string lists (`:1741-1744`).
Removing one binding cannot be undone by subtraction without knowing
whether some other binding still contributes the same theory. The full
rebuild recomputes from the authoritative `harvest_binding_index` and is
therefore self-healing: any drift is erased on every delete.

**E3-D1 — defer the rebuild; do not make it incremental.**

- Add `harvest_session_index_stale : bool ref`. The three call sites set it
  instead of rebuilding.
- `harvest_session_index` has exactly **one** read site,
  `harvest_index_entry` (`:2626-2629`). Rebuild there if stale, then clear
  the flag. The single reader is what makes this change small and total.
- The pure-add path (`:1944-1945`) may keep updating the index directly,
  but must not clear the flag.
- This collapses a burst of k deltas into one rebuild at the next query and
  preserves the invariant *exactly*, because the rebuild function itself is
  unchanged. There is no new invariant to prove.
- **Rejected alternative:** reference-counted incremental removal, i.e. a
  per-(operator, theory) multiplicity table so deletes can decrement.
  Asymptotically better when reads and writes alternate 1:1, but it
  replaces a self-healing recomputation with a maintained invariant whose
  failure mode is a stale index that silently changes which theorems the
  model finder harvests — a wrong *answer*, not a slow one. Revisit only if
  profiling shows genuinely alternating read/write traffic.

**Latent inconsistency to settle in the same change.** `add_string` and
`add_type_operator` (`:1789-1796`) append, so the pure-add path accumulates
`theorem_theories` in binding-insertion order, whereas a rebuild
accumulates in `KNametab.fold` (key) order. The two paths can therefore
produce different list orders *today*, and deferring the rebuild changes
which path a given state was reached by. Since `indexed_harvest_theories`
(`:2636-2651`) folds these lists into the theory scan order, the order is
observable in which theorems get harvested first. Pin one order — sort at
construction is the simpler choice — and add a selftest asserting that the
index after three incremental `note_harvest_binding` calls equals the index
after a forced rebuild of the same bindings.

Once the order is pinned, replace the `values @ [value]` appends with cons
plus a single reverse: the current form is O(n) per insert, making
per-operator list construction quadratic.

**Tests.** The existing instrumentation pins must be unchanged:
`harvest_index_theory_scan_count` and `harvest_index_theory_scan_theories`
(`:1769-1770`), and the two deliberately-zero counters at `:1774-1775`.
Add `harvest_session_rebuild_count`, assert that k deletes followed by one
query trigger exactly one rebuild, and assert the resulting index is equal
to the eagerly-rebuilt one.

## 4. Order and gating

E1, then E2, then E3. E2's uniqueness argument depends on E1's disjointness
check existing and being tested, so they are not independent; E3 touches a
different module and can land in either position. Each is its own commit
with the level-2 gate green before the next starts.

## 5. Exit criteria

1. `validate_cover` no longer enumerates the ground domain, and
   `ground_patterns` is deleted.
2. An existential certification over `char # char` (or wider) certifies
   within the ordinary selftest budget.
3. `close_from`'s candidate set is a single lookup in the common case, with
   the linear scan retained only as a miss fallback.
4. k harvest deltas followed by one query trigger exactly one rebuild, and
   the per-operator theory list order is pinned by a test.
5. `HOLSELFTESTLEVEL=2 Holmake` green including `theory_tests/`; h4pedant
   clean.
6. No golden output in `selftest.sml` changes except newly added cases.
