# M3 research: nitpick_scope.ML / nitpick_rep.ML / nitpick_nut.ML

*Date: 2026-07-16. Method: complete line-by-line read of
`.agent-files/source/nitpick_scope.ML` (531 lines),
`.agent-files/source/nitpick_rep.ML` (315 lines),
`.agent-files/source/nitpick_nut.ML` (1202 lines), plus the callers in
`.agent-files/source/nitpick.ML` (999 lines) and targeted verification
of every helper these files import from `nitpick_util.ML`,
`nitpick_hol.ML`, `nitpick_peephole.ML`, and `nitpick_commands.ML`.
All line references resolve against the `.agent-files/source/` copies
(Isabelle2025-2). Baseline treated as verified:
`research/nitpick-implementation.md`, `PLAN.md` §2.2 items 3–5, §4.
Anything not directly read is explicitly marked unverified.*

## Contents

1. [Scope data structures](#1-scope-data-structures)
2. [Scope enumeration algorithm](#2-scope-enumeration-algorithm)
3. [M3 without nitpick_mono — the critical analysis](#3-m3-without-nitpick_mono)
4. [Reps](#4-reps)
5. [Nut IR and the term→nut translation](#5-nut-ir)
6. [The rep-assignment pass (`choose_reps_in_nut`)](#6-rep-assignment-pass)
7. [The renaming pass and the full pipeline order](#7-renaming-pass-and-pipeline-order)
8. [Sound vs unsound problem variants at this layer](#8-sound-vs-unsound)
9. [Type-class/sort-specific vs HOL4-mappable](#9-hol4-mapping)
10. [Open design questions (owner-decision candidates)](#10-open-design-questions)

---

## 1. Scope data structures

### 1.1 `constr_spec` (scope.ML:65–71)

```sml
type constr_spec =
  {const: string * typ,     (* constructor name & type *)
   delta: int,              (* start of the constructor's atom sub-range *)
   epsilon: int,            (* end (exclusive) of the sub-range *)
   exclusive: bool,         (* the range [delta,epsilon) holds ONLY this
                               constructor's values *)
   explicit_max: int,       (* user "max" option for this constructor;
                               ~1 = none (constr_max, scope.ML:304) *)
   total: bool}             (* every atom in [delta,epsilon) IS a value of
                               this constructor (surjective onto range) *)
```

Meaning: within a datatype of cardinality `card` occupying atoms
`[j0, j0+card)` (j0 from the offset table), constructor `C`'s
constructed values live in atom indices `[j0+delta, j0+epsilon)`.
`exclusive`/`total` license stronger Kodkod axioms (exact partition
instead of subset constraints) in `nitpick_kodkod.ML`. Computed by
`add_constr_spec` (scope.ML:397–436), see §2.6.

### 1.2 `data_type_spec` (scope.ML:73–81)

```sml
type data_type_spec =
  {typ: typ,                (* the (boxed/binarized) datatype *)
   card: int,               (* its cardinality in this scope *)
   co: bool,                (* is_codatatype (scope.ML:450) *)
   self_rec: bool,          (* has a self-recursive constructor (455) *)
   complete: bool * bool,   (* (facto=false, facto=true): the card covers
                               ALL values of the type — has_exact_card *)
   concrete: bool * bool,   (* every constructor argument domain is exact
                               (i.e. no unrepresentable values feed in) *)
   deep: bool,              (* member of deep_dataTs: occurs with selectors
                               in the problem, needs SUA axioms (449) *)
   constrs: constr_spec list}
```

The two booleans of `complete`/`concrete` are indexed by `facto`
("finitized actually"): component selected by `fun_from_pair … facto`
(scope.ML:118,127; `pair_from_fun`/`fun_from_pair` are
nitpick_util.ML:97–98). `facto=true` means "counting finitizable
datatypes as finite" — `has_exact_card` (scope.ML:438–443) passes
`finitizable_dataTs` to `bounded_exact_card_of_type`
(nitpick_hol.ML:1059–1103), which treats those types' assigned cards as
exact (raise-SAME→lookup path at hol.ML:1065–1066, 1101–1102).

- `is_complete_type`/`is_concrete_type`/`is_exact_type`
  (scope.ML:110–130) lift the per-datatype flags through type
  structure: `T1→T2` complete iff `T1` concrete and `T2` complete;
  concrete iff `T1` complete and `T2` concrete; `prod` pointwise;
  `set T'` complete iff `T'` concrete (and vice versa); non-datatypes
  default to true (`handle Option.Option => true`, scope.ML:119,128);
  integer-like and bit types are never complete (scope.ML:117).
  "Complete" ⇒ universal quantification over the type is exact;
  "concrete" ⇒ every represented value is a real value (equality is
  exact). These feed directly into `choose_reps_in_nut` (§8).
- `data_type_spec_from_scope_descriptor` (scope.ML:445–476) builds the
  record: `deep` = membership in `deep_dataTs` (449); `co` =
  `is_codatatype` (450); constructors from
  `binarized_and_boxed_data_type_constrs` (451; hol.ML:1000–1002 —
  constructors with argument types boxed in `InConstr` mode and
  binarized if requested); `self_recs` via
  `is_self_recursive_constr_type` (452; defined scope.ML:301–302: some
  binder type contains the body type as a subtype); `is_complete facto`
  = `has_exact_card … T` (456–457); `is_concrete facto` = word type, or
  all types feeding any constructor's (curried) arguments have exact
  card (458–464 — carries an explicit source FIXME at 460–461:
  "looks wrong; other types than just functions might be abstract.
  'is_complete' is also suspicious"; port bug-for-bug and keep the
  comment).

### 1.3 `scope` (scope.ML:83–90)

```sml
type scope =
  {hol_ctxt: hol_context,
   binarize: bool,                 (* nat/int → word encoding on? *)
   card_assigns: (typ * int) list, (* EVERY ground type ↦ concrete card *)
   bits: int,                      (* binary-int bit width; 0 = unary *)
   bisim_depth: int,               (* codata bisimilarity depth; ~1 = off *)
   data_types: data_type_spec list,
   ofs: int Typtab.table}          (* type ↦ first atom index (offset) *)
```

Built by `scope_from_descriptor` (scope.ML:478–494):

- `data_types`: one spec per `card_assigns` entry satisfying
  `is_data_type ctxt` (484; hol.ML:724–728 — any raw typedef,
  registered codatatype/frac type, `ind`, or quotient type that is not
  interpreted; note TFrees are *not* data types).
- `bits` = card of `signed_bit` − 1, else card of `unsigned_bit`, else
  0 (485–488). The `iter`, `bits`, `bisim_depth` user ranges enter the
  scope **as cardinalities of special types** in `card_assigns`
  (`unsigned_bit`, `signed_bit`, iterator types, `bisim_iterator`) via
  `block_for_type` (§2.2), then get read back out here.
- `bisim_depth` = card of `bisim_iterator` − 1 (489; `card_of_type`
  returns 0 for an absent `bisim_iterator`, hol.ML:1028, so absent ⇒
  −1 = disabled).
- `ofs` = `offset_table_for_card_assigns` (378–392): allocates atom
  offsets left-to-right through `card_assigns`. Rules: types with
  `k = 1` and `is_asymmetric_non_data_type` types (iterator, integer,
  bit types — scope.ML:97–98) get **no entry** (they fall back to the
  `dummyT` default offset); datatypes with >1 constructor get a fresh
  disjoint range `[next, next+k)` (384–386); all other types **share**
  one offset per cardinality (a `reusable` assoc list, 388–391); the
  `dummyT` entry gets the final `next` (380). `offset_of_type`
  (132–135) reads it with the `dummyT` fallback. Consequence: `bool`,
  `prop`, `nat`, `int` (never ground types / asymmetric —
  hol.ML:2396–2414 excludes bool/prop and decomposes fun/prod/set) all
  live at the shared default offset, which `nitpick.ML:469–474`
  enforces as `main_j0` (`nat_j0 = main_j0 andalso int_j0 = main_j0`
  or `BAD`). Sharing atoms across asymmetric types is sound because
  their atoms have fixed interpretations (no symmetry to break).

Helper accessors: `data_type_spec` (100–101, linear find by typ),
`constr_spec` (103–108, find by name + body type across all specs,
raising `TERM` if absent), `spec_of_type` (137–139: `(card, offset)`
pair, card −1 if unknown).

Scope comparison: `scopes_equivalent` (215–216) — equal `data_types`
and `card_assigns` (used at nitpick.ML:736–742 to pair a sound problem
with its unsound pendant and at nitpick.ML:860–861 for counting);
`scope_less_eq` (218–219) — pointwise ≤ on cardinalities (used at
nitpick.ML:454 to skip supersets of scopes already proved too big).

---

## 2. Scope enumeration algorithm

Entry point `all_scopes` (scope.ML:509–529), called once from
`nitpick.ML:886–889`:

```sml
all_scopes hol_ctxt binarize cards_assigns maxes_assigns iters_assigns
           bitss bisim_depths mono_Ts nonmono_Ts deep_dataTs
           finitizable_dataTs
  : int * scope list        (* (number skipped, ordered scopes) *)
```

Inputs: `cards_assigns : (typ option * int list) list` — per-type
cardinality candidate lists with a `NONE` default row (default `1-10`,
looked up by `triple_lookup`/`type_match`, util.ML:207–211);
`maxes_assigns`/`iters_assigns` the same keyed on constants; `bitss`,
`bisim_depths` plain int lists (defaults `1-10` and `9` per the
baseline); `mono_Ts`/`nonmono_Ts` the monotonicity partition of all
ground types; `deep_dataTs`/`finitizable_dataTs` from `nitpick.ML`.

### 2.1 Step 0 — boxing repair (scope.ML:496–504, 513–514)

`repair_cards_assigns_wrt_boxing_etc thy mono_Ts cards_assigns`:
every *explicit* user card row for a function or pair type is replaced
by rows for all **matching types occurring in `mono_Ts`** (via
`type_match`) — because boxing may have turned `'a ⇒ 'b` into
`('a,'b) fun_box`, the user's row must be re-targeted at the actual
ground type. `NONE` rows pass through. Quirk worth noting: only
`mono_Ts` is scanned; a user card row for a fun/pair type that ends up
nonmonotonic is silently dropped by this step (the type then matches
its own row via `type_match` in `lookup_type_ints_assign` only if the
row's type literally matches the post-boxing type). In practice boxed
types are `fun_box`/`pair_box` datatypes, which are fundamentally
monotonic (see §3.1) so they are in `mono_Ts`.

### 2.2 Step 1 — blocks (scope.ML:92–95, 245–282)

```sml
datatype row_kind = Card of typ | Max of string * typ   (* :92 *)
type row = row_kind * int list                          (* :94 *)
type block = row list                                   (* :95 *)
```

A **row** is one dimension with its candidate value list; a **block**
is a set of rows that vary **together** (one shared column index). A
**combination** picks one column per block.

`block_for_type` (251–273) builds the rows for one type:

- `unsigned_bit` ⇒ `[(Card, map (min 31 ∘ max 1) bitss)]` (254–255;
  `max_bits = 31`, the Kodkod limit, :249);
  `signed_bit` ⇒ same +1 (256–257).
- `unsigned_bit word` / `signed_bit word` ⇒ card rows copied from the
  `nat`/`int` card assignment (258–261).
- `bisim_iterator` ⇒ `[(Card, map (λd. max 0 d + 1) bisim_depths)]`
  (262–263).
- fixpoint-iterator types (unrolling depth carriers, recognized by
  their `lfp$`/`gfp$` name prefix, hol.ML:495–504) ⇒ card = iter+1
  from `iters_assigns` keyed on the underlying predicate constant
  (265–268).
- **everything else** (the M3 case): one `Card` row from
  `cards_assigns` (values clamped ≥ 1, :236), plus — iff the type has
  ≥ 2 constructors — one `Max` row per constructor that has an entry
  in `maxes_assigns` (`row_for_constr`, 245–247; types with exactly one
  constructor get no Max rows, 271–273).

`blocks_for_types` (275–282):

```sml
val mono_block = maps block_for mono_Ts        (* ONE block, all rows *)
val nonmono_blocks = map block_for nonmono_Ts  (* one block PER type  *)
in mono_block :: nonmono_blocks end
```

**This is the entire mono mechanism at the scope layer**: all
monotonic types are fused into a single block, so their cardinalities
move in lockstep (same column index) instead of contributing a
Cartesian factor each. Nonmonotonic types each contribute a factor.

### 2.3 Step 2 — combination enumeration + cost ordering (scope.ML:284–299, 518–520)

`rank_of_block` (221–223) = max row length in the block, min 1 (an
empty mono block has rank 1 — the empty-block combination is a no-op).
`all = all_combinations_ordered_smartly (map (rpair 0) ranks)` (519):
`all_combinations` (util.ML:185 over `n_fold_cartesian_product`,
util.ML:169–172) enumerates all column-index tuples
`[0..rank_i−1] × …`; then each tuple is ordered by the **cost**
function (scope.ML:287–299):

```sml
val sync_threshold = 5              (* :284 *)
val linearity = 5                   (* :285 *)
fun cost [] = 0
  | cost [k] = k
  | cost (k :: ks) =
    if k < sync_threshold andalso forall (curry (op =) k) ks then
      k - sync_threshold            (* all-equal small tuples: negative *)
    else
      k :: ks |> map (fn k => (k + linearity) * (k + linearity))
              |> Integer.sum        (* Σ (k_i + 5)²  otherwise *)
```

sorted ascending by `int_ord` (298). Note the cost is over **column
indices** (0-based positions in the candidate lists), not the card
values themselves; with the default `1-10` range, column `j` = card
`j+1`. Effect: fully synchronized tuples `(k,…,k)` with `k < 5` come
first (cost `k−5 ∈ [−5,−1]`), then everything else in increasing
sum-of-squares — i.e. small, balanced scopes first; a lone big
dimension is penalized quadratically.

### 2.4 Step 3 — truncation (scope.ML:506–507, 520–528)

`max_scopes = 5000` (:506): only `take max_scopes all` proceeds; the
count of dropped tuples is returned as `skipped` (525) and reported by
`nitpick.ML:890–894` ("Skipping N scopes. (Consider using \"mono\" or
\"merge_type_vars\" to prevent this.)"). After descriptor construction
the list is `distinct (op =)` iff its length ≤
`distinct_threshold = 1000` (:507, 526) — descriptors can coincide
after repair, and dedup is skipped on big lists purely for speed.

### 2.5 Step 4 — descriptor construction + repair (scope.ML:306–376)

```sml
type scope_desc = (typ * int) list * ((string * typ) * int) list  (* :306 *)
```

`scope_descriptor_from_combination` (364–376): for each block, project
every row of that block onto the chosen column (`project_block`/
`project_row`, 225–228 — a row shorter than the column index clamps to
its last element, and an empty row yields `[1]`, the "desperate
measure" fallback), fold rows into `(card_assigns, max_assigns)`
(`scope_descriptor_from_block`/`add_row_to_scope_descriptor`, 356–362),
then:

**Cardinality repair** — `repair_card_assigns` (328–341). Processes
`rev card_assigns` right-to-left, accumulating `seen`:

- A type at card 0 kills the scope (`NONE`, :331 — can only arise via
  the repair decrement below).
- For the candidate `(T, k)::seen`,
  `is_surely_inconsistent_scope_description` (323–326) checks each
  seen datatype: `is_surely_inconsistent_card_assign` (308–321)
  computes, per constructor, `dom_cards` = product of
  `bounded_card_of_type k ~1 card_assigns` over the constructor's
  binder types (hol.ML:1031–1056; bound `max = k`, default `~1` ⇒
  exact-or-raise), caps each by its `explicit_max`
  (`effective_max`, 318–319), and sums. If `Σ min(dom_card_i, max_i)
  < k` the datatype **cannot be populated to card k** — inconsistent.
- On inconsistency (or failure deeper in), the current `k` is
  **decremented** and retried (`handle SAME () => aux seen
  ((T, k - 1) :: rest)`, :340); reaching 0 discards the scope. So the
  repair is: *reduce the offending datatype's cardinality to the
  largest consistent value ≤ requested; drop the scope if none.*
  Example: `card unit = 3` repairs to 1; `card ('a×'a) = 10` with
  `card 'a = 2` (as a datatype via `pair_box`) repairs to 4.

**Iterator repair** — `repair_iterator_assign` (343–354): the
`bisim_iterator` card is capped at the sum of all codatatype cards
(345–347 — no point unwinding bisimulation deeper than the total
codata universe); an fp-iterator's card is capped by
`bounded_card_of_type` of the tuple of its type arguments (348–351).

Finally `scope_from_descriptor` (§1.3) builds the `scope` record for
each surviving descriptor (521–528).

### 2.6 Constructor spec computation (scope.ML:394–436, 467–472)

Inside `data_type_spec_from_scope_descriptor`, constructors are sorted
self-recursive-first (`sort (bool_ord o swap o apply2 fst)`, :472) and
folded with `add_constr_spec` (397–436), which allocates the
delta/epsilon ranges. `fold_rev` means atoms are allocated starting
from the *last* element of the sorted list (non-recursive constructors
first). The cases, in order:

1. `explicit_max = 0` (404–407): empty range at the next free delta;
   `exclusive = true, total = false` — constructor forbidden.
2. Datatype has self-recursive constructors (`num_self_recs > 0`,
   408–424): the classic list/tree layout is attempted — if there is
   exactly one non-self-recursive constructor and it landed at
   `{delta=0, epsilon=1, exclusive=true}` (i.e. it is nullary-ish:
   `domain_card 2 card_assigns T = 1`, 417 — `domain_card` (394–395)
   is the product of bounded binder-type cards), the self-recursive
   constructor gets `{delta=1, epsilon=card,
   exclusive = (num_self_recs = 1), total=false}` (412–414), and the
   non-recursive one `{delta=0, epsilon=1, exclusive=acyclic,
   total=acyclic}` (418) where `acyclic = not co` (:470). Any
   mismatch falls through (`SAME`) to the pessimistic
   `{delta=0, epsilon=card, exclusive=false, total=false}` (423–424).
3. No self-recursion and `card = sum_dom_cards (card+1)` (425–429):
   the constructors *exactly* tile the type — each constructor gets a
   consecutive range of width `domain_card card` with
   `exclusive = total = true` (enables exact per-constructor
   encodings, e.g. products/enums).
4. Otherwise (430–432): `{delta=0, epsilon=card,
   exclusive = (only constructor), total=false}`.

---

## 3. M3 without nitpick_mono

### 3.1 Where mono results come from (nitpick.ML:342–404)

The partition `(mono_Ts, nonmono_Ts)` (nitpick.ML:395) is
`List.partition is_type_monotonic all_Ts`, where
(nitpick.ML:368–373):

```sml
fun is_type_monotonic T =
  unique_scope orelse                      (* all card ranges singleton *)
  case triple_lookup (type_match thy) monos T of
    SOME (SOME b) => b                     (* user override *)
  | _ => is_type_fundamentally_monotonic T orelse
         is_type_actually_monotonic T      (* ← the only mono-calculus call *)
```

- `unique_scope` (nitpick.ML:342): every card list has length 1 —
  then everything is one block trivially (a single scope).
- `is_type_fundamentally_monotonic` (nitpick.ML:356–359): **no
  calculus needed** —
  `(is_data_type ctxt T andalso not (is_quot_type ctxt T) andalso
  (not (is_pure_typedef ctxt T) orelse is_univ_typedef ctxt T)) orelse
  is_number_type ctxt T orelse is_bit_type T`. I.e. *datatypes
  (including codatatypes, records, `fun_box`/`pair_box`, `word`),
  numbers (nat/int/frac/iterators/words — hol.ML:508–521), and bit
  types are monotonic by construction* — this is where Isabelle
  exploits "datatypes are fundamentally monotonic" without the
  calculus. Only quotient types and non-universal pure typedefs are
  excluded from the shortcut.
- `is_type_actually_monotonic` (nitpick.ML:360–363) =
  `Nitpick_Mono.formulas_monotonic` under `tac_timeout`, timeout ⇒
  false. **This is the only entry point into nitpick_mono from the
  scope pipeline.** In practice it decides the fate of **atomic type
  variables (TFrees)** and of pure typedefs/quotients — nothing else
  reaches it. (TFrees fall into the `_ => insert` case of
  `add_ground_types`, hol.ML:2413, so they are ground types needing
  cards, and `is_data_type` never matches a TFree, hol.ML:724–728.)
- Second consumer, easy to miss: `is_type_kind_of_monotonic`
  (nitpick.ML:364–367) feeds `is_shallow_data_type_finitizable` /
  `finitizable_dataTs` (nitpick.ML:374–381, 408–412). There is no
  function named `is_shallow` or `should_finitize` in this codebase;
  the shallow/deep split is `is_data_type_deep` (nitpick.ML:382–384:
  unit, nat, word types, or any type appearing as a selector domain)
  partitioning `all_Ts` at nitpick.ML:405–407. Without the calculus
  and with the default `finitize = smart` (no user entries),
  `is_type_kind_of_monotonic` = false ⇒ `finitizable_dataTs = []`,
  which is exactly the sound degenerate default: `facto` lookups then
  behave identically to non-facto, and `sound_finitizes =
  none_true finitizes` (nitpick.ML:336) stays true, so verdicts are
  unaffected.
- Third consumer: the verbose "passed the monotonicity test" message
  (nitpick.ML:343–355, 396–404) — cosmetic.

### 3.2 What happens with mono absent/false for all types

If M3 stubs `is_type_actually_monotonic = false` (returning false is
*always* safe — it can only move types from the shared block to their
own block):

- Code path: unchanged — `blocks_for_types` still builds
  `mono_block :: nonmono_blocks`; `mono_Ts` still contains all
  fundamentally monotonic types; only TFrees (and pure
  typedefs/quotients, which M3 need not support) migrate to
  `nonmono_Ts`.
- The mono block is **not** "max card only": it is still enumerated
  over all its columns, just synchronized. Scope count =
  `Π_blocks rank ≈ range_len^(1 + #nonmono_types)` (the `1` is the
  shared mono block; if `mono_Ts = []` the empty block has rank 1 and
  contributes factor 1, scope.ML:221–223).
- Soundness: **mono affects completeness only, never soundness.** A
  genuine model is a model of the sound Kodkod problem at fixed
  cardinalities regardless of how the scope was chosen; the
  genuineness formula (nitpick.ML:629–631) does not mention `mono`,
  and even a user-forced `mono := true` does not downgrade the
  verdict. Wrongly treating a type as monotonic can only cause missed
  counterexamples (the cex may exist only at an asymmetric card tuple
  the synchronized block never visits). `unique_scope` (all-singleton
  ranges ⇒ everything mono) confirms Isabelle itself accepts this.

### 3.3 Blowup quantification for the M3 acceptance corpus

Default card range `1-10` (rank 10 per Card row). Counting scope
descriptors before repair/dedup (each scope then yields up to 2 Kodkod
problems — sound + unsound — batched 50 per Kodkodi run,
nitpick.ML:822–826, 926):

| Goal shape (ground types) | full mono (M4) | (c) fundamental-mono only | (b) no mono at all |
|---|---|---|---|
| 1 tyvar + 1 datatype + nat (e.g. `REVERSE xs = xs`: `'a`, `'a list`, num) | 10 | 10·10 = 100 | 10³ = 1000 |
| 2 tyvars + 2 datatypes (task's example) | 10 | 10·10² = 1000 | 10⁴ = 10000 → truncated to 5000, `skipped = 5000` |
| 2 tyvars, card 1-10, no datatypes | 10 | 10² = 100 | 10² = 100 |

(Under (c), the mono block still contributes one rank-10 factor
whenever any datatype/number type is present.) The cost ordering makes
the truncation benign in practice: synchronized tuples of card ≤ 5
sort first (§2.3), and classic counterexamples live at cards 2–4, so
even the 5000-truncated case examines the useful region first. The
cost, however, of (b)/(c) versus full mono is ~100–1000× more Kodkod
problems *when no cex exists* (the "none" verdict must exhaust all
scopes) — that is the real M4 motivation.

### 3.4 Owner-decision framing (flagged for the plan)

Options for M3 scope strategy, in decreasing recommendation order:

- **(c) datatype-only mono shortcut (recommended)**: port
  `is_type_fundamentally_monotonic` verbatim (it needs only
  TypeBase-level recognizers, no calculus), stub
  `is_type_actually_monotonic = false` and
  `is_type_kind_of_monotonic = false` (⇒ `finitizable_dataTs = []`).
  Sound; exactly Isabelle's behavior when the calculus times out on
  every type; tyvars are the only extra Cartesian factors. This is
  verified to be the code path Isabelle already exercises (timeout ⇒
  false, nitpick.ML:363).
- **(a) all-types-one-block-maximal**: additionally treat TFrees as
  monotonic (e.g. default `mono := SOME true`, which is literally what
  Auto_Try mode does — nitpick_commands.ML:230). Sound (no verdict
  impact, §3.2) but incomplete: misses cexes requiring asymmetric
  cards (e.g. an axiom forcing `|'b| = 1` while the cex needs
  `|'a| = 3`). Note Auto_Try pairs this with range caps of 6
  (nitpick_commands.ML:32, 223). Acceptable as a *fast mode*, not as
  the default.
- **(b) full Cartesian product with cost ordering**: stub *everything*
  nonmono. Strictly worse than (c) — datatype monotonicity is free —
  but also sound, and the simplest to implement. Fallback if the
  fundamental-mono recognizers prove hard to port early.

None of the options is unsound; the decision trades scope-space
coverage per unit time. The `skipped > 0` warning (nitpick.ML:890–894)
should be kept so truncation is visible.

---

## 4. Reps

### 4.1 The `rep` datatype (rep.ML:67–74)

```sml
datatype rep =
  Any |                  (* placeholder before rep assignment *)
  Formula of polarity |  (* Kodkod formula; polarity Pos/Neg/Neut *)
  Atom of int * int |    (* (k, j0): one atom out of k, offset j0 *)
  Struct of rep list |   (* tuple, concatenated columns *)
  Vect of int * rep |    (* function as k-vector of range reps *)
  Func of rep * rep |    (* function as a Kodkod relation (graph) *)
  Opt of rep             (* partial/three-valued version of rep *)
```

`polarity = Pos | Neg | Neut` (util.ML:80; `flip_polarity`
util.ML:241–243). A `Formula Pos` may only be used where making the
formula *false* when unknown is sound (positive occurrence), `Neg`
dually, `Neut` is exact. `flip_rep_polarity` (rep.ML:163–165) flips
through `Func` ranges. `Opt R`: the value may be
unknown/unrepresentable — for `Func` this is encoded on the *range*
(`is_opt_rep`, rep.ML:104–106, looks through `Func` to the range).

Exception `REP of string * rep list` (:76). Printer syntax (:82–96):
`X`, `F+/F-/F=`, `A k[@j0]`, `[R,…]`, `k x R`, `R1 => R2`, `R?`.

### 4.2 Cardinality/arity arithmetic

- `card_of_rep` (108–115): Formula ⇒ 2, Atom(k,_) ⇒ k, Struct ⇒
  product, `Vect (k,R)` ⇒ `card R ^ k`, `Func (R1,R2)` ⇒
  `card R2 ^ card R1` (`reasonable_power`, util.ML:105–120, guards
  exponent ≤ 16384), Opt transparent, Any raises.
- `arity_of_rep` (117–123): Formula 0, Atom 1, Struct = sum,
  `Vect (k,R)` = `k·arity R`, Func = sum, Opt transparent. This is
  the arity of the Kodkod relation representing the value.
- `min_univ_card_of_rep` (125–134): `Atom (k,j0)` needs `k+j0+1`
  atoms; others fold max. Used by `nitpick.ML:488–490` to size the
  Kodkod universe.
- `atom_schema_of_rep` (288–296): the flat column list
  `(k, j0) list` — Atom yields `[x]`, Struct concatenates, `Vect
  (k,R)` replicates R's schema k times (`replicate_list`,
  util.ML:144–145), Func concatenates domain++range schemas, Formula
  is empty. **This is what drives Kodkod relation declarations**: a
  free/const name with rep R becomes an `arity_of_rep R`-ary relation
  whose i-th column ranges over the schema's i-th `(k, j0)` atom
  interval (consumed by `bound_for_plain_rel`/`bound_for_sel_rel` in
  nitpick_kodkod.ML — outside this report's files).
  `type_schema_of_rep` (298–310) is the parallel per-column HOL-type
  list (used when splitting an n-ary name into unary FreeRels, §7).
  `all_combinations_for_rep` (312) enumerates all column tuples.
- `is_one_rep` (136–139): Atom/Struct/Vect — reps whose relation
  holds exactly one tuple ("one" multiplicity in Kodkod);
  `is_lone_rep` (141–142) additionally Opt of those ("lone" = at most
  one).

### 4.3 Structural helpers

- `dest_Func` (144–145), `binder_reps`/`body_rep` (157–161).
- `lazy_range_rep ofs T ran_card R` (147–155): the range rep of an
  application — Vect/Func destructure; `Opt` recurses; an `Atom (1,_)`
  function collapses to `Atom (1, ofs T2)`; a general `Atom` function
  yields `Atom (ran_card(), ofs T2)` (the lazy thunk avoids computing
  huge cards needlessly).
- `one_rep ofs T R` (167–172): flatten to a one-tuple rep — Opt
  stripped, Formula/other become `Atom (card_of_rep R, ofs T)`.
- `optable_rep` (174–178): descend through `Func` ranges (and `set`)
  and apply `one_rep` at the tip — i.e. the largest rep that can be
  soundly wrapped in Opt; `opt_rep` (180–184) = `Opt` of that at the
  range; `unopt_rep` (186–188) strips Opt at the Func range spine.
- `min_rep` (201–228; comment 201–202): picks the "weaker"/cheaper of
  two reps when merging branches (If/quantifier triads): order
  Opt < Formula < Atom < Struct < Func < Vect; equal-polarity
  formulas merge via `min_polarity` (190–199; Neut is identity,
  Pos/Neg conflict raises ARG); `Func` compares ranges first —
  an opt range wins (declared "important … because if the range is
  Opt we could lose information by converting a Func to a Vect");
  `Vect` prefers smaller k. `min_reps` (229–234) pointwise with
  early cut.
- `card_of_domain_from_rep` (236–242): domain card from a set/fun rep
  (Atom uses `exact_log`, util.ML:122–131); `rep_to_binary_rel_rep`
  (244–249) builds `Func (Struct [Atom (k,j0), Atom (k,j0)],
  Formula Neut)` for binary-relation views (`exact_root`,
  util.ML:133–140).

### 4.4 The `best_*` selection rules (rep.ML:251–286)

- `best_one_rep_for_type` (251–259) — the *singleton-tuple* rep:
  `T1 ⇒ T2` ↦ `Vect (card T1, best_one T2)`; `set T'` ↦ as
  `T' ⇒ bool`; `prod` ↦ `Struct`; anything else ↦
  `Atom (card_of_type, offset)`. Used for bound variables and
  constructor results (tuple columns must be "one").
- `best_opt_set_rep_for_type` (261–266) — partial/relational:
  functions become `Func (best_one dom, best_opt ran)`; base types
  `Opt (best_one)` (`opt_rep` at 265–266). The rep for anything that
  may be partial.
- `best_non_opt_set_rep_for_type` (268–275) — total/relational:
  functions `Func (best_one dom, best_non_opt ran)` **except** a
  range that computed to `Atom (2, _)` collapses to `Formula Neut`
  (269–271) — this is *the* set encoding: `'a ⇒ bool` becomes a bare
  relation `Func (R_dom, Formula Neut)` rather than a graph into a
  2-atom bool column. Base types: `best_one`.
- `best_set_rep_for_type` (277–279): dispatch on
  `is_exact_type data_types true T` (facto=true) — exact types get
  the non-opt rep, others the opt rep.
- `best_non_opt_symmetric_reps_for_fun_type` (281–286):
  `(optable_rep dom, optable_rep ran)` — used only for typedef
  abs/rep functions (§6.1) where domain and range columns must be
  symmetric atoms.

---

## 5. Nut IR

### 5.1 The datatypes (nut.ML:127–188)

`cst` (127–144), sixteen nullary-ish constants:
`False, True, Iden` (relational identity, from `Id`), `Num of int`,
`Unknown` (three-valued bottom), `Unrep` (value outside the finite
universe), `Suc, Add, Subtract, Multiply, Divide, Gcd, Lcm` (arith
tables), `Fracs, NormFrac` (rat/real ersatz), `NatToInt, IntToNat`.

`op1` (146–156): `Not, Finite, Converse, Closure` (trancl),
`SingletonSet, IsUnknown, SafeThe, First, Second` (pair projections),
`Cast` (rep coercion, inserted only by the rep pass, nut.ML:1064).

`op2` (158–169): `All, Exist` (binder ops: first arg is the bound
name/tuple), `Or, And, Less, DefEq` (definitional equality — always
`Formula Neut`), `Eq, Triad` (three-valued formula pair ⟨pos,neg⟩),
`Composition` (relcomp), `Apply, Lambda`.

`op3` (171–173): `Let, If`.

`nut` (175–188):

```sml
Cst of cst * typ * rep
Op1/Op2/Op3 of op? * typ * rep * nut…
Tuple of typ * rep * nut list            (* pairs, flattened *)
Construct of nut list * typ * rep * nut list
  (* sel/discr ConstNames (discr first), type, rep, argument nuts *)
BoundName of int * typ * rep * string    (* de Bruijn LEVEL + nick *)
FreeName of string * typ * rep           (* goal free variable *)
ConstName of string * typ * rep          (* constant incl. sels/skolems *)
BoundRel of Kodkod.n_ary_index * typ * rep * string  (* post-rename *)
FreeRel of Kodkod.n_ary_index * typ * rep * string
RelReg of int * typ * rep | FormulaReg of int * typ * rep  (* Let regs *)
```

Accessors `type_of`/`rep_of`/`nickname_of` (293–326); `fold_nut`/
`map_nut` (340–358); `name_ord` (360–374: Bound < Free < Const, then
name/typ — `Term_Ord.typ_ord`); `NameTable = Table(nut, name_ord)`
(:394); `the_name`/`the_rel` (396–404, `the_rel` expects a `FreeRel`);
`add_free_and_const_names` (383–387); `is_skolem_name`/`is_eval_name`
(328–335, by nickname prefix); `inline_nut` (287–291: names/csts and
tuples thereof). `substitute_in_nut` (380–381),
`num_occurrences_in_nut`/`is_subnut_of` (376–378).

### 5.2 `nut_from_term` (nut.ML:423–620)

`nut_from_term hol_ctxt eq t` — `eq` is `Eq` for nondef/need formulas
and `DefEq` for definitional axioms (nitpick.ML:329–331). Internal
`aux eq ss Ts t` carries the bound-variable name stack `ss` and type
stack `Ts`; `sub` recurses with `Eq`, `sub'` keeps the ambient `eq`
(428–429) — so `DefEq` survives only along the spine of a definition
(through `⟹`, `≡`, `∧` at top) and interior equalities are plain
`Eq`. All nuts are created with rep `Any`.

Dispatch on `strip_comb` (473–618), every case:

- **Quantifiers** (474–477, 490–497): `Pure.all`/`All`/`Ex` with an
  `Abs` body ⇒ `do_quantifier` (452–456): `Op2 (All|Exist, bool,
  Any, BoundName (length Ts, T, Any, s), body)` — the bound name's
  index is the de Bruijn *level*; unapplied quantifiers are
  eta-expanded first.
- **Equality** (478, 498–500): `Pure.eq`/`HOL.eq` ⇒ `sub_equals`
  (430–451): if the ambient op is `Eq` and the equated type has n > 0
  binders, the equation is **extensionalized** — rewritten to
  `∀x₁…xₙ. t1 xs = t2 xs` before translation (435–448); otherwise
  `Op2 (eq, bool, Any, sub t1, sub t2)`. A *unary* `HOL.eq` becomes
  `Op1 (SingletonSet, …)` (498–499). (DefEq equations are kept
  unextensionalized so `nitpick_kodkod` can define the constant's
  relation directly.)
- **Connectives** (479–487, 501–506): `Pure.imp`/`implies` ⇒
  `Or (Not …, …)` with `sub'` on the RHS (definitional spine);
  `Pure.conjunction`/`conj` ⇒ `And` (`sub'` both);
  `disj` ⇒ `Or`; `Not` with double-negation collapse (484–487);
  `Trueprop` transparent (483); `False`/`True` ⇒ `Cst` (488–489).
- **If / Let** (507–513): `Op3 (If, …)`;
  `Let` with `Abs` ⇒ `Op3 (Let, T, Any, BoundName…, sub t1, body)`,
  else eta-expand.
- **Pairs** (514–519): `Pair` ⇒ `Tuple` (two-element; nesting gives
  trees); `fst`/`snd` ⇒ `Op1 (First|Second, …)`.
- **Sets** (520–528): `Set.member t1 t2` ⇒ `do_apply t2 [t1]` (set
  application — sets *are* predicates in nut-land); `Collect t1` ⇒
  `sub t1` (transparent!); `Id` ⇒ `Cst Iden`; `converse` ⇒
  `Op1 Converse`; `trancl` ⇒ `Op1 Closure`; `relcomp` ⇒
  `Op2 Composition`.
- **Constructors** (529–532, 597–599): `is_constr` (hol.ML:855ff) ⇒
  `do_construct` (463–471): if saturated, `Construct (sel_names,
  body_T, Any, factorized_args)` where `sel_names` are `ConstName`s
  for the discriminator (`nth_sel_for_constr x ~1` = discr,
  hol.ML:925) and each selector `0..num_sels−1`, and each *pair-typed*
  argument is flattened through `factorize`/`mk_fst`/`mk_snd`
  (406–421) so arguments align 1:1 with selectors; unsaturated ⇒
  eta-expand.
- **nat/int built-ins** (529–530, 539–596): `Suc` ⇒ `Cst Suc` (if
  built-in); `nat` (int→nat coercion) ⇒ `IntToNat`; class-op
  spellings `zero/one/plus/minus/times/divide` ⇒
  `Num 0/Num 1/Add/Subtract/Multiply/Divide` **iff**
  `is_built_in_const` (else constructor or `ConstName`);
  `ord_class.less` ⇒ `Op2 Less`; `less_eq` ⇒
  `Not (Less swapped)` (565–569, with a source FIXME "find out if
  this case is necessary"); `uminus` ⇒ `Apply (Subtract, Num 0)`
  partial application (574–580); `nat_gcd`/`nat_lcm` ⇒ `Gcd`/`Lcm`;
  `of_nat` at `nat⇒int` (and the word variant) ⇒ `NatToInt`
  (592–596); numeral constants (preproc-generated, prefix
  `numeral_prefix` = `Nitpick$num$`, hol.ML:299) ⇒ `Cst (Num j)`
  (600–601).
- **finite** (533–538): finite type ⇒ `Cst True`; `finite top` ⇒
  `Cst False`; else `Op1 Finite`.
- **Nitpick-theory specials** (583–591): `unknown` ⇒ `Cst Unknown`;
  `is_unknown` ⇒ `Op1 IsUnknown`; `safe_The` ⇒ `Op1 SafeThe`;
  `Frac` ⇒ `Cst Fracs`; `norm_frac` ⇒ `Cst NormFrac`.
- **Generic constant** (597–610): constructor (above); numeral;
  otherwise, if `arity_of_built_in_const` says the constant is an
  n-ary built-in: exactly-applied is an error (606 — built-ins are
  handled by earlier cases), under-applied eta-expands, over-applied
  goes through `do_apply`; non-built-in nullary ⇒ `ConstName`,
  applied ⇒ `do_apply`.
- **Variables** (611–617): `Free` ⇒ `FreeName`; `Var` ⇒ error
  (schematic vars must be gone by now); `Bound j` ⇒
  `BoundName (length Ts − j − 1, …, nth ss j)` (level conversion);
  `Abs` ⇒ `Op2 (Lambda, …, BoundName …, body)`.
- **Application fallback** (457–462, 618): `do_apply` splits off the
  *last* argument: `Op2 (Apply, range_T, Any, sub (t0 $ ts'), sub
  t_last)` — applications curry into left-nested `Apply` chains.

---

## 6. Rep-assignment pass

Between `nut_from_term` (rep = `Any` everywhere) and Kodkod
translation, every nut gets a concrete rep. Per scope (order fixed by
nitpick.ML:476–498):

### 6.1 Name-level choices (nut.ML:639–720)

- `choose_reps_for_free_vars scope pseudo_frees vs table`
  (644–651, 676–677): each goal free variable gets
  `best_non_opt_set_rep_for_type` — frees are *total* unknowns —
  except names listed in `pseudo_frees`, which get the opt rep.
  (`pseudo_frees` is hardwired `[]` in this Isabelle version,
  nitpick.ML:297 — vestigial TPTP machinery; safe to drop, noted
  §10.)
- `choose_reps_for_consts scope total_consts vs table` (653–674,
  679–680), per non-selector constant, first match wins:
  - typedef abs function (`is_abs_fun`) ⇒ `rep_for_abs_fun`
    (639–642): `Func (R1, R2 |> Opt if card R1 ≠ card R2)` over the
    symmetric reps;
  - typedef rep function ⇒ `Func` of the symmetric reps (660);
  - `total_consts` set, or a skolem name, or `bisim`/
    `bisim_iterator_max` ⇒ `best_non_opt_set_rep_for_type` (661–665);
  - `set`, `distinct`, `less`, `less_eq` (by `original_name`) ⇒
    `best_set_rep_for_type` (666–670) — exactness-dependent;
  - **everything else ⇒ `best_opt_set_rep_for_type`** (671–672):
    constants are partial by default (their axioms may not pin them
    down at every point of the finite universe).
  `total_consts` here is `effective_total_consts`
  (nitpick.ML:465–468): the user option, defaulting to
  `forall (is_exact_type data_types true) all_Ts`.
- `choose_reps_for_all_sels scope table` (682–705): for each **deep**
  datatype (`deep = false` specs skipped, :700) and each constructor,
  selectors `~1` (discriminator) to `n−1`:
  discriminators, selectors of word types, and selectors whose range
  is a set/boolean-valued function get
  `best_non_opt_set_rep_for_type`; ordinary selectors get
  `best_opt_set_rep_for_type |> unopt_rep` (686–692) — i.e. a total
  `Func` into a *non*-opt range (selector totality is enforced by the
  SUA axioms instead).
- `choose_rep_for_bound_var` (709–720): bound variables always get
  `best_one_rep_for_type`; arity > `KK.max_arity min_univ_card`
  (min_univ_card = 2, :707) raises `TOO_LARGE`.

All of these run through `modify_name_rep` (389–392) and populate a
`rep NameTable.table` consumed by the formula pass.

### 6.2 `choose_reps_in_nut` (nut.ML:811–1067)

`choose_reps_in_nut scope unsound table def u` — `def` true for
definitional axioms (nitpick.ML:493–494), false for nondef/need;
starts at polarity `Pos` (:1067). Internal `aux table def polar u`;
`sub` = neutral non-def recursion (828–829). Smart constructors
`s_op1/s_op2/s_op3/s_tuple` (744–806) do constant folding on the fly
(True/False absorption, `Eq` on Unrep, `Apply` on Unrep with the
`is_constructive` analysis 726–738, `Let` inlining when the bound nut
is `inline_nut` or occurs < 2 times, 795–803, Unrep propagation
through tuples 805–806).

Key machinery:

- `bool_atom_R = Atom (2, ofs bool)` (:814); `bool_rep polar opt` =
  `Opt bool_atom_R` when Neut∧opt else `Formula polar` (815–816);
  `triad u1 u2 = s_op2 Triad T (Opt bool_atom_R) u1 u2` and
  `triad_fn f = triad (f Pos) (f Neg)` (817–818) — the **three-valued
  split**: a neutral-polarity formula over opt values is represented
  as the pair ⟨positive version, negative version⟩.
- `unrepify_nut_in_nut` (819–825): substitute a bound variable by
  `Cst Unknown` (fun/set type) or `Cst Unrep` and re-run — used to
  approximate quantification over incomplete types.

Per-construct rules (each with rep result):

- `Cst False/True` ⇒ `Formula Neut` (832–833). `Cst (Num j)`
  (834–846): word type ⇒ opt-set rep with two's-complement check
  (`is_twos_complement_representable`, peephole.ML:143); else
  `Atom (k,j0)` if representable (`atom_for_int`, peephole.ML:138 for
  int; `j < k` for nat), otherwise `Cst Unrep` at `Opt (Atom …)`.
- `Cst Suc` ⇒ `Func (R, Opt R)` (847–850) — partial at the top card.
  `Add/Subtract/Multiply/Divide/Gcd/Lcm` ⇒
  `Func (R1, Func (R1, R1 |> Opt unless total))`, total iff nat and
  `Subtract/Divide/Gcd` (863–870 — those truncate instead of
  overflowing). `NatToInt/IntToNat` ⇒ atom-to-atom `Func` with
  totality from `max_int_for_card` (871–883, peephole.ML:133).
  `Fracs` ⇒ non-opt set rep (851–852); `NormFrac` ⇒
  `Func (R1, Func (R1, Opt (Struct [R1, R1])))` (853–855).
- `Cst Unknown/Unrep` (857–862): **the unsound switch** — at boolean
  type, with `polar |> unsound ? flip_polarity`: Pos ⇒
  `Cst (False, Formula Pos)`, Neg ⇒ `Cst (True, Formula Neg)`; i.e.
  in the *sound* problem an unknown boolean in positive position is
  conservatively false; in the *unsound* problem the flip makes it
  true (over-approximation). Non-boolean ⇒ opt-set rep.
- `Op1 Not` (886–891): recurse at flipped polarity; a `Triad` result
  swaps its halves; otherwise `flip_rep_polarity`.
  `IsUnknown` (892–896): non-opt argument ⇒ `Cst False`.
  Other `Op1` (897–905): `Finite` ⇒ `bool_rep polar (is_opt R1)`;
  else opt-ness of the argument picks opt/non-opt set rep of T.
- `Op2 Less` (906–911): `bool_rep polar (either arg opt)`.
  `DefEq` (912–913): always `Formula Neut`.
- `Op2 Eq` (914–939): with `u1', u2'` at Neut; if
  `unsound orelse polar = Neg orelse is_concrete_type dtypes true T`:
  dispatch on opt-ness — (opt,opt) ⇒ `triad_fn` at Neut else
  `Formula polar`; mixed ⇒ `hybrid_case`: `Formula Neut` if the
  non-opt side `is_constructive` ("hackish optimization", 924–927)
  else the opt/opt treatment; (non-opt,non-opt) ⇒ `Formula polar`.
  **Else (sound problem, positive equality at a non-concrete type):
  `Cst (False, Formula Pos)`** — positive equality over
  possibly-abstract values can never be trusted true (936–938;
  wrapped in a triad at Neut).
- `Op2 Apply` (940–958): `opt` iff either rep is opt, except an
  application of the `set` constant to a non-opt arg (948–950).
  Boolean result ⇒ `bool_rep polar opt`; else
  `lazy_range_rep … (unopt_rep R1) |> opt ? opt_rep` (952–957).
- `Op2 Lambda` (959–970): rep from `best_set_rep_for_type` (must be a
  `Func`); bound var bound to the domain rep in the table; result
  opt-ed iff the body is opt.
- `Op2 All/Exist` (972–998): bound vars get `best_one_rep_for_type`
  via `choose_rep_for_bound_var` (974–975; `untuple` flattens tuple
  binders, 808–809); recurse at ambient polarity. If Neut and body
  opt ⇒ `triad_fn` (979–980). Otherwise `quant_u` at
  `Formula polar`; then the **completeness guard** (983–996): if
  `def`, or `(unsound andalso (polar = Pos) = (oper = All))`, or
  `is_complete_type dtypes true (type_of u1)` — keep `quant_u` alone;
  else conjoin (All) / disjoin (Exist) with the *unrepified* body
  (bound var replaced by Unknown/Unrep) at
  `min_rep (rep quant_u) (rep unrepified)` — the sound
  approximation of a quantifier over an incomplete type. (§8.)
- `Op2 Or/And` (999–1017): both at ambient polarity; at Neut, if
  either side is opt, the opt side(s) are re-expanded as triads and
  the whole gets `Opt bool_atom_R`; otherwise `Formula polar`.
- Other `Op2` (Composition; 1018–1025): non-opt set rep, opt-ed if
  either argument is opt.
- `Op3 Let` (1026–1033): value at Neut; bound name takes the value's
  rep; body at ambient polarity; result = body's rep.
  `Op3 If` (1034–1041): condition at Neut; branches at ambient
  polarity; rep = `min_rep` of branches, opt-ed if condition opt.
- `Tuple` (1042–1048): `Struct` of `best_one_rep_for_type`s, opt-ed
  if any element opt (via `s_tuple` Unrep propagation).
- `Construct` (1049–1057): args at Neut; rep =
  `best_one_rep_for_type T |> Opt` iff any arg is opt **or the
  constructor's `constr_spec` is not `total`** (1054–1056) — a
  non-total constructor may map arguments outside the allocated atom
  range.
- Names (1058–1065): look up the table rep; a boolean-typed opt name
  at non-Neut polarity is wrapped in `s_op1 Cast … (Formula polar)`.

---

## 7. Renaming pass and pipeline order

### 7.1 `rename_free_vars` / `rename_vars_in_nut` (nut.ML:1069–1200)

The `name_pool` comes from nitpick_peephole.ML:99–106
(`{rels, vars, formula_reg, rel_reg}`, `initial_pool` starts regs at
10; rel indices ~1…~5 and the two word-sel rels ~2/~3 are reserved,
peephole.ML:109–110). `fresh_n_ary_index` (1069–1072) allocates
per-arity counters; `fresh_rel`/`fresh_var`/`fresh_formula_reg`/
`fresh_rel_reg` (1074–1092).

- `rename_free_vars vs pool table` (1157–1160): every free/const/sel
  name becomes a `FreeRel ((arity, j), T, R, nick)` via
  `rename_n_ary_var true` (1116–1155). Special case: a selector
  ConstName over `unsigned_bit word`/`signed_bit word` domains gets
  the *fixed* reserved relation index (1144–1148). Output order is
  preserved (:1160). These FreeRels are exactly the Kodkod relations
  declared by `bound_for_plain_rel`/`bound_for_sel_rel`.
- `rename_vars_in_nut pool table u` (1162–1200): structural walk;
  at `All/Exist/Lambda` the bound names are renamed to `BoundRel`s
  with **fresh per-arity variable indices** (1167–1174) —
  crucially, a bound name of arity > 1 is split into `arity` unary
  `BoundRel`s reassembled by `shape_tuple` per the rep's
  atom/type schemas (1103–1114, 1126–1138), because Kodkod
  quantified variables are unary. `Let` (1178–1192): an
  `inline_nut` value is substituted directly; otherwise bound names
  become `FormulaReg`/`RelReg` registers (`rename_plain_var`,
  1094–1101) so `nitpick_kodkod` can emit Kodkod `let`s. Leaves
  (names) are replaced via `the_name table` (:1200).

### 7.2 Full pipeline order (verified against nitpick.ML)

Once per invocation (after preprocessing):

1. `nut_from_term hol_ctxt Eq` on nondef formulas, `DefEq` on defs,
   `Eq` on need terms (nitpick.ML:329–331).
2. `add_free_and_const_names` over all nuts →
   `(free_names, const_names)`; partition `const_names` by
   `is_sel o nickname_of` into `(sel_names, nonsel_names)`
   (nitpick.ML:332–335; `is_sel` = discr/sel prefix, hol.ML:859).

Per scope × per `unsound ∈ {false, true}` (`problem_for_scope`,
nitpick.ML:451–570; pairs generated at 812–826, sound first):

3. `choose_reps_for_free_vars` (476–478) →
   `choose_reps_for_all_sels` (479) → `choose_reps_for_consts`
   (480–482), threading one `rep NameTable`.
4. Arity/universe guards: max `arity_of_rep`, max
   `min_univ_card_of_rep`, `check_arity` (483–491).
5. `choose_reps_in_nut scope unsound rep_table def` on def (def=true),
   nondef, need nuts (493–498).
6. `rename_free_vars` on free_names, then sel_names, then
   nonsel_names, threading `pool`/`rel_table` from `initial_pool`
   (504–509) — so relation indices are stable across the three name
   classes.
7. `rename_vars_in_nut pool rel_table` on all formula nuts (510–512).
8. `kodkod_formula_from_nut ofs kk` (513–515) and problem assembly —
   outside these three files.

Failure handling worth porting: an arity `TOO_LARGE` from
`check_arity` retries the same scope **with an empty offset table**
(nitpick.ML:571–578 — collapsing offsets shrinks `min_univ_card`);
`TOO_LARGE` from the guard raise records the scope in
`too_big_scopes` and skips supersets (449, 454–457, 583–588).

---

## 8. Sound vs unsound

The `unsound` bool originates in `run_batch` (nitpick.ML:823–825):
per scope, a `false` (sound) problem iff `max_genuine > 0` and a
`true` (unsound) problem iff `max_potential > 0`; it is stored in
`problem_extension` (nitpick.ML:156–163) and drives the verdict
(sound-SAT ⇒ genuine path, unsound-SAT ⇒ potential;
nitpick.ML:709–712). Within the three files under study, `unsound`
enters **only** `choose_reps_in_nut` (its second argument), at exactly
three points:

1. **Unknown/Unrep booleans** (nut.ML:858–862): sound ⇒ unknown is
   false in positive / true in negative position (under-approximation
   — a found model is real); unsound ⇒ polarities flipped
   (over-approximation — models may be spurious).
2. **Positive equality on non-concrete types** (nut.ML:929–938):
   sound ⇒ `Cst (False, Formula Pos)` (can never assert equality of
   possibly-unrepresented values); unsound ⇒ normal opt/non-opt
   equality treatment.
3. **Quantifiers over incomplete types** (nut.ML:983–996): sound ⇒
   `∀x.P` additionally conjoined with `P[Unknown/Unrep]` (and dually
   `∃` disjoined) unless the bound type `is_complete_type`; unsound ⇒
   when `(polar = Pos) = (oper = All)` the extra conjunct is dropped —
   i.e. an unsound problem treats the finite universe as if it were
   the whole type. **This is the "bounded quantifiers" unsoundness**:
   it is not that quantifiers "get Opt reps" — the quantified formula
   still gets `Formula polar`; the difference is the omitted
   unrepified guard. Opt reps arise from *values* (partial constants,
   Unknown, non-total constructors), and at Neut polarity opt bodies
   force the `Triad` three-valued split (nut.ML:979–980) in both
   problem variants.

There is no `is_precise` function in these files (the concept is
covered by `is_complete_type`/`is_concrete_type`/`is_exact_type`,
scope.ML:110–130). Definitional axioms (`def = true`) skip the
quantifier guard entirely (nut.ML:984 first disjunct) and use `DefEq`
(`Formula Neut`, nut.ML:912–913) — definitions are equations over
represented values by construction.

Sound problems must additionally not *lose* models: hence free
variables and skolems get non-opt (total) reps (§6.1) in both
variants, and only the three switches above differ. The unsound
problem of a scope is solved with a small scheduling `delay`
(nitpick.ML:175–181, 522–526) so sound results win races.

---

## 9. HOL4 mapping

### 9.1 What is type-class/sort-specific (drop or respell)

Nothing in `nitpick_scope.ML` or `nitpick_rep.ML` mentions classes or
sorts. In `nitpick_nut.ML` the only class artifacts are **constant
spellings** in `nut_from_term`: `zero_class.zero`, `one_class.one`,
`plus_class.plus`, `minus_class.minus`, `times_class.times`,
`Rings.divide`, `ord_class.less`, `ord_class.less_eq`,
`uminus_class.uminus`, `of_nat` (nut.ML:540–596), each guarded by
`is_built_in_const` (which checks the type instance is nat/int-like).
In HOL4 these class-polymorphic overloads become *monomorphic
constants*: match `arithmeticTheory` `+,-,*,DIV,<,<=,SUC` at `:num`
and `integerTheory` `int_add` etc. at `:int` directly; the
`is_built_in_const` guard collapses to a whitelist of (name, type)
pairs. `original_name` unmangles `Nitpick$`-prefixed names
(hol.ML:298–327) — keep the same name-mangling discipline
(`name_sep = "$"`, skolem/eval/sel prefixes) since `is_sel`,
`is_skolem_name`, `constr_spec` lookups all key on it.

The sort-related rejection (`has_syntactic_sorts`) and class-axiom
collection live in `nitpick.ML`/`nitpick_hol.ML`, not here — already
covered by PLAN §3.5 ("no type classes").

### 9.2 Concrete mapping notes (per feature)

- **bool / prop**: HOL4 has only `bool`; the `prop_T` branches
  (`is_boolean_type`, `prop_T` in connective nuts at nut.ML:480–482)
  collapse. `bool` stays a non-ground type at the shared offset
  (`main_j0`), cf. §1.3.
- **Sets**: Isabelle's distinct `set` type constructor forces the
  `Type ("set", [T'])` cases sprinkled through rep.ML
  (176–177, 182–183, 254–255, 263–264, 273–274, 306–307) and
  scope.ML (114–115, 124–125) that reroute to `T' ⇒ bool`. HOL4 sets
  *are* `'a -> bool`: all these cases vanish. What must be *added*:
  recognizing `pred_setTheory` constants in `nut_from_term`
  (`IN` ↦ the `Set.member` case nut.ML:520, `GSPEC`/set
  comprehension via preproc like `Collect`, `UNIV`/`EMPTY` as
  lambdas or Csts) — decide the exact constant set during Preproc
  porting. `SingletonSet` (unary `=`, nut.ML:498–499) still applies.
- **num**: maps to Isabelle `nat` — unary atom encoding
  `Atom (k, main_j0)`, `Suc/Add/...` Csts with tabulated relations;
  `is_integer_type` ↦ `numSyntax.num` + `intSyntax.int_ty`.
  HOL4 numerals are `NUMERAL (BIT1 …)` terms, not per-value
  constants: the `numeral_prefix` trick (nut.ML:600–601, fed by
  preproc) should be replaced by direct `numSyntax.dest_numeral` /
  `intSyntax.dest_injected` recognition producing `Cst (Num j)`.
- **int via integerTheory**: same shape as Isabelle `int` —
  `atom_for_int` two's-complement-style atom layout
  (peephole.ML:133–141) is type-agnostic; recognize `integer$int_lt`
  etc.
- **fun / prod / unit**: direct. `prod` ↦ `pairTheory`; `Pair/FST/SND`
  ↦ nut cases 514–519; `factorize` (406–421) keyed on `pairSyntax`.
  `unit` is a 1-constructor datatype (card repairs to 1; offset rule
  scope.ML:382 gives it no atoms of its own).
- **Records**: TypeBase datatypes with one constructor —
  `data_type_spec` path handles them with zero extra code (single
  constructor ⇒ no Max rows, scope.ML:271–273; case 3 of
  `add_constr_spec` gives `exclusive = total = true` when the fields
  tile the card).
- **Datatypes**: `binarized_and_boxed_data_type_constrs` ↦
  `TypeBase.constructors_of` (+ boxing when M4 lands; for M3 with
  boxing off, it is just the constructor list, and `binarize = false`
  short-circuits `binarize_nat_and_int_in_type`).
  `is_self_recursive_constr_type` (scope.ML:301–302) is pure type
  syntax — ports as-is.
- **Words**: Isabelle's `word` here is the *binarization* datatype
  (`unsigned_bit word`), not machine words — all `is_word_type`
  branches (scope.ML:459, nut.ML:686, 835–837, 875) belong to the M4
  binary-ints feature and can be stubbed false in M3. HOL4 `'a word`
  with known `dimindex` instead becomes an exact `Atom (2^n, j0)`
  base type (PLAN §3.5), entering `card_assigns` as a fixed-card row.
- **Iterator/bisim types** (`block_for_type` cases scope.ML:254–268,
  `repair_iterator_assign`, `bisim_depth`): M4 features (inductive
  unrolling, codata). For M3 keep the code paths but note they are
  dead: no iterator types are generated without the preproc unrolling
  machinery, `card_of_type bisim_iterator = 0` ⇒ `bisim_depth = ~1`.
- **Typtab / NameTable**: `Typtab` ↦ `Redblackmap` keyed on
  `Type.compare`; `NameTable` ↦ `Redblackmap` on a port of `name_ord`
  (nut.ML:360–374; `Term_Ord.typ_ord` ↦ `Type.compare`).
  `Kodkod.n_ary_index = int * int` from the M3 `Refute_Forl` port.
- **Frac/NormFrac/Gcd/Lcm** (nut.ML:572–573, 589–591, 851–855):
  rat/real ersatz — M4/M5; stub the recognizers to fall through to
  `ConstName`.
- **`safe_The`/`unknown`/`is_unknown`/`bisim`** (nut.ML:583–588,
  662–663): from the support theory (`refuteScript.sml`, PLAN §3.4) —
  needed in M3 since preproc emits `unknown` and sels use `safe_The`
  semantics.

---

## 10. Open design questions

Owner-decision candidates surfaced by this research (present as
options + recommendation per the decisions workflow):

1. **M3 scope strategy without nitpick_mono** (§3.4). Options:
   (a) all-mono/Auto_Try-style, (b) full product, (c)
   fundamental-mono shortcut. All sound. Recommendation: (c) — it is
   the code path Isabelle already takes on calculus timeout, costs
   one extra rank-10 factor per *type variable* only, and needs just
   the TypeBase-level `is_type_fundamentally_monotonic` recognizers.
   Sub-question: keep Isabelle's default card range `1-10` for M3 or
   cap at e.g. `1-6` (Auto_Try's cap) until M4 lands mono? The
   acceptance corpus (cexes at card ≤ 4) passes either way; `1-10`
   preserves option-surface parity.
2. **`finitize`/facto machinery in M3** (§3.1). With
   `finitizable_dataTs = []` the (bool × bool) `complete`/`concrete`
   pairs are degenerate (both components equal). Port the pair
   structure anyway (recommended — M4 slots in without type changes)
   or flatten to single bools and re-expand in M4?
3. **`pseudo_frees`**: hardwired `[]` at nitpick.ML:297. Drop the
   parameter from the HOL4 port (recommended) or keep for signature
   parity?
4. **Bug-for-bug fidelity**: three source FIXMEs sit in ported logic —
   `is_concrete` possibly too strong/weak (scope.ML:460–461),
   the `less_eq ↦ ¬(swap <)` case (nut.ML:565–569), and the
   fun/pair card-row repair scanning only `mono_Ts` (scope.ML:496–504,
   §2.1). Recommendation: port verbatim with the comments preserved;
   revisit only with regression evidence.
5. **Set-constant surface in `nut_from_term`** (§9.2): which
   `pred_setTheory` constants get native nut encodings in M3 (`IN`,
   `INSERT`, `UNION`, …) vs being unfolded by preproc into lambdas.
   Isabelle's split (member/Collect/Id/converse/trancl/relcomp native,
   everything else preproc'd) is the parity baseline; HOL4's
   relations-as-`'a#'a->bool` (vs Isabelle's binary `set`) may force
   `Converse/Closure/Composition` to key on `relationTheory` constants
   instead — decide during Preproc/Nut porting.
6. **Numeral handling** (§9.2): replace the preproc
   `numeral_prefix` constant-mangling with direct syntax recognition
   in `nut_from_term` (recommended), or mimic Isabelle's preproc
   rewriting for 1:1 fidelity.
7. **Triad/three-valued layer is not optional in M3**: sound/unsound
   pairs (M3 acceptance: "correct potential-only behavior on
   essentially-existential goals over num") require the polarity
   machinery, `Triad`, and all three `unsound` switches of §8 —
   confirm M3 scope includes `Op2 Triad` translation in
   `Refute_ModelFinder_Kodkod` (it does per PLAN §4 M3 listing "sound/unsound
   pairs"; recorded here to prevent descoping).
8. **`effective_total_consts` default** (nitpick.ML:465–468) depends
   on `is_exact_type` over all ground types — with tyvars in the goal
   this is false (tyvars have no dtype spec ⇒ complete/concrete
   default true… actually non-datatypes default true at
   scope.ML:119/128, integer types are never complete at :117, so a
   `num` goal gives false). Port the formula as-is; no decision
   needed, noted for test expectations.

### Unverified items (explicitly)

- Kodkod-side consumption of reps (`bound_for_plain_rel`,
  `bound_for_sel_rel`, `kodkod_formula_from_nut`) is described from
  the baseline report, not re-read line-by-line here (it is
  nitpick_kodkod.ML's territory, a separate M3 research item).
- `is_built_in_const`/`arity_of_built_in_const` bodies
  (hol.ML:1360ff) were located but not read in full; their described
  behavior (type-instance-sensitive built-in tables) comes from the
  verified baseline.
- The claim that Auto_Try's `mono := SOME true` + range cap 6 is
  verified (nitpick_commands.ML:32, 223, 230); the exact interaction
  with `merge_type_vars` in Auto_Try was not traced.
