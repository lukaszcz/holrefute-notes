# Plan: replace `numkind` special-casing and `is_named_quotient` hardcoding

Two related "built-ins bypass an extensibility seam that already exists"
smells in `src/HolRefute/Refute_Gen.sml` and `Refute_QC.sml`. They are
independent; the quotient one (Part B) is small and can land on its own.
Part A is a larger, coupled refactor — do it only if primitive-type
extensibility is a goal.

---

## Part A — fold `num`/`int`/`char`/`word` into the generator seam

### Current situation

`num`, `int`, `char` and words are modelled by a bespoke variant threaded
through the whole pipeline:

- `datatype numkind = Num | Int | Char | Word of int`  (`Refute_Gen.sml:7`)
- `GenNum of numkind` as a `genspec` constructor (`:22`)
- `numeric_kind`/`word_kind` classifiers (`:90`, `:98`), checked *first*
  in `spec_of`'s fallback cascade (`:319`)
- `GenNum` arms in `cardinality.from_spec` (`:468–471`) and
  `enumerate.from_spec` (`:546–549`)
- `numeric_terms` (`Refute_QC.sml:237`) and its `GenNum` arm in
  `exhaustive_values` (`:295`)
- `random_number` (`Refute_QC.sml:470`) and its `GenNum` arm in
  `random_value` (`:542`)

Meanwhile the module already has the right seam: `register_generator ty
custom_gen` populates `user_generators`, consulted first in `spec_of`
(`:205`) and surfaced as the `GenCustom` path. The four primitives are
exactly what that seam is for, yet each new match site has to special-case
them.

**Cost:** adding another native primitive (or a differently-sized word)
means editing the `numkind` datatype plus ~6 match sites across two files,
instead of one registration.

### Two obstacles that make the naive move wrong

A naive "just register them as `custom_gen`s and delete `GenNum`" loses
correctness, because:

1. **`custom_gen` carries no finiteness.** Today
   ```sml
   type custom_gen =
     { enumerate : (int -> term list) option,     (* size-bounded sampler *)
       random    : (int -> rng -> term) option }
   ```
   and `cardinality`/`enumerate` both return `NONE` for `GenCustom`
   (`:478`, `:553`). But `char` has cardinality 256 and `word w` has
   cardinality `2^w`, and their *full finite universes* feed
   function-domain enumeration and exhaustive-completeness decisions
   (`enumerate.from_spec`, `:548–549`). Moving them to today's
   `GenCustom` would make `char`/`word` look infinite — breaking
   exhaustive completeness and `A -> char` enumeration.

2. **Word types are parametric by width.** `word_kind` computes the width
   from the type at lookup time; there are unboundedly many word types
   (`word1`, `word8`, `word32`, …). An exact-type registry
   (`user_generators`, keyed by `same_type`) cannot enumerate them all.

Both must be addressed for the refactor to be sound.

### Design

**A1. Give `custom_gen` an optional finiteness descriptor.**

```sml
type custom_gen =
  { sample : (int -> term list) option,          (* was `enumerate` *)
    random : (int -> rng -> term) option,
    finite : { cardinality : int option,          (* capped, as today *)
               universe : unit -> term list } option }
```

- Rename the old `enumerate` field to `sample` to stop it colliding,
  conceptually, with `Refute_Gen.enumerate` (it is a *size-bounded*
  sampler, not a universe). Mechanical rename at its two consumers
  (`Refute_QC.sml:299`, and `register_generator`'s validation `:80`).
- `finite = NONE` ⇒ infinite/unknown (num, int). `finite = SOME {…}` ⇒
  the type is finite; `cardinality` keeps the existing cap semantics
  (`cap_power 2 width`, so wide words stay `NONE`), and `universe ()`
  builds the full term list lazily.

Rewire the two dispatchers so custom generators participate:

```sml
(* cardinality.from_spec *)
| from_spec (GenCustom {finite, ...}) =
    Option.mapPartial #cardinality finite
(* enumerate.from_spec — reached only when cardinality ty is SOME, so
   `universe` is materialised only for genuinely finite types *)
| from_spec (GenCustom {finite = SOME {universe, ...}, ...}) =
    SOME (universe ())
| from_spec (GenCustom {finite = NONE, ...}) = NONE
```

The existing `enumerate` gate (`case cardinality ty of NONE => NONE | …`,
`:555`) already prevents `universe ()` from being built for wide words —
preserve it.

**A2. Generalise registration to recognisers.**

Exact-type lookup can't cover word widths, so add a recogniser list
consulted after the exact one:

```sml
val builtin_recognizers : (hol_type -> custom_gen option) list = [
  num_recognizer, int_recognizer, char_recognizer, word_recognizer ]

fun generator_of ty =
  case lookup_type (!user_generators) ty of        (* user override wins *)
      SOME g => SOME g
    | NONE => Lib.get_first (fn r => r ty) builtin_recognizers
```

- `num`/`int`/`char` recognisers are trivial `same_type` guards returning
  a fixed `custom_gen`.
- `word_recognizer ty` reuses the body of `word_kind` to extract the
  width, then builds the width-specific `custom_gen`
  (`sample`/`random`/`finite` from the current `numeric_terms`/
  `random_number`/`cap_power` code for the `Word` case).
- `spec_of`'s first line (`generator_of ty` → `GenCustom`) now covers
  builtins too; they no longer need a slot in the fallback cascade.

Optionally expose the recogniser mechanism publicly
(`register_recognizer : (hol_type -> custom_gen option) -> unit`) so
users can register whole type *families*, not just exact types — the
natural generalisation the word case demonstrates.

**A3. Delete the special cases.**

- Remove `datatype numkind`, `numeric_kind`, `word_kind`, the `GenNum`
  constructor, and the `numeric_kind` arm of `spec_of` (`:319–320`).
- Move `numeric_terms`/`random_number` bodies into the recognisers'
  `sample`/`random` closures; delete them and the `GenNum` arms in
  `exhaustive_values` (`Refute_QC.sml:295`) and `random_value` (`:542`).
- `char_terms`/`word_terms` (currently locals of `enumerate`,
  `Refute_Gen.sml:501–507`) move to module scope so the `char`/`word`
  recognisers' `universe` thunks can share them.

### Scope of edits

`Refute_Gen.sml`: `custom_gen`, `generator_of`, `register_generator`
validation, `cardinality.from_spec`, `enumerate.from_spec`, delete
`numkind`/`numeric_kind`/`word_kind`/`GenNum`, hoist term builders, add
recognisers. `Refute_QC.sml`: `sample` rename, delete
`numeric_terms`/`random_number`, drop two `GenNum` arms.

### Risk

Moderate–high: touches cardinality/enumerate, which govern exhaustive
completeness. Preserve exactly: the `cap_power` capping for words, the
`enumerate` cardinality gate, and the `char = 256`, `word w = 2^w`
universes. The `custom_gen` type change ripples to any other
`custom_gen` literal (grep `enumerate =`/`random =` record fields).

---

## Part B — data-drive `is_named_quotient` (small, independent)

### Current situation

```sml
fun is_named_quotient ty =                    (* Refute_Gen.sml:128 *)
  case Type.dest_type ty of
      ("real", []) => true
    | ("rat", []) => true
    | _ => false ...

fun is_quotient_type ty =                     (* :135 *)
  is_named_quotient ty orelse
  List.exists (fn q => same_type (q, ty)) (quotient_types ())
```

`quotient_types ()` already derives quotient types data-drivenly from the
`"quotient"` `ThmSetData` set (`:120`). `is_named_quotient` bolts a
hardcoded `real`/`rat` list on top — a bandaid signalling those two
aren't discoverable through the general path. `is_quotient_type` is used
**only** to pick a better error message ("quotient type; register a
generator" vs the generic "no TypeBase information", `spec_of:328–332`),
so this is diagnostic-only and low-risk.

### Fix (recommended)

1. First determine *why* `real`/`rat` are missed: check whether
   `realTheory`/`ratTheory`'s `QUOTIENT` theorems are exported into the
   `"quotient"` `ThmSetData` set. Quick probe: from a HOL session with
   `realTheory`/`ratTheory` loaded, inspect
   `ThmSetData.current_data {settype = "quotient"}` and see if the
   `real`/`rat` abstraction types appear via `quotient_result_type`.

2. **If they are simply not in the set** — replace the pattern-match with
   a small, extensible data table unioned into the same path:

   ```sml
   val known_quotient_types : hol_type list ref = ref [``:real``, ``:rat``]
   fun register_quotient_type ty =
     known_quotient_types := ty :: !known_quotient_types
   fun is_quotient_type ty =
     List.exists (fn q => same_type (q, ty))
       (!known_quotient_types @ quotient_types ())
   ```

   This keeps `real`/`rat` as *data* (seeded once), makes the set
   extensible, and removes the control-flow special case. Delete
   `is_named_quotient`.

3. **Principled alternative** (if feasible without an upstream change):
   ensure the `real`/`rat` `QUOTIENT` theorems land in the `"quotient"`
   set so `quotient_types ()` finds them and *no* seed list is needed —
   then `is_quotient_type` collapses to the `quotient_types ()` check
   alone. This is the true single-source-of-truth fix but likely requires
   touching `realTheory`/`ratTheory`, outside `HolRefute`.

**Cost of status quo:** any quotient type not literally named `real`/`rat`
and not caught by `quotient_types ()` gets the generic (wrong)
explanation, and the hardcoded names silently rot if the types are
renamed.

### Risk

Very low — diagnostic message only; no search-behaviour change.

---

## Testing (both parts)

Full selftest corpus in `selftest.sml`. From `src/HolRefute`:

```
Holmake && Holmake selftest.exe && ./selftest.exe
```

Part A: focus on selftests exercising `num`/`int`/`char`/word goals,
`A -> B` function generation over finite domains, and exhaustive
completeness (`NoCounterexample` results that depend on a finite type's
cardinality). Part B: any selftest asserting the "quotient type" message
for `real`/`rat`.

## Recommendation

Part B is a clean win — do it. Part A is worthwhile **iff** you expect to
add more primitive types or want user-registered finite types with real
cardinality; otherwise the current `numkind` is a contained, working
special case and the churn (a public `custom_gen` type change touching
completeness-critical code) may not pay for itself yet. If deferred,
leave a short comment at `datatype numkind` pointing at this plan.
