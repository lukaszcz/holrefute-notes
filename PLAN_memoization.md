# Plan: memoize `enumerate`/`spec_of` (and `cardinality`)

## Problem

In `src/HolRefute/Refute_Gen.sml`:

- `spec_of` (`:204`) is cached, but in a **linear list** (`spec_cache :
  cache_entry list ref`, `:31`); `cached_spec` (`:55`) does an O(n) scan
  comparing `type_key` then `same_type` on every call.
- `enumerate` (`:499`) has **no cache at all**. It materialises a type's
  full finite universe via cross-products (`term_products (List.map
  enumerate args)`, `:514`; `function_terms`, `:530`) every single time
  it is called.
- `cardinality` (`:450`) is likewise uncached and self-recursive.

`enumerate ty` depends only on `ty` and the current generator
registrations — it is loop-invariant with respect to the search. But the
compute backend re-invokes it on every visit of a `Gen` node:

```
Refute_QC.sml:413   case Refute_Gen.enumerate ty of ...   (* per visit *)
```

For nested generators (`Gen x. Gen y. Test`), the inner `Gen` is visited
once per value of every enclosing generator, so its universe is rebuilt
`N` times instead of once — **O(N²)** list construction, compounding
multiplicatively with nesting depth. The same uncached pattern recurs at:

- `Refute_QC.sml:260` `exhaustive_function` — `enumerate` of the whole
  `fun` type, per call;
- `Refute_QC.sml:519` `random_function` — `enumerate dom` per function
  value drawn.

**Cost:** repeated full re-enumeration of fixed, loop-invariant domains
during nested exhaustive search, plus an O(#distinct-types) scan on every
`spec_of`.

## Key invariant that makes memoization safe

`spec_of`, `enumerate` and `cardinality` are pure functions of `ty` plus
the registration state (`user_generators`, `abstract_specs`, TypeBase,
theory context). **Every** mutator of that state already funnels through
`invalidate_cache` (`:70`):

- `register_generator` (`:86`),
- `abstract_generator` (`:403`),
- the `Theory.register_hook` (`:72`).

So a single invalidation point can correctly clear all three memos
together. This is what makes the change behaviour-preserving: results are
identical, only recomputation is elided, and any state change flushes
everything.

Universe sizes are bounded: `cardinality` caps products/sums/powers at
`enum_cap = 256` (`cap_product`/`cap_sum`/`cap_power`), and `enumerate`
is gated by `cardinality` (`:555`), so memoized universes are ≤ ~256
elements — no memory blow-up, no long-lived large captures.

## Design

### 1. Replace the `spec_cache` list with a `Redblackmap`

Key types directly by `Type.compare` (a total order), giving O(log n)
lookup and dropping the `type_key`/`cache_key`/`cache_entry` machinery
(`:28–29`, `:37–44` — verify `type_key` has no other users first; grep
shows only `cached_spec`/`cache_spec`).

```sml
val spec_cache : (hol_type, genspec) Redblackmap.dict ref =
  ref (Redblackmap.mkDict Type.compare)

fun cached_spec ty = Redblackmap.peek (!spec_cache, ty)
fun cache_spec ty spec =
  spec_cache := Redblackmap.insert (!spec_cache, ty, spec)
```

### 2. Add an `enumerate` memo

```sml
val enumerate_cache : (hol_type, term list option) Redblackmap.dict ref =
  ref (Redblackmap.mkDict Type.compare)
```

Wrap `enumerate` so it checks the memo first and stores the final result
(the whole `term list option`, including the `NONE`/`NoGenerator` case):

```sml
fun enumerate ty =
  case Redblackmap.peek (!enumerate_cache, ty) of
      SOME cached => cached
    | NONE =>
        let
          val result = (* existing body: cardinality gate + from_spec *)
        in
          enumerate_cache :=
            Redblackmap.insert (!enumerate_cache, ty, result);
          result
        end
```

The internal recursive `enumerate` calls (`datatype_terms`,
`function_terms`) now hit the memo automatically, so a shared sub-type
(e.g. the element type of two datatypes) is enumerated once per flush.

### 3. (Recommended) memoize `cardinality` the same way

`cardinality` is self-recursive (`datatype_cardinality` → `cardinality
args`; `GenFun` → `cardinality dom/rng`) and is called on `enumerate`'s
gate path. Same pattern:

```sml
val cardinality_cache : (hol_type, int option) Redblackmap.dict ref =
  ref (Redblackmap.mkDict Type.compare)
```
with a peek/insert wrapper around the existing body.

### 4. Extend `invalidate_cache` to clear all three

```sml
fun invalidate_cache _ =
  (spec_cache := Redblackmap.mkDict Type.compare;
   enumerate_cache := Redblackmap.mkDict Type.compare;
   cardinality_cache := Redblackmap.mkDict Type.compare)
```

This is the single correctness-critical line: every existing
`invalidate_cache` caller now flushes the new memos too, keeping them
coherent with `spec_cache`. No new invalidation sites are needed because
all registration mutators already call it.

### Note: no call-site changes needed

All three memos live inside `Refute_Gen`, so the compute/random backends
(`Refute_QC.sml`) get the speedup for free — `Refute_Gen.enumerate ty` at
`:413`, `:260`, `:519` becomes an O(log n) hit after the first
materialisation. No edits in `Refute_QC.sml`.

## Alternative considered (and why the memo is better)

One could instead hoist the loop-invariant `enumerate ty` out of the
compute backend's `gen` callback — e.g. precompute each `Gen` node's
value list once at plan-compile time. That fixes the O(N²) in the compute
backend only, and misses `exhaustive_function` and `random_function`. The
type-keyed memo is more general (covers every call site and shares work
across sibling types) for the same complexity, so prefer it. If profiling
later shows the memo's per-lookup `Type.compare` cost matters on the
hottest node, the two are composable: precompute the node's list *from*
the memo at compile time.

## Behaviour preservation

- Identical return values (same lists, same order — construction is
  deterministic); callers treat the lists immutably, so sharing a
  memoized value across calls is safe.
- Recursion within a single `spec_of`/`enumerate`/`cardinality`
  evaluation caches intermediates exactly as the current list cache does;
  no re-entrancy hazard (checks/inserts are synchronous, single-threaded
  per call).
- `NoGenerator`/`NONE` outcomes are memoized as-is, so failure classifi-
  cation is unchanged.
- All caches flush on any registration or theory change (unchanged set of
  triggers).

## Step-by-step

1. `spec_cache` → `Redblackmap`; rewrite `cached_spec`/`cache_spec`;
   delete `type_key`/`cache_key`/`cache_entry` if unused elsewhere.
2. Add `enumerate_cache`; wrap `enumerate` with peek/insert.
3. Add `cardinality_cache`; wrap `cardinality` with peek/insert.
4. Extend `invalidate_cache` to reset all three.
5. Confirm `Redblackmap` is in `INCLUDES`' transitive deps (it is part of
   `portableML`, already available).

## Testing

From `src/HolRefute`:

```
Holmake && Holmake selftest.exe && ./selftest.exe
```

The selftest corpus is the correctness oracle — results must be
byte-identical before/after (memoization is transparent). For the
performance goal, add/inspect a nested-generator case (`Gen x. Gen y.
Test` over two finite datatypes of size N) and confirm wall-clock scales
~linearly rather than quadratically in N; the caching itself is validated
by the unchanged corpus output.

## Risk

Low. Pure performance change behind an already-centralised invalidation
point. The one thing to get right is step 4 — every new memo must be in
`invalidate_cache`, or a stale universe could survive a `register_*`
call. Keep the diff to these caches only.
