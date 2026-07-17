# M3 research: nitpick_model.ML — reconstructing HOL counterexamples from Kodkod instances, and the HOL4 port

Date: 2026-07-16.
Milestone: M3 (Kodkod core), `Refute_ModelFinder_Model`.

**Method.** Read in full: `.agent-files/source/nitpick_model.ML`
(1037 lines) and the caller side `.agent-files/source/nitpick.ML`
(999 lines). Helper semantics verified by reading the exact
definitions in `nitpick_rep.ML`, `nitpick_scope.ML`,
`nitpick_util.ML`, `nitpick_peephole.ML`, `nitpick_hol.ML`,
`nitpick_nut.ML`, `nitpick_preproc.ML`, `kodkod.ML` (line refs given
per file). HOL4 APIs verified against signatures in this repo
(paths given). Baseline treated as verified:
`research/nitpick-implementation.md`, `PLAN.md` §2.2 item 7, §3.2,
§3.6. Every claim carries a line reference; anything I could not
verify is marked **[unverified]**.

All bare line numbers refer to `nitpick_model.ML` unless prefixed
with a file name.

## Table of contents

1. [Overview and caller-side data flow](#1-overview-and-caller-side-data-flow)
2. [The instance→term algorithm per rep](#2-the-instanceterm-algorithm-per-rep)
3. [Datatype value reconstruction](#3-datatype-value-reconstruction)
4. [Function, set, and map values](#4-function-set-and-map-values)
5. [nat/int/word decoding](#5-natintword-decoding)
6. [Special displays and atom naming](#6-special-displays-and-atom-naming)
7. [Constant postprocessing: skolems, evals, specials](#7-constant-postprocessing-skolems-evals-specials)
8. [eval-term evaluation in the model](#8-eval-term-evaluation-in-the-model)
9. [Term postprocessors](#9-term-postprocessors)
10. [Free-variable assignment extraction and certifiability](#10-free-variable-assignment-extraction-and-certifiability)
11. [HOL4 mapping](#11-hol4-mapping)
12. [M4-only parts; M3 subset closure](#12-m4-only-parts-m3-subset-closure)
13. [Open design questions for the plan](#13-open-design-questions-for-the-plan)

---

## 1. Overview and caller-side data flow

### 1.1 How instances arrive

`Kodkod.solve_any_problem` returns
`KK.Normal of (int * raw_bound list) list * int list * string`
(kodkod.ML:155 area; `type raw_bound = n_ary_index * int list list`,
kodkod.ML:300) — for each satisfiable problem index `j`, the
instance is a list of `(relation, tuples)` where each tuple is an
`int list` of atom indices. In `nitpick.ML`:

- `solve_any_problem` (nitpick.ML:690–784) partitions the SAT
  results into `lib_ps` (unsound problems → potential models) and
  `con_ps` (sound problems → genuine models) at nitpick.ML:710–712.
- Each hit calls `print_and_check_model genuine bounds ext`
  (nitpick.ML:610–689) with the `problem_extension`
  `{free_names, sel_names, nonsel_names, rel_table, unsound, scope}`
  (nitpick.ML:156–164) captured at problem-construction time
  (nitpick.ML:566–569).
- `print_and_check_model` calls `reconstruct_hol_model`
  (nitpick.ML:622–627) → `(reconstructed_model : Pretty.T,
  codatatypes_ok : bool)`, computes
  `genuine_means_genuine = got_all_user_axioms andalso none_true wfs
  andalso sound_finitizes andalso total_consts <> SOME true andalso
  codatatypes_ok` (nitpick.ML:628–631), prints
  "Nitpick found a [potentially spurious | | quasi genuine] model
  for <scope>:" plus the indented model (nitpick.ML:633–644), then
  hints (lonely bool var / type constraint, nitpick.ML:646–651;
  "Try again with ..." option list naming `user_axioms`, `wf`,
  `finitize`, `total_consts`, `bisim_depth`, nitpick.ML:653–679).
- Outcome strings `genuine`/`quasi_genuine`/`potential`/`none`/
  `unknown` (nitpick.ML:140–144) are decided in `run_batches`
  (nitpick.ML:899–924).

Key deviation for the port: Isabelle's reconstruction returns *only
a Pretty.T* — the model is never reified as data. Our
`Refute_ModelFinder_Model` must instead return the structured
`Refute_Core.counterexample` record (bindings/evals/scope/stats,
`src/HolRefute/Refute_Core.sml:20–28`) and let §3.6's one formatter
print it.

### 1.2 Entry point signature

`reconstruct_hol_model : params -> scope
 -> (term option * int list) list        (* formats *)
 -> (typ option * string list) list      (* atomss  *)
 -> (string * typ) list                  (* real_frees *)
 -> (string * typ) list                  (* pseudo_frees *)
 -> nut list -> nut list -> nut list     (* free/sel/nonsel names *)
 -> nut NameTable.table                  (* rel_table *)
 -> Kodkod.raw_bound list                (* the instance *)
 -> Pretty.T * bool` (lines 37–41, 902–1035).

`pseudo_frees` is always `[]` from `nitpick.ML` proper
(nitpick.ML:297); `real_frees = fold Term.add_frees conj_ts []`
(nitpick.ML:298). `tuple_list_for_name rel_table bounds name`
(190–191) resolves a nut name to its Kodkod relation via `the_rel`
(nitpick_nut.ML:401) and returns that relation's tuple list;
a `NUT` exception (name not relational) yields `[[]]`.

### 1.3 Output blocks

`reconstruct_hol_model` assembles (1013–1031):

- "Free variable:" block — always shown (1023).
- "Skolem constant:" block — shown if `show_skolems` (1024).
- "Evaluated term:" block — always shown (1025); eval names are the
  nonskolem nonsel names whose nickname starts with `eval_prefix`
  (1015–1017); the `bisim`/`bisim_iterator_max` internals are
  filtered out (1018–1020).
- "Type:" block — if `show_types` (992–997): per deep datatype (plus
  synthetic `nat`/`int` "integer datatype" rows, 984–991), prints
  `T = {v1, v2, ...}` via `all_values_of_type`, appending the `…`
  marker when the type is incomplete (`fun_from_pair complete false`,
  980–983).
- "Constant:" block — if `show_consts` (1026–1028).
- Fallback `"Empty assignment"` (1031).

Each assignment line is `pretty_for_assign` (948–971): LHS from the
name (Free term, or `user_friendly_const` for constants), operator
from `assign_operator_for_const` (846–854: `<=` for `ubfp_prefix`
consts, `>=` for `lbfp_prefix`, else `=`), RHS decoded by
`term_for_rep`. If the name's rep is `Any` (never got a relation),
the RHS is `Const ("undefined", T')` (961–962).

The second component of the result is the codatatype
well-formedness bool: `bisim_depth >= 0 orelse
forall is_codatatype_wellformed codatatypes` (1032–1034) — M4.

---

## 2. The instance→term algorithm per rep

The core is `reconstruct_term` (368–670), a big local-function nest
whose final composition is
`postprocess_subterms [] o polish_funs [] o unarize_unbox_etc_term
 oooo term_for_rep maybe_opt []` (668–669). The rep language
(nitpick_rep.ML:67–74) is
`Any | Formula of polarity | Atom of int*int | Struct of rep list |
 Vect of int*rep | Func of rep*rep | Opt of rep`;
`arity_of_rep` (nitpick_rep.ML:117–124) gives the number of atom
columns each rep occupies in a tuple.

`term_for_rep maybe_opt seen T T' R jss` takes the *actual* type
`T`, the *display* type `T'`, the rep `R`, and the tuple list `jss`
(each `js : int list` of length `arity_of_rep R`):

- **Atom (k, j0)**, `jss = [[j]]` (623–625): checks
  `j0 <= j < j0+k`, delegates to `term_for_atom seen T T' (j-j0) k`.
  Anything else raises `REP`.
- **Struct [R1, R2]** for `T = T1 × T2`, `jss = [js]` (626–635):
  splits `js` at `arity_of_rep R1` (`chop`, 629–630) and builds
  `Pair (term_for_rep true … R1 [js1]) (term_for_rep true … R2 [js2])`.
  Note: only binary Structs are handled here (products are
  right-nested binary in Nitpick).
- **Vect (k, R')**, `jss = [js]` (636–637 → `term_for_vect`,
  613–622): the vector is a total function graph. Domain type
  `T1 = pseudo_domain_type T`, range `T2`; the k domain values are
  `term_for_atom seen T1 T1 j k` for `j = 0..k-1` (619), the k range
  values are decoded from consecutive `arity_of_rep R'`-sized chunks
  of `js` (`chunk_list`, 620–621); assembled by
  `make_fun_or_set true T T1 T2 T'` (618) — the `true` means the
  function may be partial/approximate (Vect of Opt inner rep).
- **Func (R1, Formula Neut)**, i.e. boolean-range functions and
  sets (638–648): `jss1 = all_combinations_for_rep R1`
  (nitpick_rep.ML:312, the full cartesian domain enumeration);
  domain terms `ts1` decoded per combination (643); range terms
  `ts2` are `True`/`False` by membership `member (op =) jss js`
  (644–647, via `Atom (2,0)` and `int_from_bool`). Assembled by
  `make_fun_or_set maybe_opt …` (648): a *set term* if `T` is a
  `set` type, else a plain function (§4).
- **Func (R1, R2)** general (649–659): tuples are split at
  `arity1 = arity_of_rep R1` and grouped by domain prefix
  (`AList.group (op =) (map (chop arity1) jss)`, 656); every domain
  combination in `jss1` is looked up, missing entries default to the
  empty tuple list (657–658) — which only decodes without error when
  `R2` is an `Opt` (see next); assembled by `make_fun_or_set`.
- **Opt R** (660–662): `if null jss then Const (unknown, T)` — the
  `?` value — `else term_for_rep true … R jss` (the `maybe_opt` flag
  is forced to `true` below an Opt).
- everything else raises `ARG` (663–666).

The `maybe_opt` flag threading: the top-level call passes
`not (is_fully_representable_set name)` (965;
`is_fully_representable_set`, nitpick_nut.ML:622–637: non-Opt rep
and syntactically a free set / singleton / converse / sel-image).
`maybe_opt = true` is what licenses the *unrepresentative* `…`
element in sets/maps and the `opt_flag` base in function graphs
(§4, §6).

For **atoms** (`term_for_atom`, 500–612), dispatch is on the type:

- `T = _ fun` or `_ set` (500–503): an atom *encodes* a whole
  function/set: `term_for_fun_or_set` (487–499) re-expands index
  `j` into a `Vect (k1, Atom (k2,0))` tuple via
  `nth_combination (replicate k1 (k2,0)) j`
  (nitpick_util.ML:178–183 — little-endian mixed-radix digits) and
  recurses. `k1`/`k2` are the domain/range cardinalities from
  `card_assigns` (489–490).
- `T = T1 × T2` (504–513): `j` is split as
  `(j div k2, j mod k2)` with `k1 = card T1`, `k2 = k div k1`, and
  paired. (The source carries a `### k2 or k1? FIXME` comment at
  511 — the split uses `k2` as the low radix.)
- `prop` (514–515): as bool wrapped in `Trueprop`.
- `bool` (516–517): `j = 0 ⇒ False`, else `True` (False is atom 0).
- fallthrough (518–612): `nat`, `int`, fp-iterators, bisim
  iterators (§5), then datatypes (§3), else — no datatype spec, or
  `deep = false` — an *unnameable atom*
  `nth_atom thy atomss pool T j` (527–529, §6).

---

## 3. Datatype value reconstruction

Lines 527–612 (`term_for_atom`, datatype branch with
`SOME {co, constrs, ...} = data_type_spec data_types T`;
`data_type_spec` looks up by type, nitpick_scope.ML:100–101; record
fields nitpick_scope.ML:73–81).

Algorithm — constructor trees from discriminator/selector
relations:

1. `real_j = j + offset_of_type ofs T` (540) — bounds tuples use
   global atom indices; `offset_of_type` (nitpick_scope.ML:132–135).
2. **Which constructor?** For every constructor, fetch the tuple
   list of its *discriminator* relation
   (`tuples_for_const o discr_for_constr o #const`, 538–539;
   `discr_for_constr` builds the `Nitpick$discr…` name,
   nitpick_hol.ML:915). The constructor whose discriminator
   contains `[real_j]` wins (541–545, `get_first … |> the`).
3. **Argument indices.** For each argument position of the winning
   constructor, get the selector constant
   (`binarized_and_boxed_nth_sel_for_constr`,
   nitpick_hol.ML:930…), find its nut in `sel_names` to learn the
   selector's rep `R` (551–557), take `arg_R = snd (dest_Func R)`
   (558), and filter the selector relation's tuples to those whose
   head is `real_j`; the tails are the argument's tuple list
   (559–562): `arg_jsss`.
4. **Recurse.** Each argument value is
   `term_for_rep true seen argT argT arg_R arg_jss` (579–580).
   Because constructor args were uncurried into one tuple by
   preprocessing, the arg terms are re-tupled with
   `mk_tuple (HOLogic.mk_tupleT uncur_arg_Ts)` and split back with
   `dest_n_tuple (length uncur_arg_Ts)` (581–582; `mk_tuple`
   338–342).
5. **Assemble** `list_comb (Const constr_x, ts)` (594), unless one
   of the special constructors applies:
   - `Word` → numeric literal via `value_of_bits` (568–571, §5) —
     binary ints, M4.
   - `Abs_Frac` → `frac_from_term_pair` (584–589;
     nitpick_hol.ML:471–477 builds `n1/n2` with `divide`) — Frac
     ersatz for rat/real, M4.
   - typedef/quotient abstraction (`is_abs_fun ctxt constr_x`
     nitpick_hol.ML:750, or `Quot`) → wrap the single argument in
     the declared display constant `abs_name` (`nitpick_abs`,
     mixfix `⟪_⟫`/`"_"`, 102–105, 590–592) — M4.

**Cyclic/coinductive ω display (M4, hook only in M3).** For
codatatypes (`co = true`):

- `seen : (typ * int) list` tracks the datatype atoms on the
  current path; on entry the pair is consed (574).
- If `(T, j)` is already in `seen` (with the last element dropped
  when `unfold` is set — used by `all_values_of_type` to print the
  one-step unfolding), return `cyclic_var ()` — a `Var` named after
  the atom (536–537, 565–567) instead of recursing forever.
- After building `t`, if the cyclic var occurs in it, the value is
  displayed as `The (λω. ω = t[ω])` (596–608; binder name
  `cyclic_co_val_name = "ω"`/ASCII `"w"`, 81). The inner
  `else cyclic_atom ()` branch at 604–605 is dead code (guarded by
  the same `co` twice, 599).
- `all_values_of_type` (349–367) detects leftover cyclic constants
  by the `cyclic_const_prefix` (`ξ`/`X`, 82–83) and prints
  `t = <one-step unfolding>` (360–364).
- `unfold_outer_the_binders` (858–862) and `bisimilar_values`
  (864–878) re-check pairwise non-bisimilarity of all codatatype
  values to depth `sum of cards` (`is_codatatype_wellformed`,
  939–947) → the `codatatypes_ok` result (1032–1034).

M3 must keep: the `seen` parameter in signatures and the `co` field
in the datatype spec (always false in M3), returning
`codatatypes_ok = true` unconditionally.

---

## 4. Function, set, and map values

All three go through `make_fun_or_set maybe_opt T T1 T2 T' ts1 ts2`
(473–485): zip domain/range term lists, sort by domain term
(`nice_term_ord`, 161–169 — numeric literals compare as reals,
otherwise structural), then:

- **Sets** (`T = _ set`): sort entries True-first
  (`truth_const_sort_key`: True "0", unknown "1", False "2",
  334–336), then `make_set` (400–424):
  - builds `insert x (insert y {})` chains over
    `Const (Set.empty)` (403–404);
  - entries with value `False` are dropped, entries with value
    `True` inserted plainly, entries whose value is *neither*
    (three-valued unknown) are inserted wrapped in the declared
    `maybe_name` constant (`nitpick_maybe`, postfix mixfix
    `_⁇`/`_?`, 98–100) — i.e. `x?` means "may or may not be in the
    set" (410–417);
  - if `maybe_opt` and the element type is not complete
    (`is_complete_type`, nitpick_scope.ML:110–122: complete =
    every value of the true type is represented), an
    `insert … ∅` element (`unrep_name` constant) is added at the
    tail (405–408) — the set may contain unrepresented elements;
  - if *all* entries are unknown, the whole set collapses to
    `Const (unknown, set_T)` = `?` (419–422).
- **Functions**: `make_plain_fun maybe_opt T1 T2` (241–248) builds
  a `fun_upd` chain — literally
  `fun_upd (fun_upd base t1a t2a) t1b t2b` with
  `base = Const (opt_flag | non_opt_flag, T1 --> T2)` (243–247);
  the flags are the internal names `Nitpick.opt`/`Nitpick.non_opt`
  (84–85). Then `unarize_unbox_etc_term` (482; §12) and
  `format_fun` (483–485), which re-curries/uncurries the chain to
  match the user-facing type derived from the `format` option
  (284–332, using `factor_out_types` 215–237, `break_in_two`
  265–271, `pair_up` 273–280, `do_curry`/`do_uncurry`/`do_arrow`
  288–319).

The chains are then cleaned by `polish_funs` (441–472), applied
once at the very end (668):

- if the function's range is an `option` type and it is a plain
  fun chain, rebuild it as a **map**: `make_map` (425–440) produces
  `fun_upd` chains over `Const (Map.empty)` dropping `None` entries
  (429–433), and when `maybe_opt` and the domain type is
  incomplete, appends the marker entry `… ↦ Some ?`
  (`update_const $ … $ Const (unrep_name, T1) $ (Some $ Const
  (unknown, T2'))`, 434–438);
- entries whose range value is `?` (unknown) are deleted:
  `fun_upd f x ? ⇒ f` (456–459);
- the base flag constant is replaced by a lambda:
  `Abs ("x", T1, Const (irrelevant | unknown, T2))` — `λx. _` if
  the domain is complete (all points enumerated ⇒ base
  unreachable ⇒ *irrelevant*), `λx. ?` if not (463–471).

So the final display form of a function value is Isabelle's
`(λx. _)(a := b, c := d)` idiom: **a fun_upd chain over a lambda
whose body is the `_` or `?` marker constant** — not a
case-expression, not a finite map. `dest_plain_fun` (254–263) is
exported for consumers (e.g. `nitpick_tests.ML`) and accepts both
the flag-const base and the post-polish `Abs` base, returning
`(maybe_opt, (args, values))`.

---

## 5. nat/int/word decoding

Unary encoding (M3):

- `nat`: atom index *is* the value — `HOLogic.mk_number nat_T j`
  (519–520).
- `int`: `HOLogic.mk_number int_T (int_for_atom (k, 0) j)`
  (521–522); `int_for_atom` (nitpick_peephole.ML:135–136) maps atom
  `j` to `if j <= k div 2 then j else j - k` — i.e. atoms
  `0..k div 2` are `0..k div 2`, the rest wrap to negatives
  (`min_int_for_card k = ~k div 2 + 1`, nitpick_peephole.ML:132–133).
- fp iterator types: `k - j - 1` as a nat (523–524) — the iterator
  counts *down*; `bisim_iterator`: `j` as a nat (525–526). (Display
  only; both are internal types.)

Binary encoding (M4): the `Word` constructor branch (568–571)
computes `value_of_bits` (374–381): each bit atom `j` (offset by
`offset_of_type ofs unsigned_bit`) contributes `2^j`, with the
top bit (`j = bits`) negated for the signed case — two's
complement. Result rendered as a `nat` or `int` literal depending
on whether `T = unsigned_bit word` (569–571).

---

## 6. Special displays and atom naming

### 6.1 The marker vocabulary

Defined at 73–85:

| marker | ML value | meaning | produced at |
|---|---|---|---|
| `_` | `irrelevant = "_"` (73), a `Const` with that literal name | value can never be consulted (function base over a *complete* domain) | polish_funs 463–469 |
| `?` | `unknown = "?"` (74), a `Const` | truly unknown/unrepresented value: `Opt` rep with empty tuple set (660–661); all-unknown set (419–422); function base over an *incomplete* domain (463–469); map marker range (437) |
| `…` | `unrep_mixfix` (75), rendered `\<dots>` or ASCII `"..."` | "there exist further, unrepresented elements": set tail element (405–408), map marker domain (434–438), Types-block suffix for incomplete types (980–983) |
| `x?` | `maybe_mixfix` (76) postfix on an element | set membership is three-valued-unknown for `x` (410–417) |
| `⟪t⟫` | `abs_mixfix` (79) | typedef/quotient abstraction wrapper (590–592) — M4 |
| `ω`, `ξ` | `cyclic_co_val_name` (81), `cyclic_const_prefix` (82–83) | cyclic codatatype values (§3) — M4 |
| `t.base`, `t.step` | `base_mixfix`/`step_mixfix` (77–78) | fixpoint base/step copies of unrolled predicates (811–816) — M4 |

`irrelevant` and `unknown` are raw `Const`s with non-identifier
names; `unrep`, `maybe`, `abs`, `base`, `step` are *actually
declared* one-shot global constants with mixfix syntax by
`add_wacky_syntax` (91–117), executed per reconstruction on a
throwaway theory (915). At print time, `pretty_term_auto_global`
(880–899) (a) replaces both `irrelevant` and `unknown` constants by
`Term.dummy` (882–883) — the dummy pattern, which Isabelle prints
as `_` (note: in current sources this *collapses* `?` into `_`
typographically; the `?`/`_` distinction survives in the term
structure and in `make_set`/`make_map` docs but not in the final
rendering of these two constants) — and (b) declares fake global
constants for the invented atom names so they print unqualified
(885–897).

### 6.2 Atom auto-naming and the `atoms` option

`nth_atom_name thy atomss pool prefix T j` (135–152):

1. `ss = these (triple_lookup (type_match thy) atomss T)` — the
   user's `atoms` option, a per-type (or default) list of names
   (`atomss : (typ option * string list) list`, threaded from
   params; `triple_lookup` nitpick_util.ML:207).
2. `m = nth_atom_number pool T j` (121–128): a mutable per-type
   pool assigns numbers **in order of first appearance** — first
   distinct atom of `T` seen gets 1, next gets 2, etc. (the pool
   stores seen indices newest-first; a hit at position `n` returns
   `length js - n`).
3. If `m <= length ss`, the user's name `nth ss (m-1)` is used.
4. Otherwise: for `Type (s, _)` the name is
   `prefix ^ <first letter of shortest_name s> ^ atom_suffix s m`
   ("s" for `string`, 142–149); for `TFree (s, _)` it is the tyvar
   name without the leading `'` plus suffix (150). `atom_suffix`
   (130–133) is `nat_subscript m` (subscript digits in symbol mode,
   plain digits under ASCII print mode, nitpick_util.ML:238–239),
   preceded by a subscript comma if the base name already ends in a
   digit. So: type `'a` → `a₁ a₂ …`; type `mytype` → `m₁ m₂ …`.

`nth_atom` (154–155) makes the value a `Const (name, T)` — a *fake
constant*, printable thanks to `pretty_term_auto_global`'s fake
declarations. Used for non-datatype ("shallow" or specless) types
(528–529) and for `all_values_of_type` enumeration (349–367).

### 6.3 Skolem constant display

Skolem constants (from preprocessing's skolemization) have
nicknames containing `skolem_prefix = "Nitpick$sk"`
(nitpick_hol.ML:310); `is_skolem_name` (nitpick_nut.ML:328–331)
partitions them out of `nonsel_names` (1013–1014) into the
"Skolem constant:" block (1024). Display: `user_friendly_const`'s
skolem branch (821–831) looks up the recorded enclosing
universally-bound variable names `ss = the (AList.lookup (!skolems)
s)`, splits the skolem's binder types into the `length ss` context
arguments and the rest, and shows
`λ<bound vars>. <original_name>` — e.g. a skolem for `∃y. P x y`
displays as the line `y = (λx. y_value_graph)` (an explicit
function of the universals in scope). `const_format` (680–698)
records `[k, arity-k]` so the `format` machinery keeps the context
arguments grouped.

---

## 7. Constant postprocessing: skolems, evals, specials

`user_friendly_const` (748–844) undoes every preprocessing renaming
when displaying a `ConstName`:

- `special_prefix` (750–788): specialized constants are re-expanded
  to the original constant applied to the recorded static arguments
  with fresh `Var`s (`arg_var_prefix = "x"`, 80) for the missing
  positions, λ-abstracted (786) — M3 if specialization lands in M3,
  else M4.
- `uncurry_prefix` (789–804): rebuilds the tupled type — M4
  (uncurrying accompanies boxing).
- `unrolled_prefix` (805–810): displays as
  `λ<iter var>. <original>` — M4 (predicate unrolling).
- `base_prefix`/`step_prefix` (811–816): wraps in the declared
  `nitpick_base`/`nitpick_step` display constants — M4 (star-linear
  predicates).
- `quot_normal_prefix` (817–820): shows
  `Nitpick.quotient normal form` — M4 (quotients).
- `skolem_prefix` (821–831): §6.3 — M3.
- `eval_prefix` (832–835): replaces the constant by the *original
  eval term* `nth evals j` — M3 (§8).
- default (836–841): strips the internal name back to the original
  (`original_name`, nitpick_hol.ML:327–331 strips `Nitpick$…$`
  segments), except selectors keep their names (comment 837–838).

All results are unboxed/uniterized and name-shortened (842–843).
`lookup_format`/`format_type`/`format_term_type`/`intersect_formats`
(700–746) implement the user `format` option (grouping curried
arguments into tuples for display); `repair_special_format`
(743–746) adjusts formats across specialization.

---

## 8. eval-term evaluation in the model

There is **no evaluator**. The mechanism (all M3):

1. User `eval` terms are added to `conj_ts` so their types/frees
   are part of the problem (nitpick.ML:256, 266).
2. Preprocessing adds, per eval term `t` (index `j`), a
   *definitional axiom* `Nitpick.eval<j> ≡ t`
   (`eval_axiom_for_term`, nitpick_preproc.ML:875–876), folded in
   as a def axiom (nitpick_preproc.ML:1029–1035). So the solver
   itself assigns the constant `Nitpick.eval<j>` a relation value
   consistent with `t` in the found model.
3. At reconstruction, nuts named `eval<j>` are recognized by prefix
   (1015–1017; `is_eval_name` nitpick_nut.ML:333–335), always
   displayed in the "Evaluated term:" block (1025), with LHS
   rewritten back to the original term (832–835) and the operator
   from `assign_operator_for_const` (846–854) — `=` normally, `<=`/
   `>=` when the eval term got approximated as an under-/
   over-approximated fixpoint (`ubfp_prefix`/`lbfp_prefix`).

**Failure behavior:** if the eval constant never received a
relation (rep `Any`), the RHS prints as the constant `undefined`
(961–962); if its rep is `Opt` and the tuple set is empty, it
prints as `?` (660–661). No exception paths.

Port note: our `Refute_Cert.certify` already recomputes evals by
substitute-and-EVAL (`src/HolRefute/Refute_Cert.sml:90`, falling
back to a `?`-named variable on failure, line 36–39). For the MF
backend the model-decoded value is strictly more capable (works for
non-executable eval terms); the def-axiom trick is the faithful
port. See §13 Q7.

---

## 9. Term postprocessors

API (19–20, 27–33, 61–69, 171–188):

```
type term_postprocessor =
  Proof.context -> string -> (typ -> term list) -> typ -> term -> term
val register_term_postprocessor :
  typ -> term_postprocessor -> morphism -> Context.generic -> Context.generic
val register_term_postprocessor_global : typ -> term_postprocessor -> theory -> theory
val unregister_term_postprocessor(_global) : …
```

Storage is a `Generic_Data` alist `(typ * term_postprocessor) list`
(64–69); the morphism is ignored (comment "TODO: Consider
morphism.", 174–176). Re-exported by `nitpick.ML` (67–69, 151–154).

Application: inside `reconstruct_term`, `postprocess_term` (385–392)
— skipped for function types — looks the (sub)term's type up with
`varified_type_match` (344–347: the registered pattern type is
varified, then `strict_type_match`, so a registration for `real`
also catches instances), and applies
`postproc ctxt maybe_name all_values T t`. The arguments handed to
the postprocessor: the `maybe_name` marker constant name, and
`all_values : typ -> term list` = `all_values_of_type … 0` (382–384,
349–367) so the postprocessor can enumerate the model's values of
any type. `postprocess_subterms` (393–399) applies it bottom-up to
every subterm (and is the outermost stage of reconstruction, 668).

**Who uses it:** in the Isabelle distribution the registration
sites are for the `Frac`-represented types (`rat`, `real` — via
`register_frac_type` machinery in `Nitpick.thy`/`nitpick_hol.ML`)
**[unverified — registration site not in the copied sources; the
Frac decoding visible here is the `Abs_Frac` branch at 584–589]**.
This is M4+.

**M3 hook:** implement the registry (a `ref`-based alist keyed by
`hol_type` with match-up-to-instantiation, matching HOL4's
`matchLib`/`Type.match_type`), call it at the same point
(bottom-up, non-function subterms), ship it empty. Signature port:
`type term_postprocessor = {maybe_name: string,
all_values: hol_type -> term list} -> hol_type -> term -> term`
(no Proof.context in HOL4).

---

## 10. Free-variable assignment extraction and certifiability

### 10.1 What Isabelle extracts

`free_name_for_term` (1005–1012) matches each goal free `(s, T)`
(from `real_frees`) against the `free_names` nuts by nickname and
unboxed type; unmatched frees become `FreeName (s, T, Any)` (rep
`Any` ⇒ prints `undefined`). The value for each is
`tuple_list_for_name rel_table bounds name |> term_for_rep
(not (is_fully_representable_set name)) false T T' (rep_of name)`
(963–966). That pair — `Free (s, T')` and the decoded value term —
is exactly the binding list our
`Refute_Core.counterexample.bindings : (term * term) list`
(`src/HolRefute/Refute_Core.sml:24`) needs; Isabelle just never
reifies it. **Port requirement: `Refute_ModelFinder_Model.reconstruct` must
return `{bindings, evals, skolems, consts, types, codatatypes_ok}`
as data, with pretty-printing done by §3.6's formatter.**

Skolem values are *not* goal-free bindings: they are witnesses for
existentials inside the (negated) goal. For certification only the
outer universals' witnesses are needed — inner existentials get
re-checked by EVAL itself. Skolem assignments therefore belong in
the report (display block) but not in `bindings`.

### 10.2 Typing subtleties

- The nut-level type `T` can be boxed/arized; display uses
  `uniterize_unarize_unbox_etc_type` (953, 1007). In M3 (no
  boxing/binarizing) this is the identity — but the port should
  keep the seam.
- Decoded values are **not always closed constructor terms**. The
  possible "non-values" inside a decoded term, exhaustively (from
  §§2–6): the marker constants `?` (660–661; 419–422; 463–471;
  437), `_` (463–469), `…` (405–408; 434–438), `x?`-wrapped
  elements (410–417), fake atom constants for specless/shallow
  types (528–529), `undefined` (961–962), and (M4) `The (λω.…)`,
  `⟪_⟫`, base/step wrappers.

### 10.3 EVAL-certifiability (drives Genuine vs Potential, §3.2)

A binding value `v` is EVAL-certifiable iff it is a *closed,
marker-free* term over genuine HOL constants:

- **Always certifiable:** `bool` values (516–517); `nat`/`int`
  literals (519–522); pairs/tuples of certifiable values (504–513,
  626–635); datatype constructor trees whose leaves are certifiable
  (527–612 minus the special branches) — including HOL4 records and
  the rf1..rf6 monomorphization enum values; **sets** built as
  `insert`-chains over `∅` with no `…`/`x?`/`?` (400–424 with
  `maybe_opt = false` or complete element type, all entries
  True/False); **function graphs** whose polish base came out as
  `λx. _` — i.e. complete domain (463–469): every domain point is
  enumerated in the fun_upd chain, so replacing the `_` body by
  `ARB` (or any closed term) yields a total closed function that
  provably agrees with the model on all consulted points.
- **Never certifiable (⇒ Potential):** any occurrence of `?`
  (unknown value — the model genuinely does not determine it),
  `…`/`x?` (the value involves unrepresented elements or
  three-valued membership), fake atom constants (no HOL4
  denotation — must become variables in the port, which blocks
  EVAL), `undefined`, and every M4 wrapper.

Precise rule for the port: after reconstruction, walk each binding
value; if all leaves are literals/constructors/`∅`/`insert`/
`UPDATE`-with-`K ARB`-base, attempt `Refute_Cert.certify`
(`src/HolRefute/Refute_Cert.sml:61–95`) — success ⇒ `Genuine` with
`cert = SOME thm`; EVAL stuck/`T` ⇒ `Potential`/`Discarded` exactly
as QC does (`Refute_QC.sml:232–246`). If any binding is
non-certifiable *or* the goal is not executable, fall back to the
Nitpick verdict: sound problem ∧ `genuine_means_genuine` ⇒
`Genuine` (cert = NONE), sound ∧ ¬gmg ⇒ `QuasiGenuine reasons`
(reasons = the option hints of nitpick.ML:655–666), unsound problem
⇒ `Potential`. This is exactly PLAN §3.2's contract; note the two
*independent* sources of `Potential`: unsound-problem models and
failed certification of sound-problem models.

Important corner: sound scopes can still produce `…`-containing
*set/function* values (incomplete types like `num` are never
complete in a finite scope), and Isabelle still reports genuine —
soundness is a property of the whole instance (subterm-closed
substructure, TAP 2010 Thm 5.2), not of each binding being closed.
So `Genuine` with `cert = NONE` and marker-containing bindings is a
legitimate M3 outcome; the report must print the markers.

---

## 11. HOL4 mapping

### 11.1 Term construction APIs (all verified in this repo)

| need | HOL4 API | verified at |
|---|---|---|
| constructor terms per type | `TypeBase.constructors_of : hol_type -> term list` (+ `Term.inst`/`match_type` for instantiation) | `src/1/TypeBase.sig:27` |
| records | records are single-constructor datatypes; `TypeBase.fields_of` if needed | `src/1/TypeBase.sig:36` |
| nat literals | `numSyntax.mk_numeral : Arbnum.num -> term` | `src/num/theories/numSyntax.sig:121` |
| int literals (incl. negatives) | `intSyntax.term_of_int : Arbint.int -> term` | `src/integer/intSyntax.sig:35` |
| string atoms | `stringSyntax.fromMLstring` | `src/string/stringSyntax.sig:177` |
| pairs | `pairSyntax.mk_pair` | `src/coretypes/pairSyntax.sig:21` |
| sets | `pred_setSyntax.mk_empty` (…46), `mk_insert` (…48), `mk_set` (…50) | `src/pred_set/src/pred_setSyntax.sig` |
| fun_upd chains | `combinSyntax.mk_update` (`a =+ b`, i.e. `UPDATE a b f`), `mk_K`, `strip_update` | `src/combin/combinSyntax.sig:21,14,33`; `UPDATE_def` `src/combin/combinScript.sml:32–33` |
| function base | `boolSyntax.mk_arb` (`ARB`) for the certifiable base, or a marker (§11.2) | `src/1/boolSyntax.sig:51` |
| option (map ranges) | `optionSyntax.mk_none`/`mk_some` | `src/coretypes/optionSyntax.sig:18–19` |
| finite maps (only if goal uses them; M4) | `finite_mapSyntax.mk_fempty`/`mk_fupdate`/`list_mk_fupdate` | `src/finite_maps/finite_mapSyntax.sig:32,40,78` |

Notes:

- Isabelle `f(a := b)` maps to HOL4 `(a =+ b) f`; `strip_update`
  gives back `dest_plain_fun`'s decomposition, so port
  `is_plain_fun/dest_plain_fun` (250–263) on top of
  `combinSyntax.strip_update` with a recognizer for the base.
- Isabelle's `Map.empty` abbreviation for `λx. None` has no HOL4
  counterpart; use `combinSyntax.mk_K (optionSyntax.mk_none _, _)`
  (`K NONE`) as the map base, or skip `make_map` in M3 (§13 Q4).
- `format_fun`'s curry/uncurry surgery (284–332) is only exercised
  by the `format` option and boxing; M3 can restrict `format` to
  the trivial value and make `format_fun` the identity guard
  (`T1' = T1 andalso T2' = T2` fast path already at 332).
- The `atom_pool` and naming (§6.2) port directly; HOL4 has no
  print-mode subscripts, so use plain `a1, a2, …` (and the
  `atoms` config field already planned in §3.1 supplies overrides).

### 11.2 The `…`/`?`/`_` markers in HOL4 — owner-decision candidate

Isabelle prints markers by declaring throwaway constants with
mixfix syntax in a discarded theory copy (91–117) plus dummy-term
tricks at print time (880–899). HOL4 cannot declare constants
without polluting a real theory segment, and the owner invariant
(MEMORY: "no spurious definitions in theories") forbids runtime
declarations. Options:

- **(A) Special-named variables.** Represent `?` as
  `mk_var ("?", ty)`, `…` as `mk_var ("…", ty)` (ASCII fallback
  `"..."`), `_` as `mk_var ("_", ty)`, fake atoms as
  `mk_var ("a1", ty)`. HOL4's printer renders variable names
  verbatim; no theory footprint; EVAL is automatically blocked by
  the free variable, so certification failure — hence `Potential` —
  falls out for free; closedness check = `Term.free_vars = []`.
  Precedent already in-tree: `Refute_Cert.eval_term` returns
  `Term.mk_var ("?", type_of tm)` on stuck evaluation
  (`src/HolRefute/Refute_Cert.sml:39`). Risks: name collision with
  goal variables (mitigate with `variant` against the goal's frees
  when colliding); `_` is lexically special in HOL4 parsing but a
  var named `"_"` still *prints* fine **[unverified: exact printer
  behavior for a variable literally named `"_"` — check during
  implementation; `"?"`/`"…"` print verbatim per the Refute_Cert
  precedent]**.
- **(B) Constants in `refuteTheory`.** Declare once, statically:
  `refute$unrep : α`, `refute$unknown : α`, `refute$irrelevant : α`,
  `refute$maybe : α -> α`, with unicode overloads `…`/`?`/`_?`.
  Static declaration in the support theory does not violate the
  hygiene invariant (it is a real ancestor, cf. PLAN §3.4).
  Pros: aconv-stable recognizers, no collision with user variables,
  nicer overload-based printing. Cons: stuck constants inside terms
  users may copy-paste; `EVAL` on them is stuck (fine —
  certification treats stuck as Potential); pollutes every theory
  importing `refuteTheory` with odd overloads (`_` overload is
  probably unacceptable to the parser).
- **(C) Out-of-band annotation.** Keep values pure and return a
  per-binding `exactness` flag plus a separate display string.
  Cleanest logically but forces two parallel representations and
  the current `bindings : (term * term) list` record can't carry it
  without a type change.

Recommendation to present to owner: **(A)** for M3 (matches the
existing `Refute_Cert` precedent, zero theory footprint,
certification interplay is automatic), leaving (B) as an upgrade if
overload-quality printing is wanted later; do not do (C).

### 11.3 What replaces the Pretty plumbing

`pretty_for_assign`/`block_of_names` (948–1004) → §3.6's single
formatter (`Refute_Core.format_counterexample`,
`src/HolRefute/Refute_Core.sml:744–768`, already prints bindings,
evals, cert, reasons). New needs: a "Types:" section
(`show_types`) and "Skolem constant"/"Constant" sections
(`show_skolems`/`show_consts`) — extend the formatter, keyed off
new optional fields in the MF counterexample's `stats`/aux data
rather than the shared record (owner decision folded into §13 Q6).

---

## 12. M4-only parts; M3 subset closure

Stub in M3 (keep seams, raise/ignore bodies):

| feature | lines | note |
|---|---|---|
| codata ω/cyclic display, `seen` hits, `The`-wrap | 81–83, 534–537, 565–567, 574, 596–608 | keep `seen` param; `co` always false in M3 |
| bisimilarity recheck / `codatatypes_ok` | 858–878, 939–947, 1029–1034 | return `true` in M3 |
| Frac (rat/real) | 584–589; nitpick_hol.ML:471–477; `extract_real_number` 157–159 in `nice_term_ord` | `nice_term_ord` port: compare num/int literals numerically, else `Term.compare` |
| quotient/typedef `⟪_⟫` wrap | 102–105, 590–592 | |
| quotient normal form consts | 817–820 | |
| binary ints (`Word`, `value_of_bits`) | 374–381, 568–571 | |
| boxing unwrap (`FunBox`/`PairBox`) | 193–213 (`unarize_unbox_etc_term`), `uniterize_unarize_unbox_etc_type` call sites 199, 204, 208, 210, 213, 483–485, 723, 842, 953, 1007; boxed-type tags 976–977 | M3: identity pass-through |
| `format` deep surgery / curry-uncurry | 215–237, 265–332, 700–746 | M3: identity `format_fun`, formats fixed to default |
| specialized/uncurried/unrolled/base/step consts | 750–816 | unrolling + star trick are M4; specialization "may land M3 or M4" (PLAN §M3) |
| term postprocessors as *users* (Frac/real) | registration sites in `Nitpick.thy` **[unverified]** | M3 ships the empty registry (§9) |
| maps (`make_map`, option-range polish) | 425–440, 444–450 | optional in M3 (§13 Q4) |
| `bisim`/`bisim_iterator_max` filtering | 1018–1020 | trivially kept |

**M3 subset closure — confirmed.** The M3 feature set (plain
datatypes + records, unary nat/int, sets/functions, wf-recursive
functions, skolemization, evals, sound/unsound pairs) exercises:
`term_for_rep` all five rep cases (623–666), `term_for_atom` minus
the co/Word/Frac/Quot branches (500–545, 547–564, 572–583, 594,
609–611), `term_for_vect`/`term_for_fun_or_set` (487–499, 613–622),
`make_fun_or_set`/`make_set`/`make_plain_fun`/`polish_funs`
(241–263, 400–424, 441–485), atom naming (121–155),
`tuple_list_for_name` (190–191), `pretty_for_assign` minus M4
branches (948–971), the eval/skolem/default branches of
`user_friendly_const` (821–844), `assign_operator_for_const`
(846–854 — only "=" reachable in M3 since ubfp/lbfp come from
unrolling), and the block assembly (984–1035 with `codatatypes_ok`
hardwired). None of these depend on monotonicity, boxing, or the
mono calculus: the only cross-module inputs are `scope`
(card_assigns/data_types/ofs), `sel_names`+`rel_table`+`bounds`,
and `atomss`/`formats` — all M3 artifacts. Closure holds.

---

## 13. Open design questions for the plan

1. **Marker representation** (§11.2): variables (A) vs
   `refuteTheory` constants (B). Recommend (A). Owner decision.
2. **Structured return vs Pretty:** settle the exact
   `Refute_ModelFinder_Model.reconstruct` result type —
   proposal: `{bindings : (term * term) list,
   evals : (term * term) list, skolems : (string * term) list,
   consts : (term * term) list,
   types : (hol_type * term list * bool (*complete*)) list,
   codatatypes_ok : bool}`; the shared `counterexample` record
   stays as-is, extra blocks go through the formatter only.
3. **Certifiable function bases:** when a binding's function value
   has a complete domain, emit the chain over `K ARB` (certifiable)
   but *display* over `λx. _` — i.e. keep two forms, or one form
   with display-time substitution? Recommend: reconstruct with the
   marker base, and let `Refute_Cert` substitute `ARB` before EVAL
   (single source of truth, cert-side rewrite is 5 lines).
4. **`make_map`/option-range polishing in M3:** HOL4 has no
   `Map.empty`; either drop (values of type `:'a -> 'b option`
   display as plain UPDATE chains — perfectly readable) or use
   `K NONE`. Recommend drop for M3.
5. **`undefined` (rep `Any`) analog:** use `ARB` (prints `ARB`,
   honest) vs a `?` variable. Recommend `?` variable — `ARB` wrongly
   suggests a determined value.
6. **Types/Skolem/Constant blocks:** which of
   `show_types/show_skolems/show_consts` land in M3's formatter
   (config fields already planned, §3.1). Recommend all three —
   cheap once reconstruction returns structured data.
7. **eval mechanism:** faithful def-axiom port
   (`Nitpick$eval<j> ≡ t`, nitpick_preproc.ML:875–876) — decided
   *for* faithfulness, since post-hoc EVAL cannot handle
   non-executable eval terms; but when certification succeeds,
   prefer the EVAL-recomputed value (it is exact) over the
   model-decoded one, falling back to model decode when EVAL is
   stuck. Needs a small merge rule in the MF backend's certify
   call.
8. **Atom numbering under multiple models:** the Isabelle pool is
   per-reconstruction (914), so `a1` in model 1 and `a1` in model 2
   may be different atoms. Accept (Isabelle does), but note in the
   docs when `max_potential/max_genuine > 1` lands (M4).
9. **`?`/`_` print collapse:** Isabelle currently prints both as
   `_` via `Term.dummy` (882–883). Our port controls its own
   printing — keep the `?` vs `_` distinction visible (recommend
   yes; it is information Isabelle's docs promise and its current
   rendering loses).
