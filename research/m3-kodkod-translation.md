# M3 research: nut → Kodkod translation (nitpick_peephole.ML + nitpick_kodkod.ML)

Date: 2026-07-16.
Milestone: M3 (Kodkod core) of the HOL4 Refute project.

Method: full line-by-line read of
`.agent-files/source/nitpick_peephole.ML` (632 lines) and
`.agent-files/source/nitpick_kodkod.ML` (1897 lines); targeted reads of the
caller `nitpick.ML` (problem assembly, lines 440–594), of
`nitpick_scope.ML` (offsets, `constr_spec`), `nitpick_rep.ML` (rep
predicates), `nitpick_nut.ML` (Triad/unsound rep choice), `nitpick_hol.ML`
(sel/discr naming, ground types), `kodkod.ML` (AST constructors), and the
papers `blanchette-tap2010-relational.txt` and
`kuncak-jackson-fse2005-datatypes.txt` for SUA rationale. All line numbers
below refer to the files in `.agent-files/source/` unless prefixed.
Anything not directly verified is explicitly marked UNVERIFIED.

Baseline (assumed known): `.agent-files/research/nitpick-implementation.md`
(pipeline, rep datatype `Atom/Struct/Vect/Func/Opt/Formula`, nut datatype),
PLAN.md §2.2 item 5 and §4 M3 scope.

## Table of contents

0. Problem assembly in nitpick.ML (the caller)
1. Peephole layer (`kodkod_constrs`)
   - 1.1 Name pool and built-in relation indices
   - 1.2 Atom conventions for bool/nat/int
   - 1.3 The suc-relation family
   - 1.4 Helper predicates
   - 1.5 The 31 smart constructors, one by one
   - 1.6 How Kleene three-valued logic is realized
2. Bounds generation and the universe layout
   - 2.1 Universe layout (atom blocks per type)
   - 2.2 `bound_for_plain_rel` + plain declarative axioms
   - 2.3 `bound_for_sel_rel` (selector/discriminator bounds)
   - 2.4 Built-in relation bounds (nat/int tables)
   - 2.5 `merge_bounds`, integer bounds, misc
3. Datatype axioms (SUA encoding)
   - 3.1 Constructor declaration scheme
   - 3.2 Selector axioms (S)
   - 3.3 Uniqueness axioms (U)
   - 3.4 Partition/exhaustiveness axioms; why no generator axiom
   - 3.5 Acyclicity (A): NFA + SCC decomposition
   - 3.6 Datatype symmetry breaking (`datatype_sym_break`)
   - 3.7 Needed-value axioms (`need` option)
   - 3.8 Records
4. Formula translation (`to_f` / `to_r` and friends)
   - 4.1 Entry point and mutual-recursion map
   - 4.2 `to_f`: formulas
   - 4.3 `to_r`: relational expressions (constants, Op1, Op2, Op3, ...)
   - 4.4 Rep-coercion machinery
   - 4.5 Function application: the `kk_join` chains
   - 4.6 Unsound-problem bounded quantifiers (nut layer)
5. Kodkod-level vs datatype-level symmetry breaking
6. M4-only inventory and M3 closure check
7. Isabelle-specific dependencies and HOL4 replacements
8. Open design questions

---

## 0. Problem assembly in nitpick.ML (the caller)

`problem_for_scope unsound scope` (nitpick.ML 451–594) builds one Kodkod
problem per scope. Exact order of operations:

1. Reject scopes ⊇ a known-too-big scope (454–457).
2. `main_j0 = offset_of_type ofs bool_T`; `(nat_card, nat_j0)` and
   `(int_card, int_j0)` from the scope; asserts
   `nat_j0 = main_j0 andalso int_j0 = main_j0` (469–474). So bool, nat and
   int all live in the same trailing atom block (see §2.1).
3. `kk = kodkod_constrs peephole_optim nat_card int_card main_j0` (475) —
   the peephole record is instantiated per scope.
4. Rep choice: `choose_reps_for_free_vars`, `choose_reps_for_all_sels`,
   `choose_reps_for_consts` (476–482); arity pre-check with
   `min_univ_card_of_rep` and `check_arity` (483–491).
5. `choose_reps_in_nut scope unsound rep_table` on def/nondef/need nuts
   (493–498) — this is where the `unsound` flag changes reps (§4.6).
6. `rename_free_vars`/`rename_vars_in_nut` assign Kodkod relation indices
   from `initial_pool` (504–512): free vars first, then selector rels, then
   other const rels.
7. Translation: `nondef_fs`/`def_fs` via `kodkod_formula_from_nut ofs kk`
   (513–514); `formula = fold (fold s_and) [def_fs, nondef_fs] KK.True`
   (515).
8. Kodkodi settings (527–532): `solver`, `bit_width` (16 if bits=0, else
   bits+1, line 521), `symmetry_breaking` = `kodkod_sym_break` (529, §5),
   `sharing=3`, `flatten=false`, `delay` (unsound problems are delayed,
   522–526).
9. Bounds: `plain_bounds = map (bound_for_plain_rel ctxt debug) plain_rels`
   (533–534) where `plain_rels = free_rels @ other_rels`;
   `plain_axioms = map (declarative_axiom_for_plain_rel kk) plain_rels`
   (535).
10. `need_vals` per datatype via `needed_values_for_data_type need_us ofs`
    (536–539); `sel_bounds = map (bound_for_sel_rel ctxt debug need_vals
    data_types) sel_rels` (540–541).
11. `dtype_axioms = declarative_axioms_for_data_types hol_ctxt binarize
    need_us need_vals datatype_sym_break bits ofs kk rel_table data_types`
    (542–544); `declarative_axioms = plain_axioms @ dtype_axioms` (545).
12. `univ_card` = max over bounds+formula scan and `main_j0 + bits + 1` in
    bits mode (546–548; the scan itself is `Nitpick_Kodkod.univ_card`,
    kodkod 63–81).
13. Built-in rels are *discovered by scanning* the final formula and all
    declarative axioms for negative-indexed `KK.Rel`s:
    `bounds_and_axioms_for_built_in_rels_in_formulas debug univ_card
    nat_card int_card main_j0 (formula :: declarative_axioms)` (549–551).
    This yields both tabulated bounds and (for untabulated suc rels)
    `TotalOrdering` axioms (§2.4).
14. `bounds = built_in_bounds @ plain_bounds @ sel_bounds |> not debug ?
    merge_bounds` (552–553); `axioms = built_in_axioms @
    declarative_axioms` (554); `formula = fold_rev s_and axioms formula`
    (557) — i.e. all axioms are conjoined in front of the goal formula
    using the exported peephole `s_and`.
15. `check_bits` (558, bits mode only) and final `check_arity` (559–560).
16. Problem record (562–566): `{comment, settings, univ_card,
    tuple_assigns = [], bounds, int_bounds = sequential_int_bounds
    univ_card` (bits=0) `| pow_of_two_int_bounds bits main_j0, expr_assigns
    = [], formula}` plus a metadata record for model reconstruction.
17. Failure handling (571–594): a `TOO_LARGE` from `check_arity` triggers a
    retry with `ofs = Typtab.empty` (all types share atoms starting at 0,
    shrinking the universe at the cost of symmetry, 571–578); other
    `TOO_LARGE`/`TOO_SMALL` skip the scope.

---

## 1. Peephole layer (nitpick_peephole.ML)

### 1.1 Name pool and built-in relation indices

`name_pool` (99–106): `{rels, vars, formula_reg, rel_reg}` with both
registers starting at 10 (`initial_pool`, 106; comment "FIXME: needed?" at
105). User relations get non-negative indices via `rename_free_vars` in
nitpick_nut.ML; *built-in* relations use reserved negative indices in
`n_ary_index = (arity, index)` form (108–125):

| name | index | meaning |
|---|---|---|
| `not3_rel` | (2,−1) | 3-valued negation table on bool atoms |
| `unsigned_bit_word_sel_rel` | (2,−2) | word→bit-set selector (M4) |
| `signed_bit_word_sel_rel` | (2,−3) | word→bit-set selector (M4) |
| `suc_rel` | (2,−4) | successor table on the whole universe |
| `suc_rels_base` | −5 | base for the per-atom-seq suc family (§1.3) |
| `nat_add_rel` … `int_less_rel` | (3,−1)…(3,−10) | tabulated arithmetic |
| `gcd_rel`, `lcm_rel` | (3,−11), (3,−12) | rat/real support (M4) |
| `norm_frac_rel` | (4,−1) | rat/real support (M4) |

### 1.2 Atom conventions for bool/nat/int

- `atom_for_bool j0 b = Atom (j0 + int_from_bool b)` (127): **False =
  atom j0, True = atom j0+1**. Everything else (not3 table, `s_not3`,
  `formula_from_atom`) depends on this.
- `atom_for_nat (k, j0) n = n + j0` for `0 ≤ n < k`, else −1 (130): nat n
  is atom j0+n (unary encoding, order-aligned with atom order).
- int block of card k covers `min_int_for_card k = −k div 2 + 1` up to
  `max_int_for_card k = k div 2` (132–133). `int_for_atom (k, j0) j`:
  `j−j0` if ≤ max, else `j−j0−k` (135–136); `atom_for_int` is the inverse
  with −1 for out-of-range (138–141). I.e. non-negative ints occupy the
  low half of the block in order, negative ints wrap to the high half
  (two's-complement-like layout within the block).
- `is_twos_complement_representable bits n` (143–144): −2^bits ≤ n < 2^bits
  (used only in bits mode and for `max`-cardinality axioms).

### 1.3 The suc-relation family

Datatype symmetry breaking needs a successor relation *restricted to a
specific atom sequence* `(k, j0)`, optionally tabulated. These are encoded
in the relation index itself (146–163):

- `squeeze (m, n) = 50*m + n` with `max_squeeze_card = 49` (146–155;
  raises TOO_LARGE beyond card 49 — a hard limit on sym-broken datatype
  cardinality).
- `boolify (j, b) = 2*j + (if b then 0 else 1)` (157–158) packs the
  "tabulate" flag.
- `suc_rel_for_atom_seq ((k, j0), tabulate) =
  (2, suc_rels_base − boolify (squeeze (k, j0), tabulate))` (160–161);
  `atom_seq_for_suc_rel` is the exact inverse (163).

So any `KK.Rel (2, j)` with `j ≤ suc_rels_base` self-describes its bound
(§2.4). This is why `bounds_and_axioms_for_built_in_rels_in_formulas` can
recover the bounds by scanning the formula alone.

### 1.4 Helper predicates

- `is_none_product` (165–168): the expression is a product containing
  `None` (statically empty).
- `is_one_rel_expr` (170–173): `Atom`, `AtomSeq (1,_)`, `Var` — statically
  a singleton (relies on the invariant, comment 264–265, that Kodkod vars
  are declared with `one` multiplicity, which holds because Kodkod's
  skolemization is disabled).
- `inline_rel_expr` (175–186): cheap-to-duplicate expressions (products of
  Iden/Ints/None/Univ/Atom/AtomSeq/Rel/Var/RelReg); guards duplication in
  `s_rel_eq`, `s_join`, `s_rel_if` distribution.
- `rel_expr_equal : rel_expr -> rel_expr -> bool option` (188–196) and
  `rel_expr_intersects` (198–204): three-valued static
  equality/overlap tests on Atom/AtomSeq/None combinations.
- `empty_n_ary_rel n = None × ... × None` (n factors) (206–207).
- `num_seq j0 n` = `[Num j0, ..., Num (j0+n−1)]` (219).
- `occurs_in_union` (221–223) for the union absorption rule.
- `s_and` (225–229) is defined at top level and exported (sig line 55)
  because nitpick.ML uses it to conjoin axioms (nitpick.ML 515, 557).

### 1.5 The 31 smart constructors

`kodkod_constrs optim nat_card int_card main_j0` (266–630) returns the
record (type at 231–262; 31 fields). With `optim = false`
(`peephole_optim` user option) the raw constructors are used instead
(617–629, with `d_project_seq`/`d_not3`/`d_nat_less`/`d_int_less` at
598–601). The `s_*` prefix means "smart"; each `s_foo` is the simplifying
version of Kodkod constructor `Foo`. Local conversions (268–271):
`from_bool = atom_for_bool main_j0`, `from_nat n = Atom (n+main_j0)`,
`to_nat j = j − main_j0`, `to_int = int_for_atom (int_card, main_j0)`
— note they use `main_j0`, i.e. they assume nat/int live in the main block.

Formula-level:

1. `kk_all = s_all` (275–279): `True`/`False` bodies propagate; `[]` decls
   drop; nested `All` flattened (`s_all ds (All (ds', f)) = s_all
   (ds@ds') f`); if any decl is `DeclOne (_, None)` the quantification is
   vacuous ⇒ `True`.
2. `kk_exist = s_exist` (280–284): dual; empty decl ⇒ `False`. (Caveat,
   applies to `s_all` too: the constant-body clauses fire *before* the
   empty-decl check, so `s_exist ds True = True` even for an empty decl
   domain — strictly `∃x∈∅. True = False`. Upstream relies on quantified
   decl domains being nonempty in the contexts where constant bodies can
   arise; port as-is but keep the invariant in mind.)
3. `kk_formula_let = s_formula_let` (286–288): constant body drops the let.
4. `kk_formula_if = s_formula_if` (318–324): decided condition selects a
   branch; `if c then True else f = c ∨ f`; `if c then False else f =
   ¬c ∧ f`; `if c then f else True = c → f`; `if c then f else False =
   c ∧ f`.
5. `kk_or = s_or` (302–306): unit/absorbing constants; `f ∨ f = f`.
6. `kk_not = s_not` (290–300): full NNF push — constants, quantifier
   duality, De Morgan, `¬(f1→f2) = f1 ∧ ¬f2`, `¬¬f = f`, `¬No r = Some r`,
   `¬Some r = No r`.
7. `kk_iff = s_iff` (307–311): constants reduce to identity/negation;
   `f ↔ f = True`.
8. `kk_implies = s_implies` (312–316): constants; `f → f = True`;
   `f → False = ¬f`.
9. `kk_and = s_and` (225–229): constants only (no idempotence check —
   unlike `s_or`).
10. `kk_subset = s_subset` (401–419): Atom⊆Atom and Atom⊆AtomSeq decided;
    `Union ⊆ r` splits into a conjunction; `r1 ⊆ Union` splits into a
    disjunction when `r1` is a one-rel, else checks if either disjunct
    already trivially contains `r1`; `r ⊆ r` and `∅ ⊆ r` are `True`;
    `r ⊆ ∅` is `s_no r`; two one-rels reduce to `s_rel_eq`.
11. `kk_rel_eq = s_rel_eq` (365–400): `Join (r, not3_rel) = r2` rewrites to
    `r = s_not3 r2` (365–368, cancels double negation); `RelIf`
    distributes over equality when the other side is inline (369–378,
    387–397); `RelLet` hoists past an `Atom` (379–380); static decision via
    `rel_expr_equal` (383–386); `r = None` becomes `s_no r` (398–399).
12. `kk_no = s_no` (347–350): `None ⇒ True`; `no (r1×r2) = no r1 ∨ no r2`;
    **`No (Intersect (Closure (Rel x), Iden)) ⇒ Acyclic x`** (349) — this
    is how the acyclicity axioms of §3.5 become Kodkod's native `Acyclic`;
    one-rels ⇒ `False`.
13. `kk_lone = s_lone` (351–352): `None ⇒ True`, else `s_xone Lone`.
    `s_xone` (340–345): one-rels ⇒ `True`; arity 1 applies the
    multiplicity directly; arity n reduces to a conjunction of the
    multiplicity on each unary column projection (equivalent for
    Lone/One: all columns lone ⇒ ≤1 tuple; all columns one ⇒ nonempty).
14. `kk_one = s_one` (353–354): `None ⇒ False`, else `s_xone One`.
15. `kk_some = s_some` (355–358): `None ⇒ False`; `Atom ⇒ True`;
    `some (r1×r2) = some r1 ∧ some r2`; one-rels ⇒ `True`.

Relation-level:

16. `kk_rel_let = s_rel_let` (421–423): `let x = r' in x` ⇒ `r'`.
17. `kk_rel_if = s_rel_if` (425–433): decided condition; equal branches
    collapse; one special pattern `(No r', None, RelIf (One r', r', r4))`
    ⇒ `s_rel_if (Lone r') r' r4` (429–431).
18. `kk_union = s_union` (435–441): left-flattening of right-nested
    unions; `∅` identities; idempotence; absorption via `occurs_in_union`.
19. `kk_difference = s_difference` (442–445): `∅` on either side ⇒ `r1`;
    `r − r = empty_n_ary_rel (arity r)`.
20. `kk_override = s_override` (446–449): `∅` identities only.
21. `kk_intersect = s_intersect` (450–456): decided by
    `rel_expr_intersects`; disjoint ⇒ typed empty; `∅` propagates.
22. `kk_product = s_product` (457–463): if either side is a none-product
    the whole product is rebuilt as a typed empty of the right arity.
23. `kk_join = s_join` (464–550) — the workhorse:
    - reassociation through products (464–467);
    - `None` and none-products annihilate with correct result arity
      (468–471);
    - `Iden` is join identity (472–473);
    - `Univ` cancels a unary product component (474–479);
    - unary `r1` joined into `r21 × r22` decided by
      `rel_expr_intersects r1 r21` (480–495, symmetric case included);
    - distribution over `RelIf` when the other operand is inline
      (496–501);
    - **constant folding of nat arithmetic** (502–549): `Atom j ⋈ suc_rel`
      computes `j+1` (or `None` on overflow past `nat_card`) (502–508);
      `r1 ⋈ (r21 ⋈ nat_add_rel)` folds two atoms, and `x+0 = x`,
      `x+1 = x ⋈ suc_rel` (514–531); `nat_subtract_rel` folds two atoms
      (532–535); `nat_multiply_rel` folds two atoms with overflow ⇒ None,
      and `x*0 = 0`, `x*1 = x` (536–546);
    - projection rotation: `r1 ⋈ Project (r21, Num k :: is)` when column k
      is the last of `r21` ⇒ `s_project (s_join r21 r1) is` (509–513).
24. `kk_closure = s_closure` (552–553): `Iden ⇒ Iden`; empty ⇒ itself.
25. `kk_reflexive_closure = s_reflexive_closure` (554–556): `Iden ⇒ Iden`;
    empty ⇒ `Iden`.
26. `kk_comprehension = s_comprehension` (558–566): `False` body ⇒ typed
    empty; `True` body ⇒ product of the decl domains; singleton decl whose
    body is `Var = Atom j` with `Atom j` in the domain ⇒ `Atom j`.
27. `kk_project = s_project` (326–338): composes nested projections when
    all indices are `Num`; identity projection (`is = [0..n−1]` at arity
    n) dropped.
28. `kk_project_seq = s_project_seq` (568–591): projects a contiguous
    column range `[j0, j0+n)` structurally: identity case; distributes
    through `RelIf`; splits a `Product` into the per-factor sub-ranges —
    with the subtlety that a factor projected down to 0 columns must still
    guard emptiness: `(0, _) ⇒ s_rel_if (s_some r1) (two ()) empty`
    (585–588); falls back to `s_project` with `num_seq`.
29. `kk_not3 = s_not3` (360–363): on a bool atom flips between `main_j0`
    and `main_j0+1` directly; `Join (r1, not3_rel)` cancels; else joins
    with `not3_rel`.
30. `kk_nat_less = s_nat_less` (593–594): two atoms decided (result is a
    *bool atom* via `from_bool`); else `r1 ⋈ r2 ⋈ nat_less_rel`.
31. `kk_int_less = s_int_less` (595–596): same with `to_int` comparison
    and `int_less_rel`.

### 1.6 How Kleene three-valued logic is realized

There are **no formula pairs at the Kodkod level** and no changes in the
peephole layer for 3-valuedness. The mechanism (spread over
nitpick_rep/nitpick_nut/nitpick_kodkod):

1. **Reps.** A HOL formula position has rep `Formula polar` with
   `polar ∈ {Pos, Neg, Neut}`; a 3-valued boolean *value* has rep
   `Opt (Atom (2, bool_j0))`: a ≤1-element subset of
   `{false_atom, true_atom}` where `false_atom = KK.Atom bool_j0`,
   `true_atom = KK.Atom (bool_j0+1)` (kodkod 763–766); the **empty set
   means Unknown**. More generally `Opt R` values use the empty relation
   for Unknown/Unrep (`Cst (Unknown, _, R)` and `Cst (Unrep, _, R)`
   translate to `empty_rel_for_rep R`, kodkod 947–948).
2. **Reading an opt bool atom as a 2-valued Kodkod formula is
   polarity-directed**: `formula_from_opt_atom polar j0 r` (kodkod
   767–770) is `kk_not (r = false_atom)` under `Neg` (Unknown ↦ True) and
   `r = true_atom` under `Pos`/`Neut` (Unknown ↦ False). Hence the
   translated problem *underapproximates* truth in positive positions and
   *overapproximates* in negative positions — exactly Kleene logic
   projected to SAT.
3. **Triad.** When a subformula sits at `Neut` polarity but its value is
   optional, the nut layer builds `Op2 (Triad, T, Opt bool_atom_R, u_pos,
   u_neg)` pairing the Pos-polarity and Neg-polarity translations of the
   same formula (nitpick_nut.ML 817 `triad`, used at 888–890 for `Not`,
   921 for `Eq`, 938, 980 for quantifiers). Its Kodkod translation
   (kodkod 1171–1181) is
   `(if f_pos then TRUE else ∅) ∪ (if f_neg then ∅ else FALSE)` —
   TRUE iff the positive version holds, FALSE iff the negative version
   fails, else empty (Unknown); if `f_pos = f_2` syntactically it
   collapses to a definite atom.
4. `IsUnknown u` ⇒ `kk_no (to_r u)` (kodkod 794); guards for possibly
   undefined arguments are inserted by `to_guard` (kodkod 1320–1336, §4.3).
5. The `not3_rel` table realizes 3-valued negation on stored bool atoms
   (an empty/unknown operand joins to empty); its exact table is
   `{(j0, j0+1), (j0+1, j0)}` (tabulated at kodkod 228–229 via
   `tabulate_func1 (2, j0) (1 − ·)`).

---

## 2. Bounds generation and the universe layout

### 2.1 Universe layout

The Kodkod universe is a single untyped range `0 .. univ_card−1`. Types
get (possibly shared) contiguous atom blocks via the offset table
(`ofs : int Typtab.table`), built by `offset_table_for_card_assigns`
(nitpick_scope.ML 378–392):

- Walk `card_assigns` in order, allocating `next` upward.
- A type with `k = 1`, or an *asymmetric non-datatype* — i.e.
  iterator types, integer types (nat/int), bit types
  (`is_asymmetric_non_data_type`, scope 97–98) — gets **no entry**.
- A datatype with **more than one constructor** always gets a **fresh
  block** `[next, next+k)` (scope 384–386) — its atoms are ordered into
  constructor segments (§2.3) and must not be shared.
- Any other type reuses a previously allocated block of the *same
  cardinality* if one exists (`reusable`), else allocates fresh
  (388–391).
- Finally `dummyT ↦ next` (380): `offset_of_type` (scope 132–135) falls
  back to the `dummyT` entry for absent types. Hence **all asymmetric
  types and bool share the single trailing block starting at
  `main_j0 = next`**. bool and prop are never ground types
  (nitpick_hol.ML 2404–2408 excludes them), so
  `main_j0 = offset_of_type ofs bool_T` is the dummyT fallback; the
  assertion `nat_j0 = int_j0 = main_j0` (nitpick.ML 470–474) confirms nat
  and int land there too.

Within the main block: bool uses atoms `main_j0` (False) and `main_j0+1`
(True); nat uses `main_j0 .. main_j0+nat_card−1` in numeric order; int
uses the layout of §1.2. Sharing is sound because every relation's bound
confines it to its block, and only *asymmetric* types (whose models are
rigid — numbers have fixed interpretations via exact tabulated bounds)
share; symmetric types get disjoint blocks so Kodkod's symmetry detection
stays valid.

`univ_card nat_card int_card main_j0 bounds formula` (kodkod 63–81) scans
all bounds and the formula for the largest atom index mentioned
(Atom/AtomSeq/Tuple/TupleAtomSeq) and returns
`max (main_j0 + max(2, nat_card, int_card), that)`. The caller takes the
max with `main_j0 + bits + 1` in bits mode (nitpick.ML 546–548).
`check_arity guilty univ_card n` (kodkod 97–109) enforces Kodkod's arity
limit (`KK.max_arity univ_card`, i.e. arity·log(univ_card) bounded —
definition in kodkod.ML); on failure the whole problem is retried with
`ofs = Typtab.empty` (nitpick.ML 571–578), collapsing all blocks to offset
0 to shrink the universe.

Tuples are emitted as `KK.TupleIndex (len, Σ j_i·univ_card^i)` unless
debugging (`kk_tuple`, kodkod 111–116). `tuple_product` (118–123) avoids
`TupleProduct` with an empty operand — a documented workaround for a
Kodkodi arity-inference bug. `tuple_set_from_atom_schema = fold1
tuple_product o map KK.TupleAtomSeq` (125); `upper_bound_for_rep =
tuple_set_from_atom_schema o atom_schema_of_rep` (126) — the upper bound
of a rep is the product of the per-column atom sequences of its schema.

### 2.2 `bound_for_plain_rel` + plain declarative axioms

`bound_for_plain_rel ctxt debug (FreeRel (x, T, R, nick))`
(kodkod 309–318) yields
`([(x, comment)], [KK.TupleSet [], upper_bound_for_rep R])` — i.e. **lower
bound ∅, upper bound the full rep schema product**. The comment string is
`bound_comment` (304–307): short name (+ type in debug) + rep string.
Single exception: `nick = bisim_iterator_max` gets the exact singleton
`[single_atom (k−1+j0)]` (311–315) — codatatype machinery, M4.

Multiplicity/functionality is *not* in the bound but in a declarative
axiom per plain rel, `declarative_axiom_for_plain_rel kk` (1454–1463):

- `Func` reps ⇒ `kk_n_ary_function kk R (KK.Rel x)` (with the rep
  un-opted for the special constant `List.set`, 1455).
- other one-reps ⇒ `kk_one (Rel x)`; lone reps of card > 1 ⇒ `kk_lone`;
  else `True`.

`d_n_ary_function` (463–487): if the body rep is lone: for unary
binder/body schemas emit native `KK.Function`/`KK.Functional (x, dom_seq,
ran_seq)` (one vs lone body); otherwise a ∀-formula
`kk_all decls (kk_(l)one (fold kk_join vars r))`. Non-lone body ⇒ `True`.
`kk_n_ary_function` (489–503) wraps it, special-casing the built-in
tables: a non-opt rep on `suc_rel` is `False` (suc is inherently partial:
the largest atom has no successor); `nat_add_rel` is total only if the
body card is 1; `nat_multiply_rel` only if ≤ 2; opt `nat_subtract_rel` is
`True` (the table is total). These guards prevent claiming totality for
intrinsically partial tables.

### 2.3 `bound_for_sel_rel`

Datatype atoms of a type with card `card` at offset `j0` are ordered into
**constructor segments**: constructor C with `constr_spec` fields `delta`,
`epsilon` owns candidate atoms `delta+j0 .. epsilon+j0−1`; `exclusive`
means the segment is exactly C's values; `explicit_max` is the user `max`
(−1 = none). delta/epsilon computation is in nitpick_scope.ML
`add_constr_spec` (397–435): segments are stacked
(`next_delta () = epsilon of previous`), self-recursive constructors of a
2-constructor nat-like type get `{delta=1, epsilon=card}` with the
constant constructor at `{0,1}`, constructors with computable domain
cardinality get exclusive exact segments, and the general fallback is the
whole `[0, card)` non-exclusively.

`bound_for_sel_rel ctxt debug need_vals dtypes (FreeRel (x, T1→T2,
Func (Atom (_, j0), R2), nick))` (kodkod 338–422):

- `constr_s = original_name nick`; spec looked up via `constr_spec dtypes
  (constr_s, T1)` (342–344).
- **Discriminator** iff `R2 = Formula Neut` (351). Discriminator bound:
  upper = `TupleAtomSeq (epsilon−delta, delta+j0)` (386, the segment);
  lower = ∅ **unless** `exclusive` (or all values needed), in which case
  only the upper is emitted, making the bound exact (404–407:
  `[bound_tuples true] |> not (exclusive orelse all_values_are_needed
  ...) ? cons (KK.TupleSet [])`).
- **Selector** (binary relation value-atom → argument): lower =
  `bound_tuples false` (∅ unless needed values pin tuples); upper =
  segment × `upper_bound_for_rep R2` (383–388 via
  `tuple_perhaps_needy_atom`) — **except the acyclicity cycle-breaking
  case** (409–417): if `T1 = T2` (self-recursive selector), the segment is
  nonempty, and the datatype is acyclic (`is_data_type_acyclic`, 58–59:
  `co = false, deep = true`), the upper bound is
  `⋃_{delta ≤ j < epsilon} {j+j0} × AtomSeq (atom_seq_for_self_rec j)`
  where `atom_seq_for_self_rec j = (j, j0)` — i.e. **atom j may only point
  to atoms strictly below j** — or `(1, j+j0−1)` (exactly the predecessor)
  for *nat-like* datatypes (352–355). `is_data_type_nat_like` (320–326):
  exactly two constructors, one a constant of the type itself and one a
  unary self-map (like 0/Suc). This bound-level ordering **is** the
  acyclicity axiom for singly-recursive datatypes (see comment at
  1538–1539) and simultaneously breaks symmetry within the type.
- **Needed values** (`need` option): if some values of T1 are pinned
  (§3.7), `bound_tuples` enumerates atoms individually
  (`tuple_perhaps_needy_atom`, 375–382), using the exact argument atom
  when the needed constructor term fixes it
  (`exact_bound_for_perhaps_needy_atom`, 356–371), and skipping atoms
  claimed by other constructors' needed values (395–396).
- `explicit_max = 0` (constructor forbidden) ⇒ `[KK.TupleSet []]` (exact
  empty, 400–402).

### 2.4 Built-in relation bounds (nat/int tables)

`built_in_rels_in_formulas` (141–150) collects every `KK.Rel (n, j)` with
`j < 0` occurring in the final formula+axioms, **excluding** the two word
bit-set selector rels (those are declared as ordinary sel rels by the nut
layer, nitpick_nut.ML 1146–1148 — M4). For each collected rel,
`bound_for_built_in_rel debug univ_card nat_card int_card main_j0 x`
(266–281):

- **suc family** (`n = 2, j ≤ suc_rels_base`): decode `((k, j0),
  tabulate) = atom_seq_for_suc_rel x`. If `tabulate`: exact bound
  `TupleSet (tabulate_func1 (k−1, j0) (+1))` — the successor pairs inside
  the sequence. Else: lower ∅, upper `y × y`, and
  `axiom_for_built_in_rel` (283–294) supplies
  `KK.TotalOrdering (x, AtomSeq y, Atom j0, Atom (j0+1))` (Kodkod's native
  total-order predicate: rel is a total order on the seq with given
  first/second element), or `No (Rel x)` for `k < 2`.
- **everything else**: exact bound from `tabulate_built_in_rel`
  (225–264):
  - `not3`: `tabulate_func1 (2, j0) (1 − ·)` — the 2-tuple bool flip.
  - `suc` (the global one): `tabulate_func1 (univ_card − j0 − 1, j0)
    (+1)` — successor pairs over the whole main block (note: *not*
    restricted to nat_card; the `Cst Suc` translation intersects with the
    nat block, §4.3).
  - `nat_add/nat_multiply/nat_less/gcd/lcm`: `tabulate_nat_op2` (199–200)
    = 3-column table over `(nat_card, j0)`; out-of-range results (via
    `atom_for_nat` = −1) are **omitted** ⇒ partial table = overflow is
    Unknown. `nat_less` stores a **bool atom** as third column
    (`int_from_bool o op <`, 250–252), so the table is total on its
    square.
  - `nat_subtract`: `tabulate_op2 ... (uncurry nat_minus)` (237–239),
    total (truncated at 0).
  - `int_add/int_subtract/int_multiply/int_divide/int_less`:
    `tabulate_int_op2` (202–204) — convert atoms to ints, apply, convert
    back, omit on overflow. Division: `isa_div`/`isa_mod` (211–212) follow
    Isabelle's total conventions (x div 0 = 0).
  - `norm_frac`: 4-column `tabulate_int_op2_2` (206–209, 260–262) — M4.
  - Table size guard `max_table_size = 65536` (152–159); k² rows for
    binary ops (`tabulate_op2`, 170–182).

### 2.5 `merge_bounds`, integer bounds, misc

- `merge_bounds` (424–433): two bound entries with the same arity and
  identical tuple-set lists are merged into one declaration with multiple
  names — cuts Kodkodi output size; skipped in debug mode
  (nitpick.ML 553).
- `sequential_int_bounds n` (130): in non-bits mode, Kodkod int atom j has
  integer value j for `j ∈ [0, univ_card)` (used by
  `KK.Cardinality`/`KK.LE` in `max`-axioms, §3.2).
- `pow_of_two_int_bounds bits j0` (132–139): bits mode (M4) — atoms
  `j0..j0+bits` carry weights 1, 2, …, 2^(bits−1), −2^bits.
- `check_bits` (83–95): bits mode only; every `Num k` in the formula must
  be representable.

---

## 3. Datatype axioms (SUA encoding)

Entry point: `declarative_axioms_for_data_types hol_ctxt binarize need_us
need_vals datatype_sym_break bits ofs kk rel_table dtypes` (1881–1895).
Order: (1) acyclicity axioms from the NFA/SCC analysis; (2) needed-value
axioms; (3) datatype sym-break axioms; (4) per-datatype "other" axioms =
selector + uniqueness + partition (`other_axioms_for_data_type`,
1870–1879; **shallow datatypes (`deep = false`) get none**, 1870).

### 3.1 Constructor declaration scheme

There is **no relation per constructor**. Each constructor C of datatype
τ is represented by:

- a unary **discriminator** relation `is-C ⊆ τ-block` (synthetic constant
  `discr_for_constr`, nitpick_hol.ML 915: name `discr_prefix ^ s`, type
  `τ → bool`), and
- one **selector** relation per argument, `sel_j-C : τ → argtype_j`
  (`nth_sel_for_constr`, nitpick_hol.ML 925–931; name mangling
  `sel_prefix_for j ^ s`, 300–330; `sel_no_from_name` recovers j, with the
  discriminator counted as selector −1, 934–938).

Both are ordinary `FreeRel`s chosen/renamed like all sel names
(nitpick.ML 479, 506–507); `const_triple rel_table (s, T)` (kodkod
1465–1468) looks up `(KK.Rel x, R, arity)` and `discr_rel_expr` (1470) the
discriminator's rel expr. A constructor *application* is translated by
inverting selectors (`Construct`, §4.3); constructor totality is never
asserted — only the bound segments plus the axioms below.

### 3.2 Selector axioms (S)

`sel_axioms_for_constr` (1792–1819): if `explicit_max = 0`, just the
consistency formula `[formula_for_bool honors_explicit_max]` (1798–1799).
Otherwise, a `max_axiom` when the user `max` is below the segment size:
`KK.LE (KK.Cardinality dom_r, KK.Num explicit_max)` (1803–1812; requires
representable bits in bits mode, else TOO_SMALL). Then per selector
`sel_axioms_for_sel` (1764–1790), with `z = (epsilon−delta, delta+j0)`
the segment:

- `exclusive` constructor: the whole selector is a function on the
  segment — `[kk_n_ary_function kk (Func (Atom z, R2)) r]` (1778–1779),
  typically emitted as native `Function`/`Functional`.
- all values needed (`all_values_are_needed`, 331–333): pointwise
  functionality on each pinned atom (1780–1783).
- general case (1785–1789):
  `∀x ∈ AtomSeq z. if x ⊆ is-C then (x.sel is a function value) else
  no x.sel` — selector defined exactly on the discriminator's extent.

### 3.3 Uniqueness axioms (U)

`uniqueness_axioms_for_constr` (1826–1849): using the discriminator's
relation as the quantification domain (`set_r` = triple of selector −1,
1835–1838):

- nullary constructor: `[kk_lone set_r]` (1840–1841) — at most one atom is
  that constructor.
- all values needed: none (1842–1843).
- general: `∀x,y ∈ is-C. (⋀_j x.sel_j = y.sel_j) → x = y` (1845–1848).

### 3.4 Partition/exhaustiveness axioms; why no generator axiom

`partition_axioms_for_data_type` (1858–1868):

- if all constructors are `exclusive`: the segments already partition the
  block; the "axiom" is the compile-time check
  `Σ (epsilon−delta) = card` (1860–1861).
- all values needed: none (1862–1863).
- general: `(⋃_C is-C) = AtomSeq (card, j0)` and pairwise disjointness
  `kk_disjoint_sets` (1865–1867; 505–508).

**Why no generator axiom.** The classical generator axiom ("every
constructor application denotes") has *no finite models* for recursive
types (kuncak-jackson-fse2005-datatypes.txt, lines 98, 171, 206). Kuncak &
Jackson show that the SUA axioms (Selector, Uniqueness, Acyclicity) alone
precisely axiomatize *subterm-closed finite substructures* of the datatype
(paper line 343; cited by blanchette-tap2010-relational.txt 686–706), and
checking the formula in every subterm-closed substructure is sound for
both ∃ and ∀ once partiality of constructors is handled 3-valuedly. In
Nitpick's encoding, exhaustiveness over the *represented* atoms is the
partition axiom above (every atom is some constructor's value); what is
dropped is totality of constructors — a constructor application whose
value would fall outside the scope simply yields the empty relation
(`Opt` rep, Unknown), which the Kleene semantics of §1.6 handles soundly.

### 3.5 Acyclicity (A): NFA + SCC decomposition

Singly-recursive datatypes are handled entirely by the *bounds*
(§2.3, comment 1538–1539). For mutual/nested recursion, explicit axioms:

- An "NFA" is built with one state per deep, non-co datatype and one
  transition per selector projection that lands in another datatype:
  `nfa_transitions_for_sel` (1472–1485) takes selector x with rep-derived
  `type_schema` and, for each column `j ≥ 1` whose type is a datatype in
  `dtypes`, emits transition `((x, kk_project r [0, j]), T)` — the binary
  projection of the (possibly n-ary, for `Struct`-argument selectors)
  selector relation onto (value, that argument column).
  `nfa_transitions_for_constr` (1487–1490) collects over all selectors;
  `nfa_entry_for_data_type` (1492–1497) skips codatatypes (`co = true`)
  and shallow types.
- `strongly_connected_sub_nfas` (1527–1536): build a type graph
  (`Typ_Graph`), take SCCs (`Typ_Graph.strong_conn`), restrict the NFA to
  each SCC.
- Per SCC and per state `start_T`:
  `acyclicity_axioms_for_data_type` (1540–1545) —
  `kk_no (kk_intersect (loop_path_rel_expr kk nfa (pull start_T states)
  start_T) KK.Iden)`, i.e. **no atom reaches itself by a nonempty
  selector path**. Single-state SCCs get no axiom (1540, bounds already
  break those cycles).
- The path expressions (1501–1525) implement Kleene-style state
  elimination: `direct_path_rel_exprs` = union of one-step transitions
  between two states; `any_path_rel_expr kk nfa Ts start final` eliminates
  the pivot states `Ts` one at a time via
  `knot_path_rel_expr` = (any-path knot→final) ⋈ (loop at knot)* ⋈
  (any-path start→knot) (1512–1516);
  `loop_path_rel_expr` (1517–1525) is the loop language at a state, using
  `kk_closure` when the eliminated state is the loop state itself.
  Note joins compose right-to-left here (`kk_join r_yz r_xy` = x→z since
  Kodkod join composes on the shared middle column with the tuple order
  (value, argument)).
- The peephole rule `s_no (Intersect (Closure (Rel x), Iden)) = Acyclic x`
  (peephole 349) turns the common special case into Kodkod's native
  `Acyclic`.

### 3.6 Datatype symmetry breaking (`datatype_sym_break`)

`sym_break_axioms_for_data_types hol_ctxt binarize need_us
datatype_sym_break kk rel_table nfas dtypes` (1743–1762). Semantics of the
option value D (default **5**, nitpick_commands.ML 57): `0` disables;
otherwise the candidate datatypes are filtered to those that are

- acyclic (1748), have ≥ 2 constructors (1749),
- `card ≥ min_sym_break_card = 7` (1741, 1751),
- have only first-order constructor argument types (1752–1753),
- do not occur in any needed value (1754–1756),

and if more than D remain, sorted by `data_type_ord` **descending**
(1757–1760; `data_type_ord`, 1609–1614: by card, then `self_rec`, then
number of constructors) and the **top D** taken. So `datatype_sym_break =
5` means: emit ordering axioms for at most the 5 "most promising"
(largest/most symmetric) eligible datatypes.

Per datatype (1724–1735): constructors sorted by `constr_ord`
(1603–1607: by delta, epsilon, arity, name), then axioms for every
ordered pair — `(EQUAL, (C,C))` for each C, `(LESS, (C1,C2))` and
`(GREATER, (C2,C1))` for each unordered pair.

`sym_break_axioms_for_constr_pair` (1652–1722) — the core. Let `z` be the
datatype's atom segment (from the discriminator's rep, 1673–1677) paired
with `should_tabulate_suc_for_type dtypes dataT` (1619–1623: tabulate iff
asymmetric type or self-recursive datatype; the comment at 1616–1618
explains that suc *must* be tabulated for types whose selector bounds
break cycles, otherwise the bound-level order and the TotalOrdering-level
order can disagree and produce **spurious models**). Helpers:

- `all_ge kk z r = r ⋈ (suc_z)^*` — atoms ≥ r (1597–1598);
- `gt kk z r1 r2 = r1 ⊆ r2 ⋈ (suc_z)^+` — r1 > r2 (1600–1601);
  both over `Rel (suc_rel_for_atom_seq z)` whose bound/axiom §2.4
  supplies.
- `subterms_r no_direct sel_xs j` (1692–1695): all τ-subterms of atom
  `Var j` reachable through the NFA loops at dataT, with selector edges
  filtered by `filter_out_sels` (1686–1691): drop the first own selector
  for the EQUAL case (checked by the lex order instead) and drop direct
  τ-selectors already ordered by the bounds.

The axiom (1697–1720), for x ∈ is-C1, y ∈ is-C2:

```
∀x ∈ is-C1, y ∈ is-C2.
  (y > x, decided statically when segments are disjoint:
     delta2 ≥ epsilon1 ⇒ True; delta1 ≥ epsilon2−1 ⇒ False)   (1700–1702)
  →   (∃s ∈ subterms(y). s ≥ x)          -- y uses a big subterm (1703–1708;
       skipped as True for the nil-like constructor, 1644–1650, 1704–1705)
    ∨ (case order of
         EQUAL   ⇒ lex_order_rel_expr ... ∧ ∀s ∈ subterms(x). y > s
         LESS    ⇒ ∀s ∈ subterms(x). y > s
         GREATER ⇒ False)                                       (1709–1720)
```

`lex_order_rel_expr` (1625–1642) compares the two atoms' selector values
lexicographically, but **only for selectors with rep `Func (Atom _,
Atom x)`** (atoms are comparable via suc); non-atom components are skipped
(comment 1640–1641). Last comparable selector uses strict `gt`; earlier
ones use `⊆ all_ge` plus an implication chaining equality to the rest.

Intuition (matches TAP-2010 §"symmetry breaking"): atoms within a
datatype block are forced into a canonical order — an atom of a "larger"
constructor, or a lexicographically larger same-constructor atom, must
come later, unless justified by a larger subterm.

### 3.7 Needed-value axioms (`need` option)

`needed_values_for_data_type need_us ofs dtype` (1559–1590) tries to
assign each user-required constructor term (a `Construct` nut) a distinct
atom inside its constructor's `[delta, delta+epsilon)` segment, bottom-up
through subterms; returns `NONE` if the scope can't fit them. Caller:
nitpick.ML 536–539. `needed_value_axioms_for_data_type` (1592–1595):
`NONE ⇒ [KK.False]` (scope unsat); otherwise, for each pinned pair
`(u, j)`, the equation `KK.Atom j = ⟦u⟧` obtained by translating
`DefEq (RelReg 0, u)` and substituting the atom
(`atom_equation_for_nut`, 1550–1557); skipped entirely for nat-like
datatypes (1594). For M3, passing `need_us = []` makes
`needed_values_for_data_type` return `SOME []` (1559) and all
`need_vals` paths degrade to the plain behavior.

### 3.8 Records

**There is no record-specific code in nitpick_kodkod.ML or
nitpick_peephole.ML** (verified: no occurrence of "record" in either
file). Isabelle records reach this layer as ordinary single-constructor
datatypes (constructor/selector synthesis happens in nitpick_hol.ML's
constructor machinery). Consequences for the translation: one constructor
⇒ `exclusive`, `delta = 0`, `epsilon = card` (scope 426–428), so the
discriminator bound is exact (§2.3), selector axioms use the native
`Function` form (§3.2), the partition axiom degenerates to the arithmetic
check, and no acyclicity/sym-break axioms apply (single-constructor,
filtered at 1540 and 1749). HOL4 records are literally single-constructor
datatypes, so M3 needs no extra work beyond routing their field selectors
through the same synthetic-selector path.

---

## 4. Formula translation (nitpick_kodkod.ML 754–1452)

### 4.1 Entry point and mutual-recursion map

`kodkod_formula_from_nut ofs kk u` (754–1452) returns
`to_f_with_polarity Pos u` (1452). Locals: `main_j0 = offset_of_type ofs
bool_T`, `bool_atom_R = Atom (2, main_j0)`, `false_atom`/`true_atom`
(762–766), `formula_from_opt_atom`/`formula_from_atom` (767–771),
`unpack_formulas`/`kk_vect_set_bool_op` (772–776). Mutually recursive
family: `to_f` (777–903), `to_f_with_polarity` (904–909), `to_r`
(910–1290), `to_decl` (1291–1293), `to_expr_assign` (1294–1298),
`to_atom/to_struct/to_vect/to_func/to_opt/to_rep` (1299–1318),
`to_integer` (1319), `to_guard` (1320–1336), `to_project` (1337–1339),
`to_product` (1340), `to_nth_pair_sel` (1341–1362), `to_set_bool_op`
(1363–1377, **apparently dead — no call site**; verified by grep),
`to_bit_word_unary_op`/`to_bit_word_binary_op` (1378–1406, M4),
`to_apply` (1407–1435), `to_apply_vect` (1436–1444), `to_could_be_unrep`
(1445–1446), `to_compare_with_unrep` (1447–1451).

### 4.2 `to_f`: formulas

Dispatch on `rep_of u` (777–903): `Formula polar` handles the nut cases
below; `Atom (2, j0)` reads the atom (`formula_from_atom j0 (to_r u)`,
902). `to_f_with_polarity` (904–909) additionally accepts
`Opt (Atom (2, j0))` via `formula_from_opt_atom polar` (§1.6).

- `Cst False/True` (781–782).
- `Op1 Not`: `kk_not (to_f_with_polarity (flip_polarity polar) u1)`
  (783–784) — polarity flows through negation.
- `Op1 Finite` (785–793): with non-opt argument `True` at `Neut`
  (comment "sound?"), `False` at Pos, `True` at Neg — i.e. finiteness of
  an opt set is treated as unknown. (All scope-representable sets are
  finite; the Pos/Neg values approximate the fact that the *real* set may
  be infinite.)
- `Op1 IsUnknown`: `kk_no (to_r u1)` (794).
- `Op1 Cast` (795).
- `Op2 All/Exist`: `kk_all/kk_exist (untuple to_decl u1)
  (to_f_with_polarity polar u2)` (796–799) — bound-variable decls are
  `DeclOne ((1,j), AtomSeq schema)` (1291–1293).
- `Op2 Or/And` (800–803): pointwise with same polarity.
- `Op2 Less` at formula rep (804–806): re-dispatch through the r-level
  with rep `Opt bool_atom_R`, read back with polarity.
- `Op2 DefEq` (807–824): with formula min-rep, `kk_iff` of the two sides
  at the *inner* polarity. Otherwise (relational): if there are no
  optional arguments on the LHS, or the min rep isn't `Opt`, or the LHS
  is an eval marker, emit
  `⋁ (no arg_i) ∨ (⟦u1⟧ = ⟦u2⟧)` — a definition holds vacuously where an
  argument is unrepresented; else `⟦u1⟧ ⊆ ⟦u2⟧` (the defined graph is
  contained in the definiens).
- `Op2 Eq` (825–888) — equality per rep:
  - formula min-rep ⇒ `kk_iff` (826–828);
  - **opt min-rep** (830–868): `Neut` ⇒ plain `kk_rel_eq` (a "hackish
    optimization" continuing a nut-layer trick — sound only because the
    nut layer only leaves Neut+opt equalities in contexts constructed for
    it, 831–833); one side `Cst Unrep` ⇒ `to_could_be_unrep` (834–837:
    at Neg an unrep-comparison can only hold if the other side is empty,
    `kk_no`; at Pos `False`); otherwise with `r1`, `r2`: Pos & not both
    opt ⇒ `kk_rel_eq`; Pos & both opt & lone arity-1 ⇒
    `kk_some (r1 ∩ r2)` (definitely equal iff they share the atom);
    Neg & lone arity-1 ⇒ `kk_lone (r1 ∪ r2)` (possibly equal iff union
    has ≤ 1 atom); Neg & exactly one opt ⇒ `non-opt ⊆ opt` (855–858);
    fallback ⇒ guarded bool atom: `formula_from_opt_atom polar bool_j0
    (to_guard [u1,u2] bool_atom_R (bool_atom_of (r1 = r2)))` (863–867);
  - non-opt min-rep (869–888): one-rep products are compared
    component-wise with `kk_subset` (unary subset of singleton = equality;
    874–885), else `kk_rel_eq`.
- `Op2 Apply` at formula rep (889–894): at Neg with function rep
  `Func (R, Formula Neut)`, membership is `to_opt R u2 ⊆ to_r u1`
  (an unknown argument makes the application possibly-true); otherwise
  re-dispatch at rep `Opt (Atom (2, offset bool))`.
- `Op3 Let` (895–896) via `to_expr_assign`; `Op3 If` (897–899) —
  condition at `to_f` (Neut), branches keep polarity.
- `FormulaReg` (900).

### 4.3 `to_r`: relational expressions

Constants (912–1048):

- `False/True` at Atom rep ⇒ bool atoms (912–913).
- `Iden` (914–934): as a set of pairs `Func (Struct [R1, R2], Formula
  Neut)`: if `R1 = R2` unary, `Iden ∩ (block × Univ)`; else a
  comprehension equating the two sides converted to `min_rep R1 R2`
  (918–931); `Func (Atom (1, j0), _)` degenerates to `Atom j0` (932);
  `set`-typed Iden re-enters with a one_rep domain (933–934).
- `Num j` (935–946): word ⇒ M4 branch; int ⇒ `atom_for_int`-mapped atom,
  `KK.None` when out of range and rep is opt (else NUT error); nat/other
  ⇒ `Atom (j + offset)` if `j < card`, else `None`/error. **Numeric
  literals are single atoms** (unary encoding).
- `Unknown`/`Unrep` ⇒ typed empty rel (947–948).
- `Suc` (949–953): nat with `Func (Atom x, _)` rep ⇒
  `suc_rel ∩ (Univ × AtomSeq x)` — the global successor table cut to the
  nat block so that `Suc (k−1)` is Unknown; a total `Func (Atom _, _)`
  (can only arise when the rep is opt) ⇒ raw `Rel suc_rel`; word ⇒ M4.
- `Add/Subtract/Multiply/Divide` at nat/int ⇒ the corresponding
  `KK.Rel *_rel` table (954–955, 964–967, 978–981, 992–993); word
  variants ⇒ `to_bit_word_binary_op` (M4; 956–963, 968–977, 982–991,
  994–1011).
- `Gcd/Lcm/Fracs/NormFrac` (1012–1017) ⇒ tables (rat/real support; not
  M3).
- `NatToInt/IntToNat` unary reps (1018–1045): identity or
  `Iden ∩ (overlapping-prefix × Univ)` plus, for IntToNat, mapping the
  negative atoms to atom 0 (`kk_union` of a product with `Atom nat_j0`,
  1038–1042). Both **require `nat_j0 = int_j0`** (1027, 1044) — another
  reason nat and int share the main block. Word versions M4 (1028–1029,
  1046–1048).

Op1 (1049–1126):

- `Not` (relational, 3-valued value) ⇒ `kk_not3 (to_rep R u1)` (1049).
- `Finite` at `Opt (Atom _)` ⇒ `KK.None` (1050) — unknown.
- `Converse` (1051–1074): projection permutation swapping the two
  argument groups, then rep conversion.
- `Closure` (1075–1099): non-opt ⇒
  `rel_expr_from_rel_expr kk R R' (kk_closure (to_rep R' u1))` with
  `R' = rep_to_binary_rel_rep ofs T1 (rep_of u1)` (1096–1099). Opt ⇒
  three-valued closure (1076–1095): with `r` the opt pair-to-bool rep,
  `true_r = closure (r ⋈ TRUE)` (definitely-reachable);
  `false_r = full − closure (full − (r ⋈ FALSE))` (a pair is
  definitely-unreachable iff it isn't in the closure of the
  not-definitely-false graph); result
  `(true_r × TRUE) ∪ (false_r × FALSE)`.
- `SingletonSet` (1100–1111): `{x}` as `Func (R1, Formula Neut)` is just
  the element; `Func (R1, Opt _)` guards emptiness of the (opt) element
  and otherwise converts the element to a total characteristic function;
  the `Cst Unrep` element special case yields the all-FALSE function
  (1100–1101).
- `SafeThe` (1112–1116): opt ⇒ `⟦u1⟧ ⋈ TRUE` on the
  `Func (unopt R, Opt bool)` view (the unique member if the set is a
  definite singleton, empty otherwise); non-opt ⇒ read the
  `Func (R, Formula Neut)` set directly.
- `First/Second` ⇒ `to_nth_pair_sel 0/1` (1117–1118; 1341–1362:
  tuples project directly; otherwise the pair value is converted to
  `Opt (Struct Rs)` — with Rs reconstructed from cardinalities if the rep
  is an Atom — and column-projected via `to_project`).
- `Cast` (1119–1126): formula→bool-atom or general rep conversion.

Op2/Op3 (1127–1259):

- `All` at `Opt` rep ⇒ `¬∃¬` rewrite (1127–1129).
- `Exist` at `Opt` rep (1130–1141): non-opt body ⇒
  `if ∃ds. f then TRUE else None` (unknown when false — the domain might
  be incomplete); opt body ⇒
  `(if ∃ds. r2 = TRUE then TRUE else None) ∪
   (if ∀ds. r2 = FALSE then FALSE else None)`.
- `Or/And` on 3-valued atoms (1142–1147): with one definite operand `f`,
  `Or ⇒ if f then TRUE else r_other`; `And ⇒ if f then r_other else
  FALSE` (the definite operand is evaluated 2-valuedly first).
- `Less` (1148–1170): nat ⇒ `kk_nat_less (to_integer u1) (to_integer
  u2)` with `Unrep` comparisons special-cased through
  `to_compare_with_unrep` (1151–1152, 1447–1451: `n < Unrep` is TRUE if
  n is some value — every representable nat is below an unrepresentable
  one — with the opt guard); int ⇒ `kk_int_less`; other types = words ⇒
  bit-vector `KK.LT` over `SetSum` bit sets, guarded on definedness
  (1155–1170, M4).
- `Triad` (1171–1181): §1.6.
- `Composition` (1182–1221): relational composition `O`; 2-valued case is
  a plain `kk_join` of the two pair-set views (1197–1200); 3-valued case
  computes must/may parts: `must = joins of (r ⋈ TRUE)` and
  `may = full − join-of-may-complements`, packaged as
  `(must × TRUE) ∪ ((full − may) × FALSE)` (1201–1218). Not needed for
  M3 unless HOL4 relation composition is in scope.
- `Apply` of nat subtraction with an `Unrep` subtrahend (1222–1227):
  `x − Unrep = 0` when x is definite (subtraction truncates at 0);
  otherwise fold the two integers into `nat_subtract_rel`.
- `Apply` general ⇒ `to_apply` (1228; §4.5).
- `Lambda` (1229–1243): rep `Opt (Atom (1, j0))` (unit-like domain,
  everything unknown) ⇒ guarded unit atom (1229–1230);
  `Func (_, Formula Neut)` ⇒ `kk_comprehension (untuple to_decl u1)
  (to_f u2)` — **set/function abstraction is a comprehension**
  (1231–1232); general `Func (_, R2)` ⇒ comprehension over domain and
  range decls with body `(ran_vars ⊆ ⟦u2⟧)` — an opt body yields a
  partial graph (1233–1243).
- `Op3 Let` ⇒ `kk_rel_let` (1244–1245). `Op3 If` (1246–1259): opt
  condition ⇒ union of three guarded branches (`cond = TRUE ⇒ r2`,
  `cond = FALSE ⇒ r3`, `r2 = r3 ⇒ r2`) — the third makes the value
  definite when both branches agree even if the condition is unknown;
  definite condition ⇒ `kk_rel_if`.

Leaves and tuples (1260–1290):

- `Tuple` (1260–1267): `Struct` ⇒ product of components at their reps
  (`to_product`, 1340, each via `to_opt`); `Vect (k, R)` ⇒ product of k
  components; `Atom (1, j0)` ⇒ unit atom guarded by all components being
  some.
- `Construct ([u'], _, _, [])` ⇒ `to_r u'` (1268) — a nullary
  constructor's value is its discriminator... more precisely the
  singleton `Construct` list contains only the discriminator nut.
- `Construct (discr_u :: sel_us, _, _, arg_us)` (1269–1286): the
  constructor *value* is computed by inverting selectors:
  for each selector/argument pair, the set of datatype atoms whose
  selector value equals the argument — `one` argument reps use
  `kk_n_fold_join` against the *flipped* selector
  (`kk_project sel_r (flip_nums arity)`, 61: rotate so the value column
  is last, i.e. sel⁻¹); non-one reps use a comprehension over the
  discriminator with `x.sel = arg`, guarded when the argument is opt;
  the result is the **intersection** of all these sets (1286). Combined
  with the U axiom this denotes at most one atom; with segments/partition
  it is exactly the constructed value when represented, else empty.
- `BoundRel ⇒ Var`, `FreeRel ⇒ Rel`, `RelReg` (1287–1289).

Auxiliaries:

- `to_guard guard_us R r` (1320–1336): collect plain opt args (whose
  translations aren't already syntactic sub-joins of `r`, via
  `unpack_joins`) and opt function args; if any is empty
  (`kk_no`) / not-a-function (`kk_not (kk_n_ary_function ...)`), the
  result is the typed empty rel instead of `r` — undefinedness
  propagation.
- `to_integer u = to_opt (one_rep ofs (type_of u) (rep_of u)) u` (1319):
  normalize a nat/int value to a (possibly opt) single atom.

### 4.4 Rep-coercion machinery (556–738)

`rel_expr_from_rel_expr kk new_R old_R r` (719–737): identity when unopted
reps agree; **refuses Opt→non-Opt** (724–725, raises REP); dispatches on
the unopted target:

- `atom_from_rel_expr` (580–591): Func→Vect first, then
  `lone_rep_fallback`.
- `struct_from_rel_expr` (592–609): componentwise re-coercion when the
  component cardinalities match, else fallback.
- `vect_from_rel_expr` (610–630): from `Func (R1, Formula Neut)` — one
  bool-atom chunk per domain singleton via `kk_subset`; from
  `Func (R1, R2)` — one joined chunk per domain singleton.
- `func_from_no_opt_rel_expr` (631–718): Atom→Func goes through Vect
  (631–638); Vect→set-Func unions `⟨FALSE-or-TRUE⟩ × arg` chunks
  (639–649); Func→Func with only rep changes uses comprehensions
  equating the converted domain/range products with the application
  (696–716); set-Func→bool-atom-Func uses `kk_override` of the all-FALSE
  function with the TRUE graph (677–682).
- `lone_rep_fallback` (564–579): last resort between any two lone reps of
  equal cardinality — a `kk_case_switch` (557–559) over
  `all_singletons_for_rep` (439–443), i.e. a big union of
  `old_singleton × new_singleton` pairs joined against `r`; guarded by
  `lone_rep_fallback_max_card = 4096` (561).

### 4.5 Function application: the `kk_join` chains

`to_apply res_R func_u arg_u` (1407–1435), by the function's unopted rep:

- `Atom (1, j0)`: constant function; result is the coerced atom, guarded
  on the argument (1411–1413).
- `Atom (k, _)`: decode the atom into `Vect (dom_card, ran_R)` (ran card
  = `exact_root dom_card k`) and fall through to the vector case
  (1414–1423).
- `Vect (1, R')`: single-entry vector (1424–1426); `Vect (k, R')` ⇒
  `to_apply_vect` (1427, 1436–1444): unpack the vector into k chunks and
  `kk_case_switch` on the argument against `all_singletons_for_rep` — a
  table dispatch.
- `Func (R, Formula Neut)` (set as predicate): result bool atom from
  `to_opt R arg ⊆ func_r`, guarded (1428–1430).
- `Func (R1, R2)`: `kk_n_fold_join kk true R1 R2 (to_opt R1 arg) func_r`,
  coerced to `res_R`, and additionally guarded when the body is
  `Formula Neut` (1431–1434).

`kk_n_fold_join` (540–555) is the "join chain": arity-1 domains use a
single `kk_join`; higher-arity domains fold `kk_join` per column when the
argument is a decomposable product (or inline, unpacked via
`unpack_vect_in_chunks`); the general fallback is
`project ((arg × full_ran) ∩ func) [arity1 ..]` — intersect-then-project
instead of joining a non-product.

### 4.6 Unsound-problem bounded quantifiers (nut layer)

Nothing differs at the Kodkod level; the difference is made earlier by
`choose_reps_in_nut scope unsound table def` (nitpick_nut.ML 812 ff.,
called at nitpick.ML 493–498):

- Quantifiers (nut 971–998): after choosing reps, if `polar = Neut` and
  the body is opt, a Triad is built (979–980). Otherwise the quantifier
  `quant_u` is kept as is **only if** `def`, or
  `unsound andalso (polar = Pos) = (oper = All)`, or the bound variable's
  type is complete (983–985). In the remaining (sound, potentially
  value-missing) cases the quantifier is conjoined (All) / disjoined
  (Exist) with an "unrepified" copy `unrepified_u`
  (988–996, `unrepify_nut_in_nut`: the body instantiated with an
  unrepresented witness), making a possibly-incomplete domain sound. In
  an *unsound* (potential-model) problem a positive ∀ / negative ∃ skips
  that extra formula — this is exactly the bounded quantification that
  makes "unsound" problems find potential counterexamples.
- Equality (nut 929–938): in a sound problem at Pos over a non-concrete
  type, `Eq` becomes `False` (or a Triad at Neut) since asserting
  equality could be justified only by unrepresented values;
  `unsound orelse polar = Neg` keeps the real translation.
- Unknown/Unrep constants at boolean type flip with `unsound ?
  flip_polarity` (nut 858–862).

---

## 5. Kodkod-level vs datatype-level symmetry breaking

Two independent mechanisms:

1. **`kodkod_sym_break`** (default 15, nitpick_commands.ML 58): passed
   verbatim as the Kodkodi setting `("symmetry_breaking",
   string_of_int kodkod_sym_break)` (nitpick.ML 529). This is Kodkod's
   own generic lex-leader symmetry-breaking predicate budget computed
   from the bound declarations; **nothing in the translation changes** —
   it is purely a solver knob emitted with the problem settings.
2. **`datatype_sym_break`** (default 5, commands 57): explicit ordering
   axioms generated by `sym_break_axioms_for_data_types`
   (kodkod 1743–1762, §3.6) and conjoined into the formula among the
   declarative axioms (nitpick.ML 542–545, 557). These exploit
   datatype-specific structure Kodkod cannot see (constructor segments,
   selector lex order, subterm order) — TAP-2010's point that generic SB
   is weak once bounds are partial.

The two interact only through the suc relations: the datatype axioms
reference `suc_rel_for_atom_seq` rels, whose bounds/axioms come from the
built-in-rel scan (§2.4), and the tabulate-vs-TotalOrdering choice
(1616–1623) exists to keep the axiom-level order consistent with the
bound-level cycle-breaking order.

---

## 6. M4-only inventory and M3 closure check

M3 scope (PLAN §4): plain datatypes (SUA + acyclicity NFA + datatype
sym-break), records, unary nat/int, sets/functions, wf-recursive
functions. Everything below is safely stubbed/omitted for M3; the listed
lines are the *only* places each feature touches these two files.

nitpick_peephole.ML:

- `unsigned_bit_word_sel_rel`, `signed_bit_word_sel_rel` (109–110):
  binary words (M4). Referenced only at kodkod 143–147 (excluded from the
  built-in scan), 740–744, and nitpick_nut 1146–1148.
- `gcd_rel`, `lcm_rel` (123–124), `norm_frac_rel` (125): rat/real
  (beyond M3; arguably beyond M4 for HOL4 — decide in plan).
- `is_twos_complement_representable` (143–144): bits mode + `max` axioms;
  with `bits = 0` and no `max`, unreachable.
- Everything else in the peephole is M3-relevant (the suc family is used
  by datatype sym-break, which is M3).

nitpick_kodkod.ML — mark M4/skip:

- `check_bits` (83–95) and `pow_of_two_int_bounds` (132–139): bits
  (binary int) mode only (guarded by `bits = 0` at nitpick.ML 558,
  564–565).
- `bisim_iterator_max` branch of `bound_for_plain_rel` (311–315):
  codatatypes.
- codatatype skip in `nfa_entry_for_data_type` (`co = true ⇒ NONE`,
  1492) and `is_data_type_acyclic` (58–59): keep the predicate, the
  `co` field is always false in M3.
- `binarize` flag threading (`binarized_and_boxed_nth_sel_for_constr` at
  1477, 1665, 1769, 1836): binary-nat datatype encoding (M4); with
  `binarize = false` it is `nth_sel_for_constr`. M3 port: drop the flag.
- word/bit branches of `to_r`: `Num` word (936–937), `Suc` word
  (949–950), `Add/Subtract/Multiply/Divide` word (956–963, 968–977,
  982–991, 994–1011), `NatToInt/IntToNat` word (1028–1029, 1046–1048),
  `Less` fallthrough for words (1155–1170), `bit_set_from_atom` /
  `int_expr_from_atom` / `atom_from_int_expr` (740–753),
  `to_bit_word_unary_op`/`to_bit_word_binary_op` (1378–1406).
- `Gcd/Lcm/Fracs/NormFrac` (1012–1017): rat/real.
- `Op2 Composition` (1182–1221) and `Op1 Converse` (1051–1074): only
  needed if HOL4 relation constants (`O`, converse) are mapped; optional
  for M3.
- needed values (`need` option): 328–336, 352–398 (inside
  `bound_for_sel_rel`), 1550–1595, 1737–1756 filters, and the
  `all_values_are_needed` branches of §§3.2–3.4. Passing `need_us = []`
  makes all of it inert (`needed_values_for_data_type [] _ _ = SOME []`,
  1559); M3 can keep the hooks or hard-stub with empty lists.
- iterator types: only via `is_asymmetric_non_data_type`
  (scope 97–98) inside `should_tabulate_suc_for_type` (1619–1623) and the
  offset table; inductive-unrolling and the "star trick" for linear
  inductive predicates live in nitpick_preproc/nitpick_hol, **not** in
  these two files — their only footprint here is that unrolled
  definitions arrive as ordinary equations and `Op1 Closure` (used by the
  star-optimized form and by `trancl`). Keep `Closure` (1075–1099).
- Boxing (FunBox/PairBox) and quotients: **no code in either file**
  (boxes arrive as ordinary constructed types; quotients are eliminated
  in nitpick_hol). Verified: no occurrence of "box"/"quotient" logic in
  nitpick_kodkod.ML beyond the `binarized_and_boxed_*` helper *name*.
- `to_set_bool_op`/`kk_vect_set_bool_op` (1363–1377, 774–776): dead code
  (no call sites) — omit.

Closure check (does any M3 path call an M4-only helper?):

- Bounds: `bound_for_plain_rel` M3 path never hits the bisim branch
  (guarded by nick, 311). `bound_for_sel_rel` uses only
  `constr_spec`/`is_data_type_nat_like`/acyclicity/need-vals (inert).
  Built-in-rel bounds are demand-driven by the formula scan (141–150), so
  gcd/lcm/norm_frac/word tables are only tabulated if the corresponding
  constants were translated — which M3 never does. ✔
- Datatype axioms: sel/uniqueness/partition/acyclicity/sym-break use
  `const_triple`, the NFA, `suc_rel_for_atom_seq`, `kk_n_ary_function` —
  all M3-clean. The `bits` parameter only matters when `explicit_max`
  exceeds the segment (1806–1812); with `bits = 0` that path is the
  `KK.LE`+`sequential_int_bounds` route, still M3-clean. ✔
- `to_f`/`to_r`: for the M3 nut vocabulary (False/True/Iden/Num at
  nat+int/Unknown/Unrep/Suc/Add/Subtract/Multiply/Divide at
  nat+int/NatToInt/IntToNat unary; Not/Finite/IsUnknown/Cast/Closure/
  SingletonSet/SafeThe/First/Second; All/Exist/Or/And/Less at
  nat+int/DefEq/Eq/Triad/Apply/Lambda; Let/If; Tuple/Construct/
  BoundRel/FreeRel/RelReg + registers) every reachable helper is in
  {coercions, to_guard, kk_n_fold_join, atom_from_formula, tabulated
  rels}. The word-only helpers are reachable **only** from word-typed
  constant branches (type-guarded) and the `Less` fallthrough
  (type-guarded to non-nat/int at 1149–1155). **Conclusion: the M3
  subset is closed**, provided preprocessing never emits word/rat/real
  constants and `Less` only at num/int — which the HOL4 port controls. ✔

---

## 7. Isabelle-specific dependencies and HOL4 replacements

Sorts/type classes: **none in these two files.** All types reaching this
layer are ground/monomorphic; arithmetic constants are recognized by
matched *types* (`\<^typ>\<open>nat\<close>` etc., e.g. kodkod 951–955),
not by class dictionaries. HOL4 replacement: match against
`numSyntax.num`, `intSyntax.int_ty`.

Concrete dependencies and replacements:

| Isabelle artifact | Used at | HOL4 replacement |
|---|---|---|
| `Typtab` (`ofs : int Typtab.table`) | kodkod 754, scope 378–392 | `Redblackmap` keyed by `hol_type` (`Type.compare`) with a distinguished default key replacing `dummyT` |
| `Typ_Graph` + `strong_conn` | 1527–1536 | small local Tarjan/Kosaraju SCC over an adjacency list of `hol_type` (no HOL4 stdlib SCC assumed — UNVERIFIED whether one exists; writing ~40 lines is safe) |
| `AList.lookup/find`, `index_seq`, `map_filter`, `fold1`, `foldl1`, `apply2`, `` `(...)` ``, `?`, `|>>`, `oo`/`ooo` | throughout | already ported in M1/M2 utility layer or trivial in `Lib` (`assoc`, `mapfilter`, `List.tabulate`, `##`) |
| `int_ord`/`prod_ord`/`bool_ord`/`string_ord` | 1603–1614 | `Int.compare`, `pair_compare`, `String.compare`, hand-rolled bool order |
| `\<^const_name>` antiquotations: `bisim_iterator_max` (311), `List.set` (1455), `fst`/`Pair` etc. via `constr_name_for_sel_like` (nitpick_hol 1004) | | HOL4 name strings (`"FST"`, `","`); `List.set` special case disappears (HOL4 `set`/`LIST_TO_SET` mapping decided in the rep layer) |
| sel/discr name mangling (`sel_prefix`, `discr_prefix`, `original_name`, `sel_no_from_name`, nitpick_hol 300–338, 915–938) | 342, 360, 1470 | port the same synthetic-name scheme; ensure the separator can't clash with HOL4 identifiers |
| `Proof.context` + `Syntax.pretty_typ` (bound comments, 304–307) | | `type_to_string`; comments are Kodkodi-side only |
| `HOLogic.dest_prodT`, `strip_type`, `body_type`, `range_type` | 1053, 1184–1185, 1380 | `pairSyntax.dest_prod`, `strip_fun`, `Type` destructors |
| `Integer.add/max/prod`, `Unsynchronized.ref`, `Time` | various; nitpick.ML | plain SML |
| Kodkod AST (`kodkod.ML`): needs `Acyclic`, `Function`, `Functional`, `TotalOrdering`, `TupleIndex`, `TupleAtomSeq`, `TupleUnion`, `Cardinality`, `LE`, `Num`, registers | peephole 349; kodkod 272–291, 476–477, 1808 | the M3 Kodkod bridge (see kodkod-try-integration.md) must expose these constructors and print them in Kodkodi syntax — check `TotalOrdering`/`Acyclic` support early |
| exceptions `TOO_LARGE`/`TOO_SMALL`/`ARG`/`BAD`/`REP`/`NUT`/`SAME` (nitpick_util) | throughout | port as HOL4 exceptions; `SAME ()`-driven backtracking style can be kept or rewritten with option types |

---

## 8. Open design questions for the plan

1. **`need` option in M3?** All hooks (`need_vals`, needed-value axioms,
   sym-break filter) degrade gracefully with empty input. Options:
   (a) port the hooks with `need_us = []` hard-wired; (b) strip them for
   a smaller first port. Recommendation: (a) — the code paths are
   interleaved with `bound_for_sel_rel` and stripping them makes later
   reinstatement error-prone.
2. **Datatype sym-break fidelity.** The tabulate-vs-TotalOrdering subtlety
   (1616–1623) is a known soundness trap. Port verbatim, or start with
   `should_tabulate_suc_for_type = K true` (always tabulate; costs table
   size ≤ card²) and add TotalOrdering later? Recommendation: always
   tabulate initially — simpler and removes the incompatible-orders risk;
   revisit if profiles show table blowup. (Deviation from upstream; flag
   for owner.)
3. **max_squeeze_card = 49** (peephole 146–155) caps sym-broken datatype
   cardinality by construction of the suc-rel index encoding. Keep the
   encoding-in-the-index trick, or carry an explicit environment of
   needed suc rels? The trick keeps
   `bounds_and_axioms_for_built_in_rels_in_formulas` a pure formula scan;
   an environment is cleaner but touches the assembly flow.
4. **Universe-layout fallback.** Keep the `check_arity`-failure retry with
   `ofs = Typtab.empty` (nitpick.ML 571–578)? It matters only for large
   scopes with high-arity reps. Recommendation: keep — cheap and it
   rescues real scopes.
5. **`Op2 Composition`/`Op1 Converse`** — include in M3 (HOL4 `O`,
   `inv`/converse on relations) or defer? Pure additions; recommend
   defer unless relation constants are mapped in the M3 constant table.
6. **`Finite` semantics** (785–793, "sound?" comment upstream): decide
   whether to replicate the `Neut ⇒ True` approximation for HOL4
   `FINITE`; safer alternative is `Inapplicable` for opt sets. Flag for
   owner (soundness-adjacent).
7. **Kodkodi settings**: which of `sharing=3`, `flatten=false`, `delay`
   survive in our bridge; and whether `kodkod_sym_break`/
   `datatype_sym_break` defaults (15/5) carry over unchanged.
8. **Dead code**: omit `to_set_bool_op`/`kk_vect_set_bool_op`
   (1363–1377, 774–776) and note it in the port so nobody "fixes" the
   missing callers.
9. **wf-recursive functions** need nothing here — they arrive as plain
   `FreeRel`s with `Func` reps plus definitional equations (`DefEq`) from
   preprocessing; confirm the M3 preprocessing plan produces exactly
   that shape so `declarative_axiom_for_plain_rel` +
   `kk_n_ary_function` cover them.
10. **`nat_j0 = int_j0 = main_j0` invariant** (nitpick.ML 470–474,
    kodkod 1027, 1044): the port must preserve the shared trailing block
    (dummy-key fallback in the offset table) or generalize
    `NatToInt`/`IntToNat`; recommend preserving.
