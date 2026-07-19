# M4 research: nitpick_mono.ML — monotonicity calculus, consumers, finitization

*Date: 2026-07-19. Method: complete line-by-line read of
`.agent-files/source/nitpick_mono.ML` (1166 lines), targeted reads of
its callers and consumers in `nitpick.ML`, `nitpick_scope.ML`,
`nitpick_hol.ML`, `nitpick_rep.ML`, `nitpick_nut.ML`,
`nitpick_model.ML`, `nitpick_preproc.ML`, `nitpick_commands.ML`, the
SAT infrastructure it invokes (`prop_logic.ML`, `sat_solver.ML` —
newly snapshotted into `.agent-files/source/` from
`~/.local/opt/Isabelle2025-2/src/HOL/Tools/`, and
`nitpick_mono.ML` verified byte-identical between snapshot and
distribution), the JAR 2011 paper
(`.agent-files/papers/blanchette-krauss-jar2011-monotonicity.txt`),
and the current M3 implementation in `src/HolRefute/`. All Isabelle
line references resolve against the `.agent-files/source/` copies
(Isabelle2025-2). Baseline treated as verified: `m3-scope-rep-nut.md`
(esp. §3), `m3-driver.md`, `PLAN_M3.md`. Anything not directly read is
explicitly marked.*

## Contents

1. [Role, entry point, and callers](#1-role-entry-point-and-callers)
2. [The mtype language](#2-the-mtype-language)
3. [Constraint language and accumulation](#3-constraint-language)
4. [Completeness/concreteness constraints](#4-completenessconcreteness)
5. [The SAT reduction and `solve`](#5-sat-reduction)
6. [Frames: contexts for connectives and application](#6-frames)
7. [Constraint generation over terms: `consider_term`](#7-consider_term)
8. [Formula- and axiom-level traversal](#8-formula-level-traversal)
9. [Finitization](#9-finitization)
10. [Scope-layer consumption and the M3 stub](#10-scope-layer-consumption)
11. [Paper ↔ code mapping and discrepancies](#11-paper--code-mapping)
12. [Isabelle-vs-HOL4 deltas](#12-isabelle-vs-hol4-deltas)
13. [Porting inventory](#13-porting-inventory)
14. [Open questions / owner-decision candidates](#14-open-questions--owner-decision-candidates)

---

## 1. Role, entry point, and callers

### 1.1 Exported interface (mono.ML:8–15)

```sml
signature NITPICK_MONO = sig
  type hol_context = Nitpick_HOL.hol_context
  val trace : bool Unsynchronized.ref
  val formulas_monotonic :
    hol_context -> bool -> typ -> term list * term list -> bool
end
```

That is the *entire* surface. **`finitize_funs` does not exist in
Isabelle2025-2** — not in the signature, not anywhere in the Nitpick
directory (`grep -rn finitize_funs` over the distribution's
`src/HOL/Tools/Nitpick/` returns nothing; `nitpick_preproc.ML`
contains no occurrence of the string `finitize`; its
`open Nitpick_Mono` at preproc.ML:21 imports nothing that is used —
vestigial). Earlier Nitpick releases rewrote monotonic function types
into a `fin_fun` datatype through a `finitize_funs` export; whatever
the history, in the version we are porting, **no term or type
rewriting based on monotonicity exists**. The only finitization left
is datatype-level and purely scope/rep-side (§9). The `fin_fun`
residue inside mono.ML (`is_fin_fun_supported_type` 187–190,
`fin_fun_body` 192–206) now serves exclusively as *calculus-internal
precision aids* (§7.6).

`formulas_monotonic hol_ctxt binarize alpha_T (nondef_ts, def_ts)`
(1144–1164) asks: are the given formulas monotonic with respect to
the single type `alpha_T`? It:

1. builds a fresh `mdata` (caches + fresh-variable counter, 1150);
2. folds constraint generation: the first nondef formula (the negated
   conjecture) via `consider_general_formula … Plus` (1153), the
   remaining nondefs via `consider_nondefinitional_axiom` (1154),
   defs via `consider_definitional_axiom` (1155);
3. solves the accumulated constraint set with
   `solve tac_timeout (!max_fresh) cset` (1157) — `SOME asgs` ⇒
   `true` (plus a traced context print), `NONE` ⇒ `false`;
4. `handle UNSOLVABLE () => false` (1161) — raised eagerly during
   constraint generation on direct contradictions and on unsupported
   constructs; `MTYPE (loc, Ms, Ts)` re-raised as `BAD` (1162–1164) —
   an internal invariant violation that *escapes* as an error (there
   is no catch-all in `is_type_actually_monotonic`).

The `binarize` flag only selects the constructor view
(`binarized_and_boxed_data_type_constrs` at 240,
`binarized_and_boxed_constr_for_sel` at 311).

### 1.2 The only caller: nitpick.ML

`is_type_actually_monotonic` (nitpick.ML:360–363):

```sml
fun is_type_actually_monotonic T =
  Timeout.apply tac_timeout (formulas_monotonic hol_ctxt binarize T)
                      (nondef_ts, def_ts)
    handle Timeout.TIMEOUT _ => false
```

- Runs on the **preprocessed** formulas (`preprocess_formulas` output,
  nitpick.ML:301–303), *before* nut conversion is consulted for
  scopes; invoked once **per candidate type**, each invocation
  regenerating all constraints from scratch and running its own SAT
  solve. There is no caching across types or invocations; the two
  mcaches inside `mdata` (§2.4) live for one call only.
- `tac_timeout` covers one whole invocation (generation + solve);
  default 0.5 s (`nitpick_commands.ML:60`); timeout degrades to
  `false` = nonmonotonic — always sound for scope purposes
  ([m3-scope-rep-nut §3.2]).
- Two consumers of `is_type_actually_monotonic` (both nitpick.ML):
  - `is_type_monotonic` (368–373): `unique_scope` orelse user `mono`
    override orelse `is_type_fundamentally_monotonic` (356–359:
    datatypes minus quotients minus non-univ pure typedefs, number
    types, bit types) orelse **the calculus**. Partitions `all_Ts`
    into `(mono_Ts, nonmono_Ts)` (395) → scope block fusion (§10).
  - `is_type_kind_of_monotonic` (364–367): user `mono = false` blocks;
    otherwise **the calculus directly — the fundamental shortcut is
    *not* consulted here**. Feeds finitization (§9). Note the
    asymmetry: `mono := true` does *not* make a type
    kind-of-monotonic (only `SOME false` is inspected); forcing
    finitization requires `finitize := true`.
- A third, cosmetic consumer: the verbose "passed the monotonicity
  test" message (343–355, 396–404).
- Practical candidate set for `is_type_monotonic`'s calculus disjunct:
  members of `all_Ts` failing the fundamental test — TFrees, quotient
  types, non-universal pure typedefs ([m3-scope-rep-nut §3.1]). For
  `is_type_kind_of_monotonic`: additionally **infinite shallow
  datatypes** (e.g. `'a list` when never destructed) under
  `finitize = smart` — so the calculus *is* exercised with `alpha_T`
  a datatype, which `could_exist_alpha_sub_mtype` (134–137) supports
  (non-TFree alpha: `T = alpha_T orelse is_data_type ctxt T`).

---

## 2. The mtype language

### 2.1 Core datatypes (mono.ML:23–45)

```sml
datatype sign = Plus | Minus                                   (* :23 *)
type var = int                                                 (* :25 *)
datatype annotation = Gen | New | Fls | Tru                    (* :27 *)
datatype annotation_atom = A of annotation | V of var          (* :28 *)
type assign_literal = var * (sign * annotation)                (* :30 *)
datatype mtyp =                                                (* :32–37 *)
  MAlpha                          (* the type alpha_T under analysis *)
| MFun of mtyp * annotation_atom * mtyp    (* annotated arrow *)
| MPair of mtyp * mtyp
| MType of string * mtyp list     (* datatype; args = alpha-carrying
                                     binder mtypes, flattened *)
| MRec of string * typ list       (* cycle placeholder during
                                     datatype mtype construction *)
```

Annotations are the paper's M3 alphabet G/N/F/T (Definition 6.1,
paper:738–744): `Gen`eral extension, `New`-preserving (new argument ⇒
new result), `Fls`/`Tru` = false-/true-extended (new argument ⇒
default ⊥/⊤). `assign_literal (x, (Plus, a))` means "x = a",
`(x, (Minus, a))` means "x ≠ a" (printer 76–78).

`mdata` (39–45): `{hol_ctxt, binarize, alpha_T, max_fresh : int ref,
data_type_mcache : ((string * typ list) * mtyp) list ref,
constr_mcache : ((string * typ) * mtyp) list ref}`; built by
`initial_mdata` (124–127). Exceptions: `UNSOLVABLE of unit` (47),
`MTYPE of string * mtyp list * typ list` (48). `trace` ref + traced
printers at 50–118 (`string_for_mtype` prints `o` for bool/prop,
`⇒^aa`, `×`, `[s]` for MRec).

### 2.2 Alpha-occurrence predicates (129–155)

- `could_exist_alpha_subtype alpha_T T` (129–132): alpha_T (a TFree)
  occurs as a subtype of T, refusing to descend into fixpoint
  iterator types (`is_fp_iterator_type`, hol.ML:495–501 — name-prefix
  recognizers `lfpit`/`gfpit`, M4-unrolling artifacts).
- `could_exist_alpha_sub_mtype ctxt alpha_T T` (134–137): TFree alpha
  ⇒ the above; non-TFree alpha (datatype/typedef candidates) ⇒
  `T = alpha_T orelse is_data_type ctxt T` (any datatype could
  contain alpha values recursively).
- `exists_alpha_sub_mtype` (139–145): MAlpha/MRec ⇒ true, congruent
  otherwise. `exists_alpha_sub_mtype_fresh` (147–155): same but a
  `MFun (_, V _, _)` also counts (a variable-annotated arrow is
  alpha-relevant by construction).

### 2.3 Fresh mtype generation (210–270)

`fresh_mtype_for_type mdata all_minus T` (221–270), `do_type`:

- `T = alpha_T` ⇒ `MAlpha` (226–227).
- `T1 ⇒ T2` ⇒ `MFun (fresh_mfun_for_fun_type …)` (229–230), where
  the arrow annotation (210–220) is a **fresh variable**
  `V (inc max_fresh)` iff `not all_minus` ∧ domain mtype contains
  alpha (fresh sense) ∧ `is_fin_fun_supported_type (body_type T2)`
  (body is `prop`/`bool`/`option`, 187–190) — i.e. only
  predicate-/option-valued arrows can be annotated non-Gen; all
  others are `A Gen`. The `all_minus` flag (set for built-in
  constants, §7.4) suppresses fresh variables entirely.
- `prod` ⇒ `MPair` pointwise (231).
- **`Type ("set", [T'])` ⇒ `do_type (T' --> bool_T)`** (232) — the
  Isabelle set type is transparently identified with its predicate
  form throughout the calculus. (HOL4: vacuous, §12.1.)
- Other `Type z`: if it could contain alpha (234), consult
  `data_type_mcache`; on miss, insert `MRec z` as placeholder (239),
  fold over the (binarized/boxed) constructors (240–253): per
  constructor, mtypes of the binder types; `all_Ms` accumulates the
  union of alpha-carrying binder mtypes (`new_Ms` filter, 245–246) —
  these become the `MType (s, all_Ms)` arguments (254);
  `constr_mtype_for_binders` (157–158) records the constructor mtype
  `M1 ⇒Gen … ⇒Gen MRec z`. When no `MRec` placeholders remain
  anywhere in the cache, both caches are **repaired** (260–266):
  `repair_mtype` (160–171) resolves `MRec` by cache lookup,
  collapsing cycles (`MRec` hit or already-`seen`) to the opaque
  `MType (s, [])`, and flattens argument mtypes
  (`flatten_mtype`, 120–122: pairs and datatype args are splatted).
  `repair_data_type_mcache` (173–178) / `repair_constr_mcache`
  (180–185) rewrite both caches in place.
- Alpha-free `Type (s, _)` ⇒ opaque `MType (s, [])` (267–268);
  TFrees other than alpha ⇒ `MType (name, [])` (269).

Constructor/selector mtypes: `mtype_for_constr` (295–308) —
cache-backed; `T = alpha_T` special case caches a fresh mtype for the
constructor of a datatype that *is* alpha. `mtype_for_sel` (310–312)
maps the selector to its constructor
(`binarized_and_boxed_constr_for_sel`, hol.ML:1008) and carves the
n-th argument mtype out via `sel_mtype_from_constr_mtype` (282–293):
`MFun (dataM, A a, arg_M)` with `a = Gen` (the
`ground_and_sole_base_constrs` refinement to `Fls` is disabled:
`val ground_and_sole_base_constrs = []`, 272–273, with source FIXME
naming `Nil`/`None`); a discriminator (`sel_no_from_name s = ~1`,
hol.ML:934) gets `bool_M` range.

---

## 3. Constraint language

### 3.1 Two constraint stores (328–333)

```sml
datatype comp_op = Eq | Neq | Leq                              (* :328 *)
type comp = annotation_atom * annotation_atom * comp_op * var list
type assign_clause = assign_literal list       (* disjunction   :331 *)
type constraint_set = comp list * assign_clause list           (* :333 *)
```

A `comp (aa1, aa2, cmp, xs)` is a conditional comparison: it holds
*unless some var in `xs` is `Gen`* (the escape hatch used by the
application rule, §6.3). The annotation order for `Leq` is
`annotation_comp Leq a1 a2 = (a1 = a2 orelse a2 = Gen)` (363–365) —
`Gen` is top, everything else incomparable.

### 3.2 Accumulation primitives

- `add_assign_literal` (348–355): inserts a unit clause, first
  checking direct contradiction against existing unit clauses (same
  var, `=` vs `≠` conflict) — `NONE` ⇒ caller raises `UNSOLVABLE`
  (386–390).
- `add_assign_disjunct` (357–358), `add_assign_clause` (360–361) —
  clause building; `NONE` clause = ⊤ (dropped), `SOME []` = ⊥.
- `do_annotation_atom_comp` (371–384): `A`-vs-`A` evaluated
  immediately via `annotation_comp`; `V`-vs-`A` under `Eq`/`Neq`
  becomes a unit literal via `sign_for_comp_op` (367–369; `Leq` there
  raises `BAD` — Leq var/atom pairs stay comps); everything else is
  inserted as a `comp`. `add_annotation_atom_comp` (386–390) wraps
  with tracing + `UNSOLVABLE`.
- `do_mtype_comp` (392–419): structural descent for `Eq` and `Leq`
  over two mtypes. `Eq` on `MFun` equates annotations and recurses
  co-/contra-free (both components `Eq`, 394–397). `Leq` on `MFun`
  (398–409): only if the domain carries alpha
  (`exists_alpha_sub_mtype M11`); then `aa1 ≤ aa2`, contravariant
  `M21 ≤ M11`, and — depending on `aa2` — covariant `M11 ≤ M21` too
  (for `A` non-Gen unconditionally, for `V x` conditionally with
  `x :: xs`); range always `M12 ≤ M22`. `MType`-vs-`MType` is a no-op
  — "no need to compare them thanks to the cache" (415–416): both
  sides are the same cached object per (name, args), realizing the
  paper's componentwise datatype subtyping (paper:1159–1162) by
  sharing. Mismatched shapes raise `MTYPE`.
  `add_mtypes_equal`/`add_is_sub_mtype` (428–429).

---

## 4. Completeness/concreteness

`do_notin_mtype_fv sn unless M` (431–461) generates the paper's
"α̃ ∉ TV⁺(σ)" (sn = `Plus`, = complete/right-total) and
"α̃ ∉ TV⁻(σ)" (sn = `Minus`, = concrete/right-unique) constraints
(paper Def 6.3 :765–776, Lemma 6.6 :798–800), under an `unless`
disjunct list (escape literals added to every emitted clause):

- `Minus`/`MAlpha` ⇒ ok (432; TV⁻(α) = ∅); `Plus`/`MAlpha` ⇒
  contradiction: with empty `unless` ⇒ `NONE` (433), a single escape
  literal becomes a unit clause (434–435), otherwise the `unless`
  list itself is the clause (436–437).
- `MFun (M1, A a, M2)` (438–443): `Plus` ⇒ recurse `Plus M1` iff
  `a <> Gen`, recurse `Minus M1` always; `Minus` ⇒ recurse `Minus M1`
  iff `a = Gen`, nothing on M1 otherwise; always recurse `sn M2`.
  **The `Minus` case here disagrees with Def 6.3 and with
  `is_concrete_type`** — see §11.3.
- `MFun (M1, V x, M2)` with `Plus` (444–449): `Plus M1` under
  `unless ∪ {x = Gen}`, `Minus M1`, `Plus M2`. With `Minus`
  (450–455): `Plus M1` under `unless ∪ {x = Fls, x = Tru}`,
  `Minus M2`. (Faithful to Def 6.3.)
- `MPair`/`MType` congruent (456–459); `MRec` raises `MTYPE`
  (460–461).

Wrapped by `add_notin_mtype_fv` (463–468; traces "M is
concrete/complete"), exported as `add_mtype_is_concrete` (Minus) /
`add_mtype_is_complete` (Plus) (470–471).

---

## 5. SAT reduction

### 5.1 Encoding (473–527)

Each annotation var x maps to **two propositional variables**
`fst_var x = 2x`, `snd_var x = 2x + 1` (479–480), with
`bool_table` (473–477): `Gen ↦ (false, false)`, `New ↦ (false, true)`,
`Fls ↦ (true, false)`, `Tru ↦ (true, true)` and inverses
(482–483). (The paper's M2 used one variable per annotation,
paper:704–706; four values need two bits.)

Formulas are Isabelle `Prop_Logic.prop_formula` (snapshot
`prop_logic.ML:54–60`: `True | False | BoolVar of int | Not | Or |
And`, smart constructors `SNot/SOr/SAnd` 68–84, list
`exists`/`all` 124/130, `eval` 319ff, definitional CNF `defcnf` 255ff):

- `prop_for_assign (x, a)` (493–497): conjunction of the two
  (possibly negated) bit variables. `prop_for_assign_literal`
  (499–501): `Minus` = negation.
- `prop_for_atom_assign` (503–504), `prop_for_atom_equality`
  (506–510; V-V equality = two bit-equivalences 487–491).
- `prop_for_assign_clause` = big disjunction (512);
  `prop_for_exists_var_assign_literal xs a` (514–515) = ∃x∈xs. x = a.
- `prop_for_comp` (517–527): `Leq` ↦ `atom-equality ∨ aa2 = Gen`;
  `Eq` ↦ Leq both ways; `Neq` ↦ ¬Eq; nonempty `xs` ↦
  `(∃x∈xs. x = Gen) ∨ comp`.

### 5.2 `solve` (553–592)

`solve tac_timeout max_var (comps, clauses)`:

1. Pre-extract the *forced* assignments: all unit clauses
   `[(x, (Plus, a))]` become `asgs` (559–560).
2. Build `prop = Prop_Logic.all (map prop_for_comp comps @ map
   prop_for_assign_clause clauses)` (564–566).
3. **Trivial-valuation shortcut**: evaluate under all-false, then
   all-true (568–571) — all-false is "everything Gen", which
   succeeds for most monotonic formulas without touching a SAT
   solver.
4. Otherwise (573–590): partition `SAT_Solver.get_solvers ()` into
   ML solvers (names in `["dptsat", "cdclite"]`) and the rest.
   **In Isabelle2025-2 "dptsat" no longer exists** — the registered
   solvers are `cdclite` (an in-ML CDCL solver,
   `sat_solver.ML:387–578`, model + proof-trace producing;
   input defcnf'd at :575), `auto`, `minisat[_with_proofs]`,
   `zchaff[_with_proofs]`, `berkmin`, `jerusat` (external, raise
   `NOT_CONFIGURED` when absent; registrations at :578, 605, 802,
   824, 958, 980, 1006, 1032). So `ml_solvers = [cdclite]`,
   `nonml_solvers` nonempty ⇒ the code path is: run **cdclite under
   `ml_solver_timeout` = 0.02 s** (:553–555 — "should correspond
   more or less to the overhead of invoking an external prover");
   on timeout, fall back to `SAT_Solver.invoke_solver "auto"` under
   the full `tac_timeout` (581–585). `auto` tries the registered
   solvers, skipping unconfigured externals (sat_solver.ML:582–605)
   — in a plain installation it lands on cdclite again, now with the
   0.5 s budget.
5. `SATISFIABLE assigns` ⇒ `extract_assigns` (529–537) completes
   `asgs` from the model, defaulting unassigned bits to false
   (⇒ Gen); anything else, or `Timeout.TIMEOUT` inside `solve` ⇒
   `NONE` (589–591).

The returned assignment is used only for the traced context print
(`print_mcontext`, 1138–1142, via `formulas_monotonic` 1158);
**semantically only SAT-vs-not matters**.

---

## 6. Frames

The paper's annotated contexts (Def 6.7, paper:812–820) appear as the
`frame` field of `mcontext` (594–599):

```sml
type mcontext =
  {bound_Ts: typ list, bound_Ms: mtyp list,
   frame: (int * annotation_atom) list,   (* bound-var idx ↦ aa *)
   frees: ((string * typ) * mtyp) list,
   consts: ((string * typ) * mtyp) list}
```

A frame entry `(j, aa)` states how the *current subterm's value*
behaves when bound variable j is assigned a new value (paper:818–820:
"if x_i is new then A_i(t) holds"). Mechanics:

- `push_bound aa T M` / `pop_bound` (618–626; `pop_bound` has a
  source FIXME "needed?" on its List.Empty fallback);
  `set_frame` (628–630).
- `add_comp_frame aa cmp frame` (632): relate a fixed atom to every
  frame entry. Leaves use it: `False`/`None` ⇒ `A Fls ≤ entries`
  (832–834), `True` ⇒ `A Tru ≤` (835), constants/frees ⇒
  `A Gen =` (927, 936 — a closed value never becomes new; the
  paper's deferral of ADD/ANN to leaves, paper:1032–1033).
- `add_bound_frame j frame` (634–640): at an occurrence of bound var
  j, its own entries get `A New ≤ aa`, all others `A Gen =` (VAR
  rule with N, cf. paper Example 6.8).
- `fresh_frame mdata fls tru frame` (642–648): copy a frame with
  fresh annotation vars, except `A Gen` stays and a fixed `A Fls`
  (resp. `A Tru`) entry is replaced by the supplied override
  annotation.
- **Connectives** (`consider_connective`, 750–761 + `do_connect`):
  child frames `frame1 = fresh_frame (SOME Tru) NONE frame`,
  `frame2 = fresh_frame (SOME Fls) NONE frame`; children are
  processed under their frames; then `add_connective_frames`
  (702–705) emits, per bound variable, the ternary relation
  `res_aa = aa1 ⟨conn⟩ aa2` as up-to-7 clauses from quasi-clause
  tables `conj_clauses`/`disj_clauses`/`imp_clauses` (650–675;
  e.g. conj: `aa1 = Tru ∧ aa2 = Tru ⇒ res = Tru`,
  `aa1 = Fls ⇒ res = Fls`, …), compiled by
  `assign_clause_from_quasi_clause` (683–693) which evaluates fixed
  atoms and keeps variable literals. `meta_conj/meta_imp/conj/disj/
  imp_spec` (677–681).
- **Application** (do_term `t1 $ t2`, 979–998):
  1. `kill_unused_in_frame` (707–711): entries for variables not
     free in `t1 $ t2` are forced `A Gen =` (paper's ADD).
  2. `split_frame (is_in_fun = free in t1)` (713–723): partition
     into `frame1a` (fun part) and `frame1b`; while bubbling, every
     fun-side aa gets `aa ≤ each arg-side entry` (legality of the
     SWAPs, paper:1044–1049).
  3. `t1` typed under `frame1a`; `t2` under
     `frame2 = frame1a↦Gen @ frame1b↦fresh` (985–990).
  4. Argument mtype: `add_is_sub_mtype M2 M11` (996 — the SUB rule
     applied at the argument, paper:707–708).
  5. `add_app aa frame1b frame2b` (744–748) encodes 3APP
     (paper:1040–1053): every arg-frame entry gets `A New ≤ aa`
     (∈ {New, Gen}); consecutive arg entries get "unless prev = Gen,
     cur ≠ Gen" (`add_arg_order1`, 731–732, via
     `add_annotation_atom_comp_alt`, 725–729 — a fixed non-Gen atom
     raises UNSOLVABLE) so Gen entries form a prefix; and per
     result/arg pair `add_app1 fun_aa` (734–742): clause
     `arg = New ∨ res = Gen` plus "unless arg = Gen,
     fun_aa ≤ res" — the function arrow's annotation is transferred
     to the result frame exactly on the non-Gen (z-part) suffix.

---

## 7. `consider_term` (763–1005)

`consider_term mdata : term -> (mcontext * constraint_set) ->
mtyp * (mcontext * constraint_set)`. Complete dispatch of
`do_term` (825–999); every case listed:

### 7.1 Leaves and logical constants

- `False` ⇒ `bool_M`, frame `Fls ≤` (832); `None` likewise with its
  type's mtype (833–834); `True` ⇒ frame `Tru ≤` (835).
- `(=) $ Bound 0 $ t2` symmetry hack (836–839): flip to
  `t0 $ t2 $ Bound 0` (or `True` if `t2 = Bound 0`) — "to exploit
  symmetry of equality when typing insert".
- `Const x` (840–927): consts already in Γ reuse their mtype
  (841–842); alpha-free types get a plain fresh mtype (843–845);
  otherwise by name:
  - `Pure.all`, `All` ⇒ `do_all` (847, 849; 771–779):
    `(abs_M ⇒^{V x} body_M) ⇒^{Gen} body_M` plus
    `add_mtype_is_complete [(x, (Plus, Tru))] abs_M` — the domain
    must be complete *unless* the binder's annotation is `Tru`
    (the paper's ALL⁺ vs ALL⁺T rules, cf. Example 6.22).
  - `Pure.eq`, `HOL.eq` ⇒ `do_equals` (848, 858; 780–788):
    `M ⇒^{Gen} M ⇒^{V x} bool` with `add_mtype_is_concrete [] M`
    and `A Fls ≤ V x` (second arrow may be annotated Fls: equality
    with a fixed lhs is false on new elements — the paper's
    principal type for equality, paper:711–715).
  - `Ex` (850–857): rewritten to
    `λP. ¬ ((λx. False) = P)` (an Abs wrapping
    `Not $ (eq $ (λ_. False) $ Bound 0)`) and re-dispatched — the
    emptiness-test encoding; inherits equality's concreteness
    constraint.
  - `The`, `Eps` ⇒ trace + `raise UNSOLVABLE` (859–862) — definite/
    indefinite choice over alpha-carrying types defeats the calculus.
  - `If` ⇒ `bool ⇒^{Gen} (robust set op)` (863–865), where
    `do_robust_set_operation` (789–797) types
    `M1 ⇒^{Gen} M2 ⇒^{Gen} M3` with `M1 ≤ M3`, `M2 ≤ M3` (min-rep
    style merge of branches).
  - `Pair` (866; 812–816): `a_M ⇒Gen b_M ⇒Gen MPair`; `fst`/`snd`
    (867–868; 817–821).
  - `Id` (869–870): `mtype_for (elem_type T) ⇒Gen bool`
    (`elem_type`, hol.ML:528–529, set element type).
  - `converse` (871–879): fresh x; `(ab-set)^x ⇒Gen (ba-set)^x` with
    `V x ≠ New` — set mtypes built by
    `mtype_for_set x T = MFun (mtype_for (pseudo_domain_type T),
    V x, bool_M)` (770; `pseudo_domain_type`, hol.ML:531–532,
    handles both `fun` and `set`).
  - `trancl` ⇒ `do_fragile_set_operation` (880; 799–811): the whole
    constant type is retyped with `custom_mtype_for` — every
    occurrence of the set type `set_T` shares one `set_M`
    (which must be concrete, `add_mtype_is_concrete [] set_M`), all
    other arrows `Gen`; the `set` type again rerouted through
    `T' --> bool` (806–807).
  - `relcomp` (881–890): fresh x shared across all three set types,
    `V x ≠ New` (the paper's composition example, paper:724–729).
  - `finite` (891–895): `(M1 ⇒^{a} bool) ⇒Gen bool` with
    `a = Fls` if the element mtype carries alpha else `Gen` —
    finiteness of an alpha-set is monotonic only against
    false-extended sets.
  - `prod` (set product, 896–906): fresh shared x, `V x ≠ New`.
  - fallthrough `_ =>` (907–926): `safe_The` (908–912):
    `a_set_M ⇒Gen (domain of a_set_M)`;
    `ord_class.less_eq` on `is_set_like_type` domains (913–915;
    hol.ML:487–491 — `set` or function-to-bool) ⇒ fragile set op
    (⊆); selectors (`is_sel s`) ⇒ `mtype_for_sel` (916–917);
    constructors ⇒ `mtype_for_constr` (918–919); **built-in
    constants ⇒ `fresh_mtype_for_type mdata true T`** (920–921 —
    `all_minus = true`: all arrows Gen; the built-in tables are
    hol.ML:361–398 + 1360–1375 and include `Set.member`, `Collect`,
    arithmetic, etc.); any other constant ⇒ fresh mtype recorded in
    `consts` Γ (922–926).
  - Every `Const`/`Free` result additionally forces its frame
    entries to `Gen` (927, 936).
- `Free x` (928–936): Γ-lookup or fresh mtype recorded in `frees`.
- `Var _` ⇒ `UNSOLVABLE` (937). `Bound j` (938–940): mtype from
  `bound_Ms`, frame via `add_bound_frame`.

### 7.2 Abstractions (941–973)

- `fin_fun_body` recognition (942–951, §7.6): on success the
  **rewritten** body is typed under `push_bound (V x)`, the result is
  `MFun (M, V x, M')` with `A Fls ≤ V x`.
- Eta-reduction hacks (954–965): `t1' $ Bound 0` with `t1'`
  Bound-0-free and "enough eta-expanded"
  (`is_enough_eta_expanded`, 765–768: built-in arity satisfied) ⇒
  type `t1'` instead; `(=) $ Bound 0 $ t13` (Bound-0-free t13) ⇒
  type the partial application `(=) $ t13`.
- General Abs (967–973): fresh x, `push_bound (V x)`, result
  `MFun (M, V x, M')` — the λ arrow gets a *variable* annotation,
  decided by the constraints its body induces via the frame
  machinery (this is M3's improvement over M2's LAM-always-G,
  paper:720–736).

### 7.3 Connectives inside terms (974–978)

`Not` ⇒ `imp_spec` with `False` (974); `conj`/`disj`/`implies` ⇒
`do_connect` (975–977; 822–824) = `consider_connective` (§6) on the
two subterms; `Let` β-reduces (978).

### 7.4 Applications

§6 covers 979–998; result mtype = range of `dest_MFun M1`, with
`M2 ≤ M11`.

### 7.5 Traces

Entry/exit judgment tracing at 828–831, 1000–1004
(`string_for_mcontext`, 610–613).

### 7.6 The `fin_fun` residue

`fin_fun_body dom_T ran_T body` (192–206) recognizes bodies of shape
`False`, `None`, or `If (Bound 0 = t) y else <fin_fun_body>` (with
`t` Bound-0-free) — i.e. finite maps written as
right-nested conditionals — and rewrites each guard to
`If (is_unknown t) unknown (If (Bound 0 = t) y else …)` using the
Nitpick.thy constants `is_unknown`/`unknown` (204–205). The rewritten
term is what gets constraint-checked (942–947). Together with
`is_fin_fun_supported_type` gating in `fresh_mfun_for_fun_type`
(215–219) this is all that remains of function-type finitization:
it lets such λs be annotated `Fls` (951) instead of `Gen`, improving
calculus precision — nothing else. A `(* FIXME: make sure
well-annotated *)` sits at 208; `(* TODO: clean this up *)` at 192.

---

## 8. Formula-level traversal

### 8.1 `consider_general_formula` (1027–1088)

Sign-directed (`sn : sign`; `Plus` = occurs positively = must stay
true when the scope grows). Dispatch (1058–1081):

- `Pure.all`/`All` with Abs ⇒ `do_quantifier` (1034–1046): push
  bound with fresh `V x`; **side condition**
  `(sn = Minus) = (quant_s = Ex)` — i.e. ∀ at Plus or ∃ at Minus —
  adds `add_mtype_is_complete [(x, (Plus, ann))] abs_M` where
  `ann = Tru` for ∀, `Fls` for ∃ (1038–1042): quantification over an
  incomplete alpha-carrying type is only monotonic if the binder is
  Tru-/Fls-annotated (bounded quantification).
- `Ex` with Abs (1065–1072): at Plus, like a quantifier (no side
  condition); at Minus, rewritten (`(* FIXME: Needed? *)`) to
  `¬ (t1 = (λ_. False))` and sent to `do_term`.
- `Pure.eq`/`HOL.eq` (1061, 1073, 1050–1053): at Plus ⇒ the whole
  equation goes to `do_term` (equality-constant path with its
  concreteness constraint); at Minus ⇒
  `consider_general_equals mdata false` (1012–1025): type both
  sides, `add_mtypes_equal` — **no concreteness constraint**
  (negative equality is false-preserving without it).
- `Trueprop` transparent (1062); `Let` β-reduces (1074);
  `Pure.conjunction`/`Pure.imp`/`Not`/`conj`/`disj`/`implies` ⇒
  `do_connect` with sign flip on the antecedent (`neg1`,
  1047–1049, 1075–1080).
- Anything else ⇒ `do_term` (1081) — the formula is treated as a
  boolean term.

### 8.2 Axioms (1090–1133)

- `is_harmless_axiom` (1096–1100): all non-built-in constants are
  (by `original_name`) among `harmless_consts = [less, less_eq]`
  (1092–1093), or some constant is in `bounteous_consts = [bisim]`
  (1094). Harmless axioms are skipped entirely (with a comment that
  this is "somewhat too aggressive" for peculiar user axioms,
  1090–1091).
- `consider_nondefinitional_axiom` = `consider_general_formula Plus`
  (1102–1104).
- `consider_definitional_axiom` (1106–1133): only for
  `is_constr_pattern_formula` (hol.ML:1492–1505) — else treated as
  nondefinitional. Walks Pure.all/All (binders pushed with **`A Gen`**,
  1116–1118), Trueprop, `⟹`/`-->` (antecedent via `do_term`,
  1119), `∧`, and equations via
  `consider_general_equals mdata true` (1124, 1128): after equating
  both sides' mtypes, `def = true` additionally strips the lhs head
  and applies `force_gen_funs (length args) head_M` (1007–1010,
  1018–1024): the defined constant's first n arrows are forced
  `A Gen` — the paper's treatment of (terminating) definitions
  (§7.1, Lemma 7.3: `F : (σ →G τ) →G τ` justifies the fixpoint).
  Unrecognized shapes raise `TERM` (1131–1132).

---

## 9. Finitization

### 9.1 Option and verdict surface

- `finitize` option: per-type `bool option` alist, default row
  `smart` (`nitpick_commands.ML:42`, negative alias
  `dont_finitize` :75, polymorphic-type reader :229).
- `sound_finitizes = none_true finitizes` (nitpick.ML:336;
  `none_true` = no `SOME true` entry, nitpick.ML:183) — **only
  user-forced finitization degrades the verdict**; smart
  (calculus-inferred) finitization keeps `genuine`:
  `genuine_means_genuine = got_all_user_axioms ∧ none_true wfs ∧
  sound_finitizes ∧ total_consts ≠ SOME true ∧ codatatypes_ok`
  (nitpick.ML:628–631); "Try again with finitize smart/false" hint
  at 661–662.

### 9.2 Computing `finitizable_dataTs` (nitpick.ML:374–412)

```sml
fun is_deep_data_type_finitizable T =            (* :374–375 *)
  triple_lookup … finitizes T = SOME (SOME true)  (* user-forced only *)
fun is_shallow_data_type_finitizable (T as Type (fun_box, _)) =
    is_type_kind_of_monotonic T                  (* :376–377 *)
  | is_shallow_data_type_finitizable T =
    case triple_lookup … finitizes T of
      SOME (SOME b) => b
    | _ => is_type_kind_of_monotonic T           (* :378–381 *)
fun is_data_type_deep T =                        (* :382–384 *)
  T = unit ∨ T = nat ∨ is_word_type T ∨
  T ∈ selector domains (sel_names)
```

`(deep_dataTs, shallow_dataTs)` partitions the datatypes in `all_Ts`
by `is_data_type_deep` (405–407); then (408–412):

```sml
finitizable_dataTs =
  (deep_dataTs    \ finite) ∩ user-forced
@ (shallow_dataTs \ finite) ∩ (user option orelse calculus)
```

So: **already-finite types are never listed; deep datatypes (those
destructed by selectors, plus unit/nat/word) are finitizable only by
explicit user request; infinite shallow datatypes are finitized when
the mono calculus proves the formulas monotonic in them** (under
`finitize = smart`). Verbose message: "Nitpick can use a more precise
finite encoding" (413–418).

### 9.3 What finitization *does* (the `facto` mechanism)

`finitizable_dataTs` is passed to `all_scopes` (nitpick.ML:886–889)
and threads into `has_exact_card hol_ctxt facto finitizable_dataTs
card_assigns T` (scope.ML:438–443): with `facto = true`,
`bounded_exact_card_of_type` (hol.ML:1059–1104) short-circuits a
member of `finitizable_dataTs` to its **assigned cardinality treated
as exact** (`raise SAME ()` at 1065–1066 → the
`AList.lookup assigns` default at 1101–1102). This decides the second
component of each `data_type_spec`'s `complete`/`concrete` bool pair
(scope.ML:456–464, selected by `fun_from_pair … facto`,
scope.ML:118/127; [m3-scope-rep-nut §1.2]).

`facto = true` consumers (all verified by grep over all files):

- `best_set_rep_for_type` (rep.ML:277–279): exact types get non-opt
  (total, two-valued) reps;
- positive equality trust (`is_concrete_type data_types true`,
  nut.ML:929–938): equality over a finitized datatype is translated
  exactly instead of `Cst (False, Formula Pos)` in sound problems;
- quantifier completeness guard omission
  (`is_complete_type data_types true`, nut.ML:983–996): ∀/∃ over the
  finitized datatype is translated exactly, no `Unrep` disjunct;
- `effective_total_consts` default (nitpick.ML:465–468:
  `forall (is_exact_type data_types true) all_Ts`).

`facto = false` consumers: model display only (model.ML:406, 435,
466) — reconstruction still marks the type as incomplete (`…`
fragments), so a finitized model is *displayed* honestly while being
*trusted* as genuine.

**In short: in Isabelle2025-2, "finitization" = "treat the assigned
card of an infinite (but monotonic or user-forced) datatype as if the
type were finite, in reps/equality/quantifiers/totality" — a pure
translation-mode switch. There is no `'a ⇒ 'b ↦ fin_fun` rewriting
anywhere** (§1.1). Soundness of the genuine verdict under smart
finitization rests on the mono calculus being correct (the one place
where mono affects more than completeness — see Q7 in §14).

---

## 10. Scope-layer consumption

### 10.1 Isabelle (recap, verified)

`(mono_Ts, nonmono_Ts)` → `all_scopes` (nitpick.ML:886–889) →
`blocks_for_types` (scope.ML:275–282): **all monotonic types fuse
into one block** (their card rows share a column index); each
nonmonotonic type is its own Cartesian factor. That is the entire
scope-side effect of mono ([m3-scope-rep-nut §2.2, §3]). The
"Skipping N scopes. (Consider using mono or merge_type_vars …)"
warning is nitpick.ML:890–894.

### 10.2 M3 state in HolRefute and the M4 drop-in audit

- The stub sits exactly where PLAN_M3 §2 M3-D4 says:
  `Refute_ModelFinder_Scope.sml:576–602` —
  `is_type_fundamentally_monotonic` (576–578, TypeBase recognizers),
  `is_type_actually_monotonic _ = false` (580–582, with the
  nitpick.ML:363 citation comment), and the seam
  `is_type_monotonic_with`/`mono_partition_with` (588–602)
  parameterized over the `actually_monotonic` function. Driver:
  `Refute_ModelFinder.sml:261–267` computes `unique_scope` and
  `MFS.mono_partition (#mono mf) all_types`, with `nondef_ts`/
  `def_ts` in scope (250–251) — **the calculus drop-in is confirmed
  purely additive**: M4 supplies
  `fn ty => timeout … (Mono.formulas_monotonic context ty
  (nondef_ts, def_ts)) handle … => false` through
  `mono_partition_with`; nothing existing changes.
- Config is ready: `mf.mono` (Refute_Core.sml:74, default
  `[(NONE, NONE)]` :155), `mf.tac_timeout : real = 0.5` (:95, :176 —
  "reserved, no consumer until M4"), `mf.finitize` present but
  raising on non-default (:103, :184, :520–521). `mf_context`
  already carries `tac_timeout : Time.time`
  (Refute_ModelFinder_HOL.sml:227, 240, populated at 1772).
- **Finitization is *not* the same kind of drop-in.** The facto pair
  *structure* was kept (M3 minor decision 27:
  `complete`/`concrete : bool * bool` via `MFU.pair_from_fun`,
  Scope.sml:466–476), so no type changes; but the M3 port hard-wired
  the empty list: `has_exact_card` passes `[]` to
  `bounded_exact_card_of_type` (Scope.sml:448–453) and takes no
  finitizable argument; `all_scopes` (Scope.sml:549–568) does not
  accept `finitizable_dataTs`; `is_complete`/`is_concrete` ignore
  their `facto` parameter (466–476). M4 must add a
  `finitizable_dataTs` parameter through
  `all_scopes → scope_from_descriptor →
  data_type_spec_from_scope_descriptor → has_exact_card` and make
  the two closures depend on `facto`. Additionally
  `genuine_means_genuine` (Refute_ModelFinder_Model.sml:603–607)
  currently has no `sound_finitizes` conjunct and
  `authenticity_reasons` (Refute_ModelFinder.sml:135–136 area) no
  finitize hint — both must be added when `finitize` unlocks.
  All are small signature extensions, not reverts; M3's shapes were
  chosen for this.

---

## 11. Paper ↔ code mapping

### 11.1 Which calculus is implemented

The code implements **M3 only** (annotations `Gen/New/Fls/Tru` =
G/N/F/T, paper Def 6.1 :738–744; extension semantics Def 6.2
:752–761; contexts Def 6.7 :812–820). The M1/M2 implementations the
paper's evaluation compares (paper:1188–1201) no longer exist in the
source. Correspondences:

| Paper | Code |
|---|---|
| annotated types, TV⁺/TV⁻ (Def 6.3 :765–776) | `mtyp`, `do_notin_mtype_fv` (§4) |
| well-annotatedness WA (Def 6.4 :780–784) | not enforced (FIXME at mono.ML:208) |
| contexts with per-var annotations (Def 6.7) | `frame` (§6) |
| VAR with N, others G | `add_bound_frame` (634–640) |
| ADD/ANN deferred to leaves (paper:1032–1033) | `add_comp_frame (A Gen) Eq` at leaves (927, 936), `kill_unused_in_frame` (707–711) |
| 3APP + SWAP constraint scheme (paper:1040–1053) | `split_frame`/`add_arg_order1`/`add_app1`/`add_app` (713–748) |
| logical-rule sign discipline, ALL⁺T/EX⁺F | `consider_general_formula` side condition (1038–1042); `do_all`'s `(x, (Plus, Tru))` escape (771–779) |
| equality principal type `α →G α →A o ⟨α̃ ∉ TV⁻(α)⟩` (paper:711–715) | `do_equals` (780–788): concrete M + `Fls ≤ V x` |
| constant definitions, Lemma 7.3 (`F : (σ→G τ)→G τ`) | `consider_definitional_axiom` + `force_gen_funs` (1007–1010, 1106–1133) |
| datatype extension/subtyping (§7.2, :1147–1162) | datatype mcache + `constr_mtype_for_binders`; componentwise ≤ realized by cache sharing (415–416) |
| SAT encoding, one var per annotation (M2, :704–706) | two bool vars per annotation var (473–483) — M3 needs 4 values |
| M3 SAT occasionally hit a 1 s limit (:1221–1222) | `ml_solver_timeout` 0.02 s + `tac_timeout` 0.5 s two-stage (§5.2) |

### 11.2 In code but not in the paper

- The `fin_fun_body`/`is_fin_fun_supported_type` machinery (§7.6),
  including `option`-typed fin-funs and the `unknown`/`is_unknown`
  guard rewriting.
- The harmless/bounteous axiom filter (1090–1104).
- The `Ex`-as-inequality encodings (850–857, 1065–1072).
- The eta-reduction hacks (954–965) and the equality symmetry hack
  (836–839).
- Hand-written mtypes for `If`, `Id`, `converse`, `trancl`,
  `relcomp`, `finite`, set `prod`, `safe_The`, `less_eq`-on-sets,
  selectors (§7.1) — the paper's "compatible constant context Γc"
  instantiated concretely.
- The trivial all-false/all-true valuation shortcut (568–571).

### 11.3 Suspected upstream deviation from the paper

`do_notin_mtype_fv sn unless (MFun (M1, A a, M2))` (438–443), the
`Minus` (concreteness) case: for `a = Gen` it recurses **`Minus` on
the domain** and for `a = New` it adds **no domain constraint**,
whereas Def 6.3 (TV⁻(σ →A τ) = TV⁻(τ) ∪ TV⁺(σ) for A ∈ {G, N})
requires **`Plus` on the domain** in both cases — which is exactly
what the code's own `V`-annotation case does (450–455: `Plus M1`
unless x ∈ {Fls, Tru}) and what `is_concrete_type` implements at the
scope layer (scope.ML:120–121: fun type concrete iff domain
*complete* and range concrete). The `A`-atom and `V`-var cases are
therefore mutually inconsistent; the paper and scope.ML side with the
`V` case. Since fixed non-Gen/Fls/Tru domain annotations mostly arise
on hand-written constant mtypes, the practical exposure is narrow,
but a wrong "concrete" claim feeds `do_equals` and hence, through a
mistaken SAT-solution, a wrong monotonicity verdict — which matters
for finitization soundness (§9.3, Q7). Port decision in §14 Q6.

---

## 12. Isabelle-vs-HOL4 deltas

### 12.1 The `set` type

Isabelle's distinct `'a set` appears in mono.ML at exactly four
sites, all rerouting to the predicate form: `fresh_mtype_for_type`
(232), `do_fragile_set_operation`'s `custom_mtype_for` (806–807),
`pseudo_domain_type` (770 via hol.ML:531–532), `elem_type` (870, 893
via hol.ML:528–529). **In HOL4 all four collapse** (sets *are*
`'a -> bool`); `pseudo_domain_type`/`elem_type` become
`dom` of `dest_fun_ty`. Two consequences worth exploiting:

- Isabelle's `x ∈ A` survives preprocessing as
  `Set.member $ x $ A` (only `x ∈ Collect P` β-reduces,
  preproc.ML:279–285); mono treats `Set.member` as a **built-in
  constant with all-Gen arrows** (920–921; member is in
  `built_in_consts`, hol.ML:361–398) — i.e. the F-annotation of `A`
  is exploited through the frame/APP machinery around the
  application, not through member's own mtype. In HOL4, after M3
  preprocessing membership is either `bool$IN x A` (kept built-in at
  the nut layer, M3 minor decision 26) or already the β-reduced
  application `A x`. Treating `IN x A` as the application `A x` in
  the mono port (mirroring nut.ML:520's `do_apply`) is simpler and
  at least as precise as Isabelle's built-in treatment.
- The set-typed constant cases (`Id`/`converse`/`trancl`/`relcomp`/
  set-`prod`) key on Isabelle constants whose HOL4 counterparts
  (`relationTheory` `inv`, `TC`, `O`, …) are *curried*
  `'a -> 'a -> bool` relations, not `('a × 'a) set`, and in the M3
  port they are ordinary constants that preprocessing **unfolds**
  (decision 26). If they stay unfolded, mono sees their
  (impredicative, e.g. `TC`) definitions and will typically fail on
  them via the nondefinitional path — costing precision only. See
  §14 Q4.
- `less_eq`-on-sets (913–915) ↦ `pred_set$SUBSET`;
  `finite` (891–895) ↦ `pred_set$FINITE` (type
  `('a -> bool) -> bool`; `elem_type ∘ domain_type` becomes just
  `domain ∘ domain`).

### 12.2 Type classes / sorts

mono.ML itself is sort-free: no `Sign.of_sort`, no class constraint
anywhere in the file (the only class artifact is the constant *name*
`ord_class.less_eq`, 913, and the harmless-axiom names, 1092–1093).
Nothing to drop beyond respelling constants. The caller-side class
machinery was already deleted in M3 ([m3-nitpick-hol], PLAN §3.5).

### 12.3 `merge_type_vars`

nitpick.ML:256–265: when the option (default `false`,
commands.ML:50) is set, `merged_type_var_table_for_terms` merges all
TFrees *of the same sort* into one variable (picking the
alphabetically smallest name) before preprocessing;
`merge_tfrees` rewrites conjecture/assumptions/evals/needs. It is a
**scope-reduction device orthogonal to mono** (fewer distinct
tyvars ⇒ fewer blocks); mono neither needs nor references it — it
runs after the merge and sees whatever TFrees remain. M3 dropped it
(PLAN_M3 §6 "Dropped entirely"); it becomes relevant again only if
M4 adopts native tyvar handling (Q1) — in HOL4 all tyvars are
sort-less, so the analog is simply "merge all goal tyvars into one",
gated by the same option name.

### 12.4 SAT infrastructure

`Prop_Logic` (`prop_logic.ML`, 402 lines) and `SAT_Solver`
(`sat_solver.ML`, 1033 lines) are Isabelle-generic (HOL/Tools), not
Nitpick files; both now snapshotted. The port needs from them:
`prop_formula` + `SNot/SOr/SAnd/exists/all` (prop_logic.ML:54–130),
`eval` (:319), `is_cnf`/`defcnf` (:243–316), and one solver — the
realistic choice is porting **cdclite** (sat_solver.ML:387–578,
self-contained CDCL over int clauses with its own defcnf call at
:575; models as `int -> bool option`). HOL4 has **no in-process SML
SAT solver**: HolSat drives an external minisat binary via DIMACS
files (PLAN §2.4), which would add per-call process overhead and a
build dependency to every mono query. Options in §14 Q2.

### 12.5 HOL4-side candidate types (important structural delta)

HOL4's Refute front end **monomorphizes type variables over the
finite enum types rf1..rfk before the MF backend runs**
(`Refute_Core.sml:809–818` — `clamped_finite_type_size` caps k at 6,
default `finite_type_size = 3` :143; PLAN §3.1 step 2; PLAN_M3 §11).
Consequently, at the MF backend there are **no TFrees**, and every
rf-instance type is an enum datatype — fundamentally monotonic *and*
finite. Under the current architecture the calculus therefore has
**no scope-fusion work left** (nonmono candidates would be only
quotients/raw typedefs, both unsupported/deferred); its live payload
in HOL4 is **finitization of infinite shallow datatypes**
(`num`-free goals over `'a list` instances, etc. — §9.2) — unless M4
also changes MF to consume polymorphic goals natively (§14 Q1, the
biggest open decision).

### 12.6 Misc facility mapping

- `Unsynchronized.ref` ↦ plain `ref`; `Timeout.apply` ↦
  `portableML/poly/concurrent` `Timeout.apply` (already used by MF);
  `seconds 0.02` ↦ `Time.fromReal 0.02`.
- `trace : bool ref` + `tracing` ↦ the existing HolRefute trace
  discipline (`Feedback.register_trace`).
- `AList.lookup/update (op =)` ↦ `Lib.assoc1`-style helpers already
  ported in `Refute_ModelFinder_Util`.
- `Term.add_free_names`, `loose_bvar1`, `incr_boundvars`,
  `fastype_of1`, `strip_comb`, `betapply` — all have M3-verified
  counterparts in the nut/preproc ports (de Bruijn handling: the
  HOL4 port works on `term` with bound-variable stacks like
  `nut_from_term`; `loose_bvar1 (t, 0)` ↦ "does the bound var occur
  free", `incr_boundvars ~1` ↦ substitution — same technique as
  nut.ML's port).
- `\<^map>3`/`fold`/`|>>`/`||>` combinators ↦ existing Util ports.
- `Syntax.string_of_term/typ` in traces ↦ `term_to_string`.

---

## 13. Porting inventory

Target: `Refute_ModelFinder_Mono.sml` (PLAN §3 file map), loaded
between HOL and Scope (matching Isabelle's dependency order:
mono.ML opens only Nitpick_Util + Nitpick_HOL, mono.ML:20–21), plus a
small propositional-SAT module (say `Refute_PropSat.sml`) if Q2
resolves to the in-process port. Function-by-function map (mono.ML
lines):

| Isabelle | Lines | Port notes |
|---|---|---|
| `sign/annotation/annotation_atom/mtyp/mdata`, exns, printers | 23–118 | mechanical; printers ASCII-fallback like M3 markers |
| `flatten_mtype`, `initial_mdata`, alpha predicates | 120–155 | `is_fp_iterator_type` dead until unrolling lands (keep, cite) |
| datatype/constr/sel mtypes + mcache repair | 157–312 | constructors via `MFH.data_type_constrs`; selector names via `Refute_ModelFinder_Names` (`sel_no_from_name`, `constr_name_for_sel_like` analogs exist per M3-D5); `ground_and_sole_base_constrs = []` + FIXME kept |
| resolve/comp/clause layer | 314–429 | mechanical |
| `do_notin_mtype_fv` + wrappers | 431–471 | §11.3 decision (Q6) |
| SAT encoding + `solve` | 473–592 | §5; solver per Q2; keep trivial-valuation shortcut and forced-literal extraction |
| mcontext/frames/connectives/app | 594–761 | mechanical; `@{map 3}` ↦ zip3 fold |
| `consider_term` | 763–1005 | constant table respelled (§12.1); `The`/`Eps` ↦ `min$@` and `safe_The` handling consistent with M3 descr table; `Var` case unreachable (front end); numerals: HOL4 `NUMERAL`-terms are built-in constants per M3 decision 24 ⇒ they take the built-in all-Gen path — verify `arity_of_built_in_const` analog covers them |
| `force_gen_funs`, `consider_general_equals` | 1007–1025 | mechanical |
| `consider_general_formula` | 1027–1088 | HOL4 has no Pure layer: meta/object cases collapse (one ∀, one ⟹, one ∧, one =) |
| harmless axioms | 1090–1104 | respell: `harmless_consts` ↦ arithmetic `<`/`≤` analogs by `original_name`; `bounteous_consts = [bisim]` — dead until M4 codata, keep |
| `consider_definitional_axiom` | 1106–1133 | gate on the M3 `is_constr_pattern_formula` port |
| `formulas_monotonic` | 1144–1164 | wrap `MTYPE`/`BAD` per Q5 |

Caller-side work (all in existing files):

1. `Refute_ModelFinder_Scope`: replace the stub via
   `mono_partition_with` (§10.2) — no other change.
2. `Refute_ModelFinder`: build the `actually_monotonic` closure with
   `Timeout.apply (Time.fromReal (#tac_timeout mf))` and
   `handle Timeout => false`; add `is_type_kind_of_monotonic`,
   deep/shallow split (`is_data_type_deep` needs `sel_names`,
   already computed at :258–259), `finitizable_dataTs`, verbose
   messages.
3. Finitization plumbing per §10.2 (all_scopes signature,
   facto-sensitive `is_complete`/`is_concrete`,
   `sound_finitizes` conjunct + hint, unlock `mf.finitize`).
4. Selftests: unit tests on the calculus itself (monotonic:
   `REVERSE xs = xs`-class; nonmonotonic: `∃x y. x ≠ y`-class,
   the paper's §3 examples; the SAT reduction on fixed constraint
   sets), finitization end-to-end (shallow `'a list` instance goal
   gets exact quantifiers), timeout degradation, and a pin that the
   M3 corpus verdicts are unchanged.

---

## 14. Open questions / owner-decision candidates

1. **Does M4 give the MF backend native type variables?** (§12.5)
   Under the current front end, tyvars are rf-instantiated (cards
   fixed ≤ 6, one full pipeline run per instance,
   Refute_Core.sml:809–818), so the calculus's scope-fusion payoff —
   its entire raison d'être in Isabelle — is structurally absent;
   only finitization remains. Options:
   (a) *Port for finitization only*: smallest M4; mono block fusion
   stays vacuously correct; accept rf-instantiation costs.
   (b) *Native tyvars for MF*: MF consumes the pre-monomorphization
   goal; TFrees become ground types with card rows (Isabelle
   parity); mono decides their block membership; model display uses
   the M3-D5 fake-atom markers; such counterexamples are never
   EVAL-certifiable ⇒ Genuine-with-`cert = NONE` via the verdict
   formula (legitimate per M3 §3.8). Restores the 5×-per-type
   speedups the paper measured (paper:1213–1222) and lifts the
   rf card-6 cap.
   (c) (b) plus `merge_type_vars` (§12.3).
   Recommendation: (b) — the calculus is not worth porting for
   finitization alone, and (b) is Isabelle's actual architecture;
   (c) is a cheap follow-on once (b) exists. Evidence: §12.5,
   [m3-scope-rep-nut §3.3] blowup table.
2. **SAT solver for `solve`.** Options:
   (a) *Port Prop_Logic subset + cdclite* (~350 lines total,
   self-contained, in-process, matches Isabelle's effective default
   since dptsat is gone and external solvers are rarely configured);
   (b) *HolSat external minisat via DIMACS*: per-query process +
   temp files, adds a binary dependency to a 0.5 s-budget inner
   loop — poor fit;
   (c) *naive DPLL*: smallest, but the paper records M3 SAT
   instances hitting a 1 s limit (paper:1221–1222), so a
   unit-propagating CDCL is not over-engineering.
   Recommendation: (a). Sub-decision: license/provenance note for
   the cdclite port (Isabelle is BSD-licensed; same practice as the
   rest of the 1:1 ports).
3. **Timeout structure.** Isabelle: whole-call `tac_timeout`
   (0.5 s) wrapping generation + solve, plus the two-stage
   0.02 s-then-auto solver fallback (§5.2), which with only one
   in-process solver degenerates to "same solver, longer budget".
   Options: (a) replicate both stages literally; (b) single solver
   call under the remaining `tac_timeout` budget (deviation, cited —
   observable behavior identical when no external solvers exist,
   which is always in the port). Recommendation: (b), keeping
   `ml_solver_timeout` out of the port; keep `tac_timeout` default
   0.5 and per-call `Timeout.apply` + `handle ⇒ false` exactly
   (nitpick.ML:360–363).
4. **Hand-written mtypes for HOL4 set/relation constants** (§12.1).
   Options: (a) minimal parity: `FINITE`, `SUBSET` (fragile), `IN`
   as application, `If`, pairs, selectors/constructors, equality/
   quantifiers — relation constants stay unfolded (mono precision
   loss on relational goals, completeness-only); (b) additionally
   give `relation$TC`/`inv`/`O`/`Id` built-in mtypes adapted to
   curried form (mirroring converse/relcomp/Id cases 869–890) —
   but only sensible for constants the nut layer also keeps
   built-in, else mono and translation disagree about unfolding.
   Recommendation: (a) for the M4 PR, (b) as a follow-up keyed to
   decision 26's M4 note (`Closure` reachable for `TC`).
5. **`MTYPE`/`BAD` escape.** Upstream lets internal mtype errors
   propagate as `BAD` out of `formulas_monotonic` (1162–1164),
   crashing the invocation. Options: (a) faithful re-raise;
   (b) catch in the HOL4 `is_type_actually_monotonic` wrapper,
   report via trace, return false. Recommendation: (b) — mono must
   never take down a refutation run; deviation cited in code.
6. **The `do_notin_mtype_fv` A-atom concreteness deviation**
   (§11.3). Options: (a) port bug-for-bug with a comment citing this
   report (project precedent: M3 minor decision 27's FIXME policy);
   (b) fix to match Def 6.3 / the file's own V-case (strictly more
   constraints ⇒ can only flip verdicts from monotonic to
   nonmonotonic ⇒ sound direction). Recommendation: (b) with the
   comment explaining the divergence from upstream — because of Q7
   this site is on the *soundness*-relevant path, and the fix is
   conservative; add a regression test locking the fixed behavior.
   (If the owner prefers strict upstream fidelity, (a) is safe for
   scope fusion but weakens the finitization trust argument.)
7. **Trusting the calculus for genuine verdicts under smart
   finitization.** Isabelle keeps `sound_finitizes = true` for
   calculus-inferred finitization (§9.1) — i.e. the genuine verdict
   *does* rest on mono correctness there, unlike scope fusion
   ([m3-scope-rep-nut §3.2]'s "mono never enters the genuineness
   formula" holds only for the block mechanism). Options:
   (a) Isabelle parity (genuine; certification still upgrades/
   confirms executable goals — HOL4's cert layer is an independent
   safety net Isabelle lacks); (b) more conservative: treat
   calculus-finitized models as `QuasiGenuine ["finitized <T>"]`
   when not certified. Recommendation: (a) for parity, given
   (i) the differential/soundness corpora, (ii) certification, and
   (iii) Q6(b) closing the known constraint bug; revisit if the
   corpus ever shows a finitization-induced false genuine.
8. **`finitize` defaults and deep types.** Keep Isabelle's surface:
   default `smart` = calculus-gated for infinite shallow datatypes
   only; deep datatypes finitizable only by explicit
   `finitize <T> := true` (which flips the verdict to quasi-genuine
   via `sound_finitizes`). One HOL4 wrinkle: `num` is
   `is_data_type_deep` upstream (nitpick.ML:383 lists `nat`) — the
   port must classify `num` deep as well so smart finitization never
   touches the tabulated-arithmetic type. No alternatives worth
   offering; recorded as a port constraint, not a decision.
9. **Where the mono module lives.** PLAN names
   `Refute_ModelFinder_Mono.sml`; the SAT helper either inside it
   (private) or as `Refute_PropSat.sml` (reusable, testable in
   isolation — recommendation, matching the selftest style of
   testing the reduction on fixed constraint sets).
