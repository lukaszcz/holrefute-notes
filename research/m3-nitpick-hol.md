# M3 research — porting `nitpick_hol.ML` (hol_ctxt / tables / recognizers) to HOL4

*Date: 2026-07-16. Method: full read of
`.agent-files/source/nitpick_hol.ML` (2422 lines),
`.agent-files/source/nitpick_util.ML` (308 lines),
`.agent-files/source/Nitpick.thy` (244 lines), plus the consumers that
populate/read `hol_ctxt` (`.agent-files/source/nitpick.ML`,
`nitpick_preproc.ML`, `nitpick_model.ML` — targeted reads). Every
claimed HOL4 API was verified against this tree by reading the actual
`.sig`/`.sml` sources (paths cited inline). Line numbers for Isabelle
sources refer to the stable copies under `.agent-files/source/`;
line numbers for HOL4 refer to files in this repository. Baseline
context treated as verified: `.agent-files/research/nitpick-implementation.md`,
`PLAN.md` §2.2/§3.4/§3.5.*

Scope reminder (PLAN §4/M3): plain datatypes, records, unary nat/int,
sets/functions, wf-recursive (equational) functions, model
reconstruction, sound/unsound pairs, genuine/potential verdicts.
M4+: codatatypes, quotients, monotonicity cache, inductive-predicate
machinery (wf check / unrolling / star), boxing, binary ints,
specialization.

## Contents

1. [The `hol_ctxt` record — every field](#1-the-hol_ctxt-record)
2. [Definitional axiom machinery](#2-definitional-axiom-machinery)
3. [Special / ersatz constants](#3-special--ersatz-constants)
4. [(Co)datatype recognition and sel/discr synthesis](#4-codatatype-recognition-and-seldiscr-synthesis)
5. [Registered codatatypes and quotients (M4 hooks)](#5-registered-codatatypes-and-quotients-m4-hooks)
6. [Type-class/sort machinery to delete](#6-type-classsort-machinery-to-delete)
7. [Concrete HOL4 mapping table](#7-concrete-hol4-mapping-table)
8. [nat/int in M3, incl. numerals](#8-natint-in-m3)
9. [Open design questions](#9-open-design-questions)

---

## 1. The `hol_ctxt` record

Definition: `nitpick_hol.ML:247–278` (signature duplicate at 15–46).
Constructed exactly once, in `Nitpick.pick_them_nits_in_term`
(`nitpick.ML:283–296`), after the tables are built at
`nitpick.ML:270–282`. One more construction site exists:
`nitpick_model.ML:909–927` rebuilds a `hol_ctxt` for model
reconstruction by copying every field (so the port should keep the
record easily re-assemblable, or pass it through instead).

| # | Field | Type | Populated from | Role | M3? |
|---|-------|------|----------------|------|-----|
| 1 | `thy`, `ctxt` | theory / Proof.context | caller | context threading | **M3** — HOL4 has a single global theory context; both fields disappear (functions lose the ctxt argument) |
| 2 | `max_bisim_depth` | int | `nitpick.ML:269` (`fold Integer.max bisim_depths ~1`) | gates codatatype bisim axioms (`nitpick_preproc.ML:1007`) | M4 (keep field, fixed `~1` in M3) |
| 3 | `boxes` | `(typ option * bool option) list` | `box` option | boxing decisions in `should_box_type` (883–886) | M4 |
| 4 | `wfs` | `((string*typ) option * bool option) list` | `wf` option | per-const wf override, read in `is_well_founded_inductive_pred` (2150–2164) and verdict (`nitpick.ML:629 none_true wfs`) | M4 use; the *verdict input* is M3 (trivially `none_true` when empty) |
| 5 | `user_axioms` | bool option | option | gates nondef axiom inclusion (`nitpick_preproc.ML:976–978,1036`) and `got_all_mono_user_axioms` (1038–1039) | **M3** |
| 6 | `debug` | bool | option | printing | **M3** |
| 7 | `whacks` | term list | `whack` option | terms replaced by `unknown` in `unfold_defs_in_term` (1728–1731, 1741–1742) | optional M3 (cheap) |
| 8 | `binary_ints` | bool option | option | binarize decision (in preproc) | M4 |
| 9 | `destroy_constrs` | bool | option | preproc constructor destruction | **M3** |
| 10 | `specialize` | bool | option | `specialize_consts_in_term` (`nitpick_preproc.ML:720`) | M4 (PLAN allows M3 or M4) |
| 11 | `star_linear_preds` | bool | option | `unrolled_inductive_pred_const` (2288–2324) | M4 |
| 12 | `total_consts` | bool option | option | inline threshold choice (1748–1753) and verdict (`nitpick.ML:630`) | **M3** (verdict input) |
| 13 | `needs` | term list option | `need` option | needed-values optimization | M4 |
| 14 | `tac_timeout` | Time.time | option | wf tactic timeout (2107–2145), mono timeout | M4 (M3 has no tactic calls) |
| 15 | `evals` | term list | `eval` option | eval axioms (`nitpick_preproc.ML:1029`) | **M3** |
| 16 | `case_names` | `(string * int) list` | `case_const_names ctxt` (`nitpick.ML:270`, def 1460–1466) | case-constant table for `unfold_defs_in_term` (1757–1769) | **M3** |
| 17 | `def_tables` | `const_table * const_table` | `const_def_tables ctxt subst defs` (`nitpick.ML:273`, def 1918–1922) | THE definition table (unfold table, fallback table) | **M3** |
| 18 | `nondef_table` | const_table | `const_nondef_table nondefs` (`nitpick.ML:274`, def 1926–1927) | user axioms per constant | **M3** |
| 19 | `nondefs` | term list | `all_nondefs_of` (`nitpick.ML:272,278–279`, def 1353–1358) | raw user-axiom list; partitioned mono/poly for the verdict (`nitpick_preproc.ML:1027–1028`) | **M3** |
| 20 | `simp_table` | const_table **ref** | `const_simp_table` (`nitpick.ML:275`, def 1929–1931) | `nitpick_simp` equations; **mutable** because `add_simps` (1959–1961) inserts equations for unrolled/starred predicates (2263, 2267, 2322) | **M3** (mutation only exercised by M4 paths) |
| 21 | `psimp_table` | const_table | `const_psimp_table` (`nitpick.ML:276`, def 1933–1935) | conditional (`nitpick_psimp`) equations | **M3** |
| 22 | `choice_spec_table` | const_table | `const_choice_spec_table` (`nitpick.ML:277`, def 1937–1940) | props from `specification` command | **M3** in HOL4 (maps to `new_specification`, see §2.5) |
| 23 | `intro_table` | const_table | `inductive_intro_table` (`nitpick.ML:280`, def 1942–1948) | intro rules of (co)inductive preds | M4 |
| 24 | `ground_thm_table` | `term list Inttab.table` | `ground_theorem_table thy` (`nitpick.ML:281`, def 1950–1953) | hash table of *all* ground facts in the theory; used only to simplify `If` with known-true ground condition (1712–1718) | optional (owner decision Q4) |
| 25 | `ersatz_table` | `(string*string) list` | `ersatz_table ctxt` (`nitpick.ML:282`, def 1955–1957) | constant replacement map (§3.2) | **M3** |
| 26 | `skolems` | `(string * string list) list ref` | fresh (`nitpick.ML:293`) | written by `skolemize_term_and_more` (`nitpick_preproc.ML:554–559`); read by model display | **M3** (skolemization is M3 preproc) |
| 27 | `special_funs` | `special_fun list ref` | fresh (`nitpick.ML:294`) | written by `specialize_consts_in_term` (`nitpick_preproc.ML:768–783`), read by `special_congruence_axioms` (824–…) | M4 hook: keep the field and the `special_fun` type `((string*typ) * int list * term list) * (string*typ)` (nitpick_hol.ML:243) |
| 28 | `unrolled_preds` | `unrolled list ref` | fresh (`nitpick.ML:295`) | **vestigial** — declared (44, 276), threaded through `nitpick_model.ML:909–927`, never written or read anywhere | drop in port |
| 29 | `wf_cache` | `wf_cache ref` (`((string*typ) * (bool*bool)) list`) | fresh (`nitpick.ML:295`) | memoizes (gfp?, wf?) per inductive pred (2150–2164); printed at `nitpick.ML:317` | M4 (keep field shape) |
| 30 | `constr_cache` | `(typ * (string*typ) list) list ref` | fresh (`nitpick.ML:296`) | memoizes `data_type_constrs` (992–998) | **M3** |

Port shape: a `hol_ctxt`-equivalent record in `Refute_ModelFinder_HOL` with the
same fields minus `thy`/`ctxt`/`unrolled_preds`; refs can stay refs
(single-threaded per invocation). `const_table = term list Symtab.table`
(nitpick_hol.ML:242) — see open question Q2 for keying.

---

## 2. Definitional axiom machinery

### 2.1 Table construction

- **`def_table_for ts subst`** (1914–1916): group props by
  `pair_for_prop` (1909–1912), which keys each prop by the constant
  under definition, found by **`term_under_def`** (1379–1387): strips
  `Pure.imp` (rhs), `Pure.eq` (lhs), `Trueprop`, `HOL.eq` (lhs), `Abs`,
  application heads. HOL4 analog: strip `!`, `==>` (rhs), `=` (lhs),
  abstractions, `strip_comb` head. (HOL4 has no meta level, so the
  Pure cases vanish.)
- **`const_def_tables ctxt subst ts`** (1918–1922) returns the *pair*
  `(unfold_table, fallback_table)`:
  - unfold table = props of the `nitpick_unfold` named-theorem set
    (reversed, so later declarations win);
  - fallback table = the given `ts` = `def_assm_ts @ all_defs_of thy
    subst` (`nitpick.ML:271`).
- **`all_defs_of thy subst`** (1332–1345): all theory axioms whose name
  is registered as a specification in `Theory.defs_of` — i.e. genuine
  definitional axioms. **HOL4 source of truth**:
  `DB.definitions : string -> (string * thm) list`
  (`src/postkernel/DB.sig:30`) folded over `Theory.ancestry "-"`
  (`src/postkernel/Theory.sig:45`), plus
  `DefnBase.lookup_userdef : term -> defn_presentation option` /
  `DefnBase.current_userdefs` / `DefnBase.thy_userdefs`
  (`src/1/DefnBaseCore.sig:23–25`; `defn_thm = STDEQNS of thm | OTHER of
  thm`, `DefnBaseCore.sig:17`) for the per-constant *user equations*
  (TotalDefn/Define results, already in equational form, congruences via
  `DefnBase.read_congs`, `src/coretypes/DefnBase.sig:26`).
- **`all_nondefs_of ctxt subst`** (1353–1358): `Spec_Rules` entries
  with *unknown* classification, minus anything from built-in theories
  (`is_built_in_theory`, 1350–1351, checks subtheory of
  `Hilbert_Choice`). These are the "user axioms". HOL4 analog:
  `DB.axioms : string -> (string * thm) list` (`DB.sig:28`) over
  non-core theories. HOL4 developments almost never assert axioms, so
  this table will usually be empty — which makes
  `got_all_mono_user_axioms`/`no_poly_user_axioms` trivially true (§2.6).
- **`const_nondef_table ts`** (1926–1927): unlike the def table, a
  nondef prop is indexed under **every** constant it mentions
  (`paired_with_consts`, 1924).
- **`const_simp_table` / `const_psimp_table`** (1929–1935): the
  `nitpick_simp` / `nitpick_psimp` named theorems, each passed through
  **`equationalize_term`** (1889–1907): conclusion `l = r` at function
  type is extensionalized (`extensional_equal`, 1875–1886); a
  non-equational conclusion `P` becomes `P = True`; non-equations are
  dropped with a warning. HOL4: two ThmSetData sets `refute_simp`,
  `refute_psimp` (PLAN §3.4) + the same equationalization.
- **`const_choice_spec_table`** (1937–1940): props of
  `nitpick_choice_spec`, indexed like nondefs. See §2.5.
- **`inductive_intro_table`** (1942–1948): relational `Spec_Rules`
  (intro rules), after `unfold_mutually_inductive_preds` (1450–1458)
  — M4; HOL4 source: `IndDefLib.rule_induction_map () : thm list
  KNametab.table` keyed by defined constant
  (`src/IndDef/IndDefLib.sml:61–103`, populated via ThmSetData settype
  `"rule_induction"` from every `Hol_reln`, which calls
  `export_rule_induction (name ^ "_strongind")` at
  `IndDefLib.sml:177–183`); the intro rules themselves are the saved
  `<stem>_rules` conjunction (naming convention, same lines).
- **`ground_theorem_table thy`** (1950–1953): hash → ground `Trueprop`
  bodies of **all** theorems (`Global_Theory.all_thms_of`). HOL4:
  `DB.listDB()` (`DB.sig:42`) could feed it, but it is purely the
  `If`-condition optimization (1712–1718); candidate to drop (Q4).

### 2.2 `def_of_const` and friends

- **`def_props_for_const thy table x`** (1392–1398): lookup by name,
  specialize each prop's types to the constant instance
  (`specialize_type` = `ATP_Util.specialize_type`, nitpick_util.ML:272),
  keep those whose `term_under_def` is exactly `Const x`. HOL4:
  `Term.match_type`-based instantiation (`Drule.INST_TYPE`/`Term.inst`);
  under the M3 monomorphic-goal deviation this is plain instantiation of
  the (polymorphic) stored equation to the ground instance.
- **`normalized_rhs_of t`** (1400–1411): from `l ≡ r` / `l = r`,
  abstract the lhs arguments (must be distinct `Var`s or `Pure.type`
  args) over the rhs — produces the constant's λ-definition.
  `Pure.type` (type-token) arguments disappear in HOL4.
- **`get_def_of_const`** (1413–1417): **`List.last`** of the matching
  props — the *most recently added* definition wins (relevant when
  `nitpick_unfold` overrides).
- **`def_of_const_ext thy (unfold_table, fallback_table) x`**
  (1419–1424): `NONE` for built-ins and for Nitpick-generated names
  (`original_name s <> s`, 327–331); tries the unfold table first
  (returns `(true, def)` = "always inline"), then the fallback table
  (`(false, def)` = inline only under the size threshold,
  1659–1660/1861–1863). `def_of_const` (1426) drops the flag.
- **`fixpoint_kind_of_rhs`** (1428–1431) pattern-matches `lfp`/`gfp`
  applications; `fixpoint_kind_of_const` (1468–1471). **No HOL4
  analog**: `Hol_reln` defines relations by an impredicative closure,
  not via an `lfp` constant (`src/IndDef/InductiveDefinition.sml:362 ff,
  885 ff`). Replacement recognizer: constant ∈ domain of
  `rule_induction_map()` ⇒ inductive (lfp); coinductive detection needs
  a registry (§5, Hol_coreln exports nothing — verified
  `src/IndDef/CoIndDefLib.sml:163–170`, the `export_rule_induction`
  call is commented out). M4 concern, but the M3 recognizer layer
  should already expose `fixpoint_kind_of_const`-shaped API.

### 2.3 Equational axioms

**`equational_fun_axioms hol_ctxt x`** (2353–2365) — the M3 workhorse
for recursive functions. Priority order:
1. `simp_table` entries for `x` (`def_props_for_const`);
2. else `psimp_table` entries;
3. else, if inductive pred (M4): `inductive_pred_axiom` (2345–2351);
4. else, if `def_of_const` finds a definition: emit
   `Trueprop (Const x = def)` equationalized (2360–2362);
5. else `[]`.

`is_raw_equational_fun` (1566–1569) = has simp or psimp entries;
`is_equational_fun` (1571–1572) also covers inductive preds.
`is_equational_fun_surely_complete` (2367–2371): single equation whose
lhs args are all variables ⇒ total (used by the model checker).

HOL4 population for M3: seed `simp_table` per constant from (a) the
`refute_simp` set, (b) `DefnBase.lookup_userdef` STDEQNS (TotalDefn
equations — this is where **wf-recursive functions** enter M3: their
defining equations are already wf-justified theorems, no wf *check* is
needed), (c) `TypeBase.case_def_of` / `size_of` when referenced.
`psimp_table` from `refute_psimp` plus non-equational definitional
theorems (§2.5).

### 2.4 The depth-capped axiom collector

Actual name: **`axioms_for_term`**, in `nitpick_preproc.ML:883–1040`
(not nitpick_hol.ML — port target `Refute_ModelFinder_Preproc`). Cap:
`axioms_max_depth = 255` (`nitpick_preproc.ML:881`), enforced at
921–925; distinct from `unfold_max_depth = 255` (nitpick_hol.ML:1653)
used by `unfold_defs_in_term`.

Structure (accumulator `(seen consts, (defs, nondefs))`):
- every collected axiom is itself unfolded, skolemized, specialized,
  then recursively traversed (`add_axiom`, 892–904; depth+1 at 902);
- per-constant dispatch (`add_axioms_for_term`, 913–979):
  - built-ins & already-seen: skip (917);
  - class constants (926–937): **delete** (§6);
  - constructors: skip (938–939);
  - description operators `The`/`Eps`/`safe_The` (`is_descr`,
    `nitpick_preproc.ML:27–28`): their psimp axioms as **nondefs**
    (940–942);
  - equational funs: `equational_fun_axioms`, each classified by
    `add_eq_axiom` (910–912) — def if `is_constr_pattern_formula`
    (1503–1506: lhs args are constructor patterns), else nondef;
  - choice-spec funs: their spec props as nondefs (946–948);
  - abs/rep functions of typedefs (949–968): nondef props + typedef
    extras; rep functions additionally pull in the mate abs function
    and `inverse_axioms_for_rep_fun` (nitpick_hol.ML:1963–1972) as
    defs;
  - anything with a `def_of_const`: equational axioms (971–974);
  - otherwise: user nondef props, gated by `user_axioms <> SOME false`
    (975–978);
- per-type dispatch (`add_axioms_for_type`, 992–1011): recurse through
  fun/prod/set args; pure typedefs → `optimized_typedef_axioms`
  (1974–1996: `∀a. Rep a ∈ set`, skipped for `is_univ_typedef`);
  quotients → `optimized_quot_type_axioms` (M4); codatatypes →
  `codatatype_bisim_axioms` if `max_bisim_depth ≥ 0` (M4); sorts → §6;
- assumptions that exclusively define a free variable are def axioms
  (888–890, 984–986); `eval` terms become defs of `eval<j>` constants
  (`eval_axiom_for_term`, 875–876, applied at 1029–1035).

### 2.5 Choice-spec handling

`is_choice_spec_fun` (1547–1560): constant has choice-spec props and
either its definition is an `Eps` application or it has no definition
and its nondef props coincide with the closed spec form
(`axiom_for_choice_spec`, 1541–1545, uses
`Choice_Specification.close_form`). `is_choice_spec_axiom` (1562–1564)
filters those props out of `nondefs` (`nitpick.ML:278–279`) so they
don't count as user axioms.

**HOL4 mapping**: `new_specification` is a kernel-level definitional
principle; its results are returned by `DB.definitions` but are
generally *not* equations (e.g. `pred_set$CHOICE`:
`src/pred_set/src/pred_setScript.sml:1522` defines CHOICE by
`new_specification` from `?CHOICE. !s. s <> {} ==> CHOICE s IN s`).
Port rule: a definitional theorem that survives `defn_eqns`-style
destructuring (`DefnBase.constants_of_defn`,
`src/1/DefnBaseCore.sig:20–21`, raises `nonstdform` otherwise) goes to
the def/simp path; a `nonstdform` definitional theorem for constant `c`
goes to the **choice-spec table** — semantically exact, since HOL4
constant specifications are precisely Isabelle's
`specification`-command axioms, minus the axiomatic status.

### 2.6 Genuineness verdict inputs

Computed in `axioms_for_term` (`nitpick_preproc.ML:1027–1040`):
- `(mono_nondefs, poly_nondefs) = List.partition (null o
  Term.hidden_polymorphism) nondefs` (1027–1028) — a nondef is "poly"
  if it contains type variables not occurring in its term constants'
  types (hidden polymorphism ⇒ cannot be soundly monomorphized);
- mono nondefs are force-included only when `user_axioms = SOME true`
  (1036);
- `got_all_mono_user_axioms = (user_axioms = SOME true orelse null
  mono_nondefs)` (1038–1039) — i.e. either the user opted in to all of
  them, or there were none to miss (when `user_axioms = NONE`/smart,
  nondefs are included lazily per constant at 975–978, but the flag is
  still false if any mono nondef *exists*, since inclusion was
  best-effort);
- `no_poly_user_axioms = null poly_nondefs` (1040).

Consumed at `nitpick.ML:304` (`got_all_user_axioms =
got_all_mono_user_axioms andalso no_poly_user_axioms`) and in the
verdict (`nitpick.ML:628–631`):
`genuine_means_genuine = got_all_user_axioms ∧ none_true wfs ∧
sound_finitizes ∧ total_consts ≠ SOME true ∧ codatatypes_ok`.

HOL4/M3: with monomorphic goals and an (almost always empty) axiom
set, both flags are computed the same way over `DB.axioms`-derived
nondefs; `Term.hidden_polymorphism` analog = type variables in the
theorem's concl/hyps not fixed by its constants — in practice,
`polymorphic (concl th)` after instantiation attempts. `none_true wfs`
and `codatatypes_ok` are constants (true) until M4.

---

## 3. Special / ersatz constants

### 3.1 Built-in constants (never unfolded, translated specially)

`built_in_consts` (nitpick_hol.ML:361–396), arity ⇒ min args before
direct translation; `arity_of_built_in_const` (1360–1375) adds the
`If`-at-bool exception (1361–1362: `If` returning bool is *not*
built-in-limited, i.e. NONE ⇒ fully applied handling elsewhere) and
iterator-typed `zero`/`Suc` (1371–1372, M4). `is_built_in_const`
(1375). HOL4 counterparts (all verified in this tree):

| Isabelle (arity) | HOL4 | Verified at |
|---|---|---|
| `Pure.all`(1), `Pure.eq`(2), `Pure.imp`(2), `Pure.conjunction`(2), `Trueprop`(1) | — no meta level; delete | n/a |
| `Not`(1), `False`(0), `True`(0) | `bool$~`, `bool$F`, `bool$T` | boolScript.sml |
| `All`(1), `Ex`(1) | `bool$!`, `bool$?` | boolScript.sml |
| `HOL.eq`(1) | `min$=` | kernel |
| `conj`(2), `disj`(2), `implies`(2) | `bool$/\`, `bool$\/`, `min$==>` | boolScript.sml |
| `If`(3) | `bool$COND` | src/bool/boolScript.sml:148 |
| `Let`(2) | `bool$LET` | boolScript.sml:145–146 |
| `Pair`(2), `fst`(1), `snd`(1) | `pair$,`, `pair$FST`, `pair$SND` | src/coretypes/pairSyntax.sml:34–36 |
| `Set.member`(2) | `bool$IN` (`IN = \x f. f x`) | boolScript.sml:252–253 |
| `Collect`(1) | identity — sets *are* `'a -> bool` in HOL4 (`Type set = “:'a -> bool”`, src/pred_set/src/pred_setScript.sml:75); `pred_set$GSPEC` needs unfolding support | pred_setScript.sml |
| `Id`(0) | `relation$Id` (curried!) | src/relation/relationScript.sml:1964 |
| `converse`(1) | `relation$inv` (overload `relinv`) | relationScript.sml:1800–1809 |
| `trancl`(1) | `relation$TC` | relationScript.sml:84 |
| `relcomp`(2) | `relation$O` | relationScript.sml:1984 |
| `finite`(1) | `pred_set$FINITE` | pred_setScript.sml |
| `unknown`(0), `is_unknown`(1), `safe_The`(1) | new consts in `refuteTheory` (PLAN §3.4) | Nitpick.thy:25–31 |
| `Frac`(0), `norm_frac`(0) | M4/M5 (rat/real) | Nitpick.thy:139–166 |
| `Suc`(0) | `num$SUC` | src/num/theories/numSyntax.sml:14 |
| `nat`(0) (int→nat) | `integer$Num` | src/integer/integerScript.sml:1887–1891 |
| `nat_gcd`(0), `nat_lcm`(0) | `gcd$gcd`, `gcd$lcm` | src/num/extra_theories/gcdScript.sml:94, 368 |

`built_in_typed_consts` (397–415) — the nat/int arithmetic table — see
§8. Note the caveat at 358–360: everything on these lists must be
handled by `nut_from_term` (and `Nitpick_Mono.consider_term`) — same
coupling holds for the port (`Refute_ModelFinder_Nut`).

**Important HOL4 delta:** Isabelle's `Id/converse/trancl/relcomp` are
over `('a × 'a) set`; HOL4's `Id/relinv/TC/O` are over curried
`'a -> 'a -> bool`. The Kodkod-side special handling (binary-relation
ops) still applies but the type plumbing differs; M3 only needs
sets-as-predicates, the relational built-ins can be deferred to M4
without loss (they are optimizations — the constants also have
ordinary definitions).

### 3.2 Ersatz table

Two sources merged by `ersatz_table ctxt` (1955–1957): the `Data`
store's `ersatz_table` plus all frac-type ersatz lists. Registered in
`Nitpick.thy:220–228` via `register_ersatz_global`
(nitpick_hol.ML:628–639):

| Isabelle | replacement | why | HOL4 counterpart (M3?) |
|---|---|---|---|
| `card` | `card'` (`Nitpick.thy:72–73`: 0 for infinite sets) | totalize partial `card` | `pred_set$CARD` ↦ `refute$card'` — **M3** (CARD is total in HOL4 but unconstrained on infinite sets; ersatz still needed for finite-model semantics) |
| `sum` | `sum'` (75–76) | same | `pred_set$SUM_IMAGE` ↦ `refute$sum'` — M4 ok |
| `fold_graph` | `fold_graph'` (78–80) | inductive replacement | HOL4 sets fold via `pred_set$ITSET`; decide in M4 |
| `wf` | `wf'` (69–70: `wf' r ≡ acyclic r ∧ (finite r ∨ unknown)`) | finite wf ⇔ acyclicity | `relation$WF` ↦ `refute$wf'` over curried relations; needs an `acyclic` for curried relations (Q8) — M4 (WF rarely occurs in M3 goals; TotalDefn eqns don't mention WF) |
| `wf_wfrec` | `wf_wfrec'` (196–199) | unfold recursion once | n/a (HOL4 `WFREC` analog, Q14) |
| `wfrec` | `wfrec'` (201–202; always inlined, nitpick_hol.ML:1859–1860) | guarded recursion | `relation$WFREC` (src/relation/relationScript.sml:1449–1452) — Q14 |

The ersatz substitution site is `do_const` in `unfold_defs_in_term`
(1743–1745): the constant is renamed **keeping its type** and
processing recurses. Port: identical, table in `refuteTheory`
(ThmSetData or plain ML alist + registration API,
`register_ersatz` analog at 636–639).

### 3.3 Alternative unfoldings/simps shipped in Nitpick.thy

These are *data*, not code — the port ships equivalents in
`refuteScript.sml` tagged into `refute_unfold`/`refute_simp`/
`refute_psimp`:

| Lemma (Nitpick.thy line) | Content | HOL4 analog needed for M3? |
|---|---|---|
| `Ex1_unfold` (37) | `Ex1 P ≡ ∃x. {x. P x} = {x}` | yes — `?!` via `EXISTS_UNIQUE_DEF` (src/bool/boolScript.sml:135–138) already unfolds definitionally; a set-formulation variant optional |
| `rtrancl_unfold` (49), `rtranclp_unfold` (52), `tranclp_unfold` (55) | closures | M4 (`RTC`/`TC`) |
| `of_nat` simp (59–61) | unary of_nat recursion | yes (int, §8) |
| `case_unit_unfold` (97–101) | `case_unit x u ≡ x` | `one$one_CASE` analog — yes |
| `case_nat_unfold` (105–108) | `case_nat x f n ≡ if n = 0 then x else f (n-1)` | **yes** — `num_CASE x z s = if x = 0 then z else s (x-1)`; provable from `arithmeticTheory` (cf. num_case_compute, src/num/theories/arithmeticScript.sml:701–704) |
| `size_list_simp` (112–115) | list size w/o pattern match | yes (list_size) |
| `gcd_eq_nitpick_gcd`/`lcm_eq_nitpick_lcm` (130–137) | executable gcd | M4/M5 |
| `The_psimp` (87), `Eps_psimp` (90–95) | description fallbacks | `@`-analog of `Eps_psimp` from `SELECT_AX` — yes (M3, `@` occurs everywhere) |
| frac `[nitpick_simp]` defs (171–194) | rat/real | M5 |

### 3.4 Special handling inside `unfold_defs_in_term` (1662–1871)

The complete dispatch, in order, with M3 relevance:

| Case (lines) | Action | M3 |
|---|---|---|
| `numeral`/`uminus∘numeral` (1691–1696, `do_numeral` 1666–1688) | literal → internal numeral constant `Nitpick.num$<j>` (`numeral_prefix`, 299); non-integer-like number types go through `of_int` | **M3** — see §8 |
| `refl_on top r` (1697–1698) | → `refl' r` (Nitpick.thy:66) | M4 |
| `Sigma` non-dependent (1699–1706) | → `prod` (Nitpick.thy:63) | M4 |
| `distinct [..]` (1707–1711) | → `distinctness_formula` (957–960) | HOL4: `list$ALL_DISTINCT` on literal list — optional |
| `If` with ground true cond (1712–1718) | pick branch via `ground_thm_table` | optional (Q4) |
| `Let` (1719–1720) | β-reduce via `s_betapply` (1143–1162, with let-reintroduction `s_let` 1127–1135, threshold 1125) | **M3** — HOL4 `LET f x` |
| whacked terms (1728–1731, 1741–1742) | → `unknown` | optional |
| ersatz (1743–1745) | rename | **M3** |
| case constants (1757–1769) | η-expand to full application, then `optimized_case_def` (1589–1615) → nested `If`/discriminator-selector form | **M3** (note HOL4 scrutinee-first arg order, Q6) |
| constructors (1771–1772) | keep | **M3** |
| stale coconstructors (1773–1775) | NOT_SUPPORTED | M4 |
| quotient abs/rep (1776–1794), abs-fun-of-quot (1807–1827) | Quot normal form | M4 |
| record get/update (1795–1806) | `optimized_record_get/update` (1617–1650) | **M3** (§4.4) |
| typedef rep_fun (1828–1848) | rep = selector of Abs; `inverse_axioms_for_rep_fun` | **M3** (HOL4 `new_type_definition` bijections; but note HOL4 datatypes don't expose their underlying typedef, so this fires only for explicit typedefs) |
| equational/choice-spec funs (1849–1851) | keep (axioms added later) | **M3** |
| everything else with a def (1852–1866) | inline if unfold-table hit, or small enough (`def_inline_threshold_*` 1659–1660, booleans 60 / others 20, `total_consts` interaction 1748–1753); `wfrec'` always inlined (1859–1860) | **M3** |

---

## 4. (Co)datatype recognition and sel/discr synthesis

### 4.1 Recognizer predicates (with HOL4 equivalents)

| Function (lines) | Meaning | HOL4 source of truth |
|---|---|---|
| `typedef_info ctxt s` (573–593) | abs/rep types+names, `Rep` prop, inverse thms | `TypeBase` has no typedef info; HOL4 typedefs: `Theory`-level via `DB.definitions` name conventions (`<ty>_TY_DEF`, bijections `<ty>_absrep`/`newtypeTools`), or skip: pure typedefs are rare user-facing; M3 can restrict to TypeBase types + explicit registration (Q-list) |
| `is_raw_typedef` (595) | has typedef info | ditto |
| `is_raw_free_datatype` (596) | `Ctr_Sugar.ctr_sugar_of` | `TypeBase.fetch : hol_type -> tyinfo option` (src/1/TypeBase.sig:20) with constructors nonempty |
| `is_interpreted_type` (598–601) | prod/set/bool/nat/int/natural/integer — handled natively | HOL4 list: `min$bool`, `min$fun`, `pair$prod`, `num$num`, `integer$int` (no separate set type) |
| `is_codatatype` (680–682) | raw (BNF greatest fp, 672–674) or registered (676–678) | registration only (§5) |
| `is_registered_type` (684–686) | frac or registered codata | registry |
| `is_raw_quot_type` (688–690) / `is_quot_type` (692–694) | `Quotient_Info.lookup_quotients` | **no HOL4 per-type registry** (§5.2) — registration API |
| `is_pure_typedef` (696–701) | typedef, not datatype/quot/codata/int-like | as typedef_info |
| `is_univ_typedef` (703–722) | representing set is `top`/finite-univ | ditto |
| `is_data_type` (724–728) | any of the above, not interpreted | union of TypeBase + registries |
| `is_record_get/update` (741–748) | via `Record.get_extT_fields` | `TypeBase.fields_of : hol_type -> (string * rcd_fieldinfo) list` (TypeBase.sig:36), `rcd_fieldinfo = {ty, accessor, fupd}` (src/1/TypeBasePure.sig:10) |
| `is_abs_fun`/`is_rep_fun` (750–760), `mate_of_rep_fun` (776–781) | typedef bijections | typedef registration |
| `is_quot_abs_fun`/`is_quot_rep_fun` (762–774) | quotient maps | M4 registry |
| `is_nonfree_constr` (834–842) | constructor incl. `FunBox`/`PairBox`/`Quot`/`Zero_Rep`/`Suc_Rep`, abs funs, coconstrs | `TypeBase.is_constructor : term -> bool` (TypeBase.sig:49) + registry constructors + refuteTheory box constructors |
| `is_free_constr` (844–848) | free constructor | TypeBase constructors are always free |
| `is_stale_constr` (850–852) | datatype ctor of a type re-registered as codata | registry check |
| `is_constr` (854–857) | the real test | as above |

### 4.2 Constructor enumeration

`uncached_data_type_constrs` (965–990), cached by `data_type_constrs`
(992–998) through `constr_cache`. Order of precedence: interpreted ⇒
[]; registered codatatype constructors (969–970); frac types ⇒
`Abs_Frac`-like (972–976); `Ctr_Sugar` datatype ctors (978–980); raw
quotient ⇒ single `Quot : rep → abs` pseudo-constructor (982–983);
typedef ⇒ single `Abs_name : rep → abs` (984–986); `ind` ⇒
`Zero_Rep`/`Suc_Rep` (988). Constructor types are repaired to the
ground instance (`repair_constr_type`, 603–604).

HOL4: `TypeBase.constructors_of : hol_type -> term list`
(TypeBase.sig:27), instantiated to the ground type via
`Term.inst`/`match_type` against the constructor's range
(TypeBasePure's `cinst`, src/1/TypeBasePure.sig:131, does exactly
this). Registered codatatypes/quotients/typedefs come from the Refute
registries. HOL4 `min$ind` exists but has no TypeBase entry —
out of scope (reject or registry).

### 4.3 Discriminators and selectors — synthesized names and terms

Nitpick *invents* these constants; they are `Const (name, T)` terms
that are **never declared** in the theory — they exist only inside
Nitpick's term pipeline and become Kodkod relations. Naming
(nitpick_hol.ML:298–318):

- `nitpick_prefix = "Nitpick."` (nitpick_util.ML:89), `name_sep = "$"`
  (298);
- discriminator for constructor `C`: `discr_prefix ^ C` =
  `Nitpick.is$C`, type `dataT → bool` (`discr_for_constr`, 915);
- n-th selector for `C`: `sel_prefix_for n ^ C` = `Nitpick.sel<n>$C`,
  type `dataT → argT_n` (`nth_sel_name_for_constr_name`, 919–923;
  `nth_sel_for_constr`, 925–928); `sel_no_from_name` (934–942)
  inverts; `original_name` (327–331) strips all Nitpick prefixes;
- special cases: `Pair` selectors are the real `fst`/`snd` (920–921);
  `Suc`'s discriminator is `λn. n ≠ 0` and its selector is
  `λn. n - 1` (`discr_term_for_constr` 1180–1188,
  `nth_arg_sel_term_for_constr` 1198–1217 — the latter also flattens
  curried constructor args whose types are products, counting factors
  via `num_factors_in_type` 556–558);
- single-constructor types get discriminator `λx. True` (1184–1187).

Term-level operations built on them (all M3):
- `discriminate_value` (1190–1196): constant-headed values short-circuit
  to `True`/`False`;
- `select_nth_constr_arg` (1219–1229): selection from a syntactic
  constructor application is projection; from a *different*
  constructor it is `unknown`;
- `construct_value` (1231–1244): collapses `C (sel0$C x) (sel1$C x) …`
  back to `x`;
- `constr_expand` (1246–1263): η-expands any value into constructor
  form;
- `optimized_case_def` (1589–1615): case → `If`-chain over
  `discriminate_value` guards, bodies via `constr_case_body` (1576–1580)
  applying case functions to selected args; bool result type gets a
  conjunction-of-implications form;
- `optimized_record_get/update` (1617–1650) — §4.4;
- `binarized_and_boxed_*` wrappers (930–932, 1000–1014) — M4 (identity
  in M3);
- `constr_name_for_sel_like` (1004–1006) and
  `binarized_and_boxed_constr_for_sel` (1008–1014): selector name →
  constructor.

**What TypeBase supplies vs. what must be synthesized.** TypeBase has
`recognizers_of`/`destructors_of` (TypeBase.sig:28–29) but the
datatype package does **not** populate them — verified: only
`optionTheory` registers (`put_recognizers [IS_NONE_DEF, IS_SOME_DEF]`,
`put_destructors [THE_DEF]`, src/coretypes/optionScript.sml:883–888).
So the port synthesizes discr/sel uniformly, exactly like Nitpick, and
may treat existing recognizer/destructor constants as ersatz aliases
later. What TypeBase does reliably supply per type
(src/1/TypeBase.sig): `constructors_of` (27), `case_const_of` (30),
`case_def_of` (32), `nchotomy_of` (34), `distinct_of` (35),
`one_one_of` (39), `size_of` (41), `fields_of`/`accessors_of`/
`updates_of` (36–38), `induction_of` (26) — everything the SUA axioms
and `case_names` need.

**HOL4 blocker (top open question Q1):** `Term.mk_thy_const` refuses
undeclared constants — the Isabelle trick of fabricating
`Const ("Nitpick.sel0$C", T)` has no direct HOL4 counterpart. Options
in §9 Q1.

### 4.4 Records

Isabelle records are special (extension chains): `all_record_fields`
(730–734) recurses through the "more" field, `num_record_fields` (736),
`no_of_record_field` (738–739), `is_record_get` (741–743),
`is_record_update` (745–748, suffix `Record.updateN`), and the
rewriters `optimized_record_get` (1617–1631, recursing into the parent
record) and `optimized_record_update` (1633–1650).

HOL4 records are **flat single-constructor datatypes** — no extension
chain — with schematic constant names
(src/1/TypeBasePure.sml:20–23):
constructor `recordtype.<tyname>`, field selector
`recordtype.<tyname>.seldef.<field>`, updater the same + `_fupd`.
Recognition: `TypeBase.is_record_type` / `dest_record_type`
(TypeBase.sig:61–62) and `fields_of`/`accessors_of`/`updates_of`.
Port: `optimized_record_get` = select j-th constructor arg where j =
field index in `fields_of`; `optimized_record_update` = rebuild the
constructor application, no recursion needed. Note HOL4 fupds take a
*function* (`f_fupd (λv. …) r`) — same shape as Isabelle's update, so
the `s_betapply (fun_t, t)` at 1643 carries over directly.

---

## 5. Registered codatatypes and quotients (M4 hooks)

### 5.1 The `Data` generic store (nitpick_hol.ML:285–296)

```
{frac_types  : (string * (string * string) list) list,   (* ty ↦ ersatz list *)
 ersatz_table: (string * string) list,
 codatatypes : (string * (string * (string * typ) list)) list}
                (* tyop ↦ (case_const_name, constructors) *)
```

Registration API: `register_frac_type` (606–626), `register_ersatz`
(628–639), `register_codatatype` (641–670) — the latter validates that
the type's args are distinct TFrees and it is not `fun`/interpreted
(646–651), and stores constructors with repaired types.
Unregistration = registering `""`/`[]` (664, 619).

Consumers of the codatatype entry (what the M3 data structure must
support): `is_registered_codatatype` (676–678),
`is_registered_coconstr` (821–832), `uncached_data_type_constrs`
(969–970), `case_const_names` (1466 — the stored case constant with
arity = #constructors), `codatatype_bisim_axioms` (2027–2062, M4).

HOL4/M3 shape (persisted with ThmSetData-like theory data or
session-level first): a registry
`{tyop : {Thy,Tyop}, case_const : term, constructors : term list}`
plus mirror registries for frac types and ersatz pairs. M3 ships the
registry type + lookup functions returning empty, so the recognizers
(§4.1) already consult it; M4 fills it (llist/stream/ltree/itree per
PLAN §3.5).

### 5.2 Quotients

Isabelle reads `Quotient_Info.lookup_quotients ctxt s` giving
`{qtyp, rtyp, equiv_rel, equiv_thm}` — used by `is_raw_quot_type`
(688–690), `rep_type_for_quot_type` (783–791),
`equiv_relation_for_quot_type` (793–806, also detects partial
equivalence via `part_equivp`), the `Quot` pseudo-constructor
(982–983), and `optimized_quot_type_axioms` (1998–2025).

**Verified HOL4 gap:** the quotient package
(`src/quotient/src/quotient.sml`) keeps *no per-type registry*.
`define_quotient_type` (quotient.sml:737) returns the quotient theorem
`|- (!a. abs(rep a) = a) /\ (!r r'. R r r' = (abs r = abs r'))` but
registers nothing; the ThmSetData sets it does maintain
(quotient.sml:3543–3575: settypes `"quotient"`, `"quotient_equiv"`,
`"quotient_simp"`, `"quotient_prs"`, `"quotient_rsp"`) are lifting-rule
sets seeded with polymorphic combinators (`FUN_QUOTIENT`, `FORALL_PRS`,
…), populated only by explicit user `export`s — not a reliable
type→(rep, equiv_rel) map. Hence: M3 defines a Refute quotient
registry record
`{qty : hol_type, rty : hol_type, abs : term, rep : term,
equiv_thm : thm (* !x y. R x y = (R x = R y) *), partial : bool}`
with lookup-by-tyop; `is_quot_type` consults it (empty in M3); M4 adds
`register_quotient` (manual + best-effort harvest from the
`"quotient"` ThmSetData set, whose `QUOTIENT R abs rep` theorems —
`quotientTheory.QUOTIENT_def`, src/quotient/src/quotientScript.sml:65 —
determine qty from `abs`'s range).

---

## 6. Type-class/sort machinery to delete

Enumerated deletions (verified nothing M3-relevant depends on them):

1. `is_of_class_const`, `get_class_def` (nitpick_util.ML:263–270) —
   only used by `axioms_for_term`'s class branch.
2. The class branch of `add_axioms_for_term`
   (`nitpick_preproc.ML:926–937`) and the whole
   `add_axioms_for_sort` (1012–1026, incl. `Sign.complete_sort`,
   `Axclass.get_info`, per-sort monomorphization). In the port
   `add_axioms_for_type` simply loses its TFree/TVar cases (999–1000)
   — under the M3 monomorphic-goal deviation there are no type
   variables at all.
3. Sort-aware type-variable merging: `merged_type_var_table_for_terms`
   (2375–2386) and `merge_type_vars_in_term` (2388–2394) use
   `Sign.subsort` to merge only sort-compatible TFrees. HOL4 tyvars
   are unsorted, so the merge (if kept for the front-end
   monomorphizer) degenerates to "map every tyvar to one".
4. Class-overloaded constant names in `built_in_typed_consts`
   (397–415: `zero_class.zero`, `plus_class.plus`, `ord_class.less`,
   `Rings.divide`, …) — HOL4 has no classes; each row becomes a
   concrete constant (§8), and the *typed* lookup
   (`arity_of_built_in_const`'s second table probe at 1367–1369)
   disappears because HOL4 overloading is parse-level only:
   `arithmetic$+` and `integer$int_add` are already distinct constants.
5. `strict_type_match` (457–459) uses `Sign.typ_match` — replace with
   `Type.match_type` (sort-free); `type_match`/`const_match`/
   `term_match` (461–469) port directly.
6. `Term.hidden_polymorphism` in the verdict (§2.6) — sorts don't
   matter, plain "extra type variables" check.
7. `is_frac_type`'s `Data` lookup stays (517–519) but its sort logic
   is nil anyway.

Residual dependency check: `def_of_const` chain uses only
`is_built_in_const` + `specialize_type` (type matching, no sorts);
`equational_fun_axioms` sort-free; recognizers sort-free; the only
uses of `Sign.*` in nitpick_hol.ML are `Sign.typ_match` (458, 1517)
and the deleted sort merging — confirmed by reading the whole file.

---

## 7. Concrete HOL4 mapping table

nitpick_hol function/table → verified HOL4 source of truth. ⚠ marks
gaps = owner-decision candidates (collected in §9).

| nitpick_hol.ML (lines) | HOL4 source of truth (verified) | Notes / gaps |
|---|---|---|
| `hol_context` (247–278) | new record in `Refute_ModelFinder_HOL` | drop `thy`/`ctxt`/`unrolled_preds` |
| `const_table = term list Symtab.table` (242) | `KNametab` (`src/IndDef/IndDefLib.sml:61`) or Symtab on `Thy$Name` | ⚠ Q2 keying |
| `case_const_names` (1460–1466) | `TypeBase.elts()` → per tyinfo `case_const_of` (TypeBase.sig:30) + `length (constructors_of …)` | ⚠ Q6 HOL4 case constants are scrutinee-**first** (`num_CASE x z s`, arithmeticScript.sml:701) vs Isabelle scrutinee-last — affects 1757–1769 and `optimized_case_def` plumbing |
| `all_defs_of` (1332–1345) | `DB.definitions` (DB.sig:30) over `Theory.ancestry "-"` (Theory.sig:45); `DefnBase.lookup_userdef`/`current_userdefs`/`thy_userdefs` (DefnBaseCore.sig:23–25) for user equations | userdefs give the *good* (post-termination) equations for TotalDefn functions |
| `all_nondefs_of` (1353–1358) | `DB.axioms` (DB.sig:28) over user theories | HOL4 axioms are rare ⇒ flags almost always true |
| `const_def_tables` (1918–1922) | `refute_unfold` ThmSetData set + the above | |
| `const_simp_table`/`const_psimp_table` (1929–1935) | `refute_simp`/`refute_psimp` ThmSetData sets + DefnBase userdefs (STDEQNS) | |
| `const_choice_spec_table` (1937–1940) | non-equational `DB.definitions` entries (`DefnBase.constants_of_defn` raising `nonstdform`, DefnBaseCore.sig:19–21) | ⚠ Q13 close-form analog |
| `inductive_intro_table` (1942–1948) | `IndDefLib.rule_induction_map()` (IndDefLib.sig:24–28; keyed by constant, IndDefLib.sml:68–85) + `<stem>_rules`/`_cases` naming (IndDefLib.sml:177–183) | M4; Hol_coreln has **no registry** (CoIndDefLib.sml:163–170) ⚠ Q-M4 |
| `ground_theorem_table` (1950–1953) | `DB.listDB()` (DB.sig:42) | ⚠ Q4 drop? |
| `ersatz_table` (1955–1957) | refuteTheory registry (§3.2) | |
| `typedef_info` (573–593), `inverse_axioms_for_rep_fun` (1963–1972), `optimized_typedef_axioms` (1974–1996) | ⚠ Q-typedef: no central typedef registry in HOL4; restrict M3 to TypeBase types, registration API for raw typedefs | |
| `is_raw_free_datatype`/constructors (596, 965–998) | `TypeBase.fetch`/`constructors_of` (TypeBase.sig:20, 27), ground instantiation via `TypeBasePure.cinst` (TypeBasePure.sig:131) | |
| `is_record_get/update`, record field maps (730–748) | `TypeBase.fields_of` (TypeBase.sig:36), `rcd_fieldinfo = {ty, accessor, fupd}` (TypeBasePure.sig:10), names `recordtype.<ty>.seldef.<fld>[_fupd]` (TypeBasePure.sml:20–23), `is_record_type` (TypeBase.sig:62) | flat records ⇒ no "more"-chain recursion |
| `optimized_record_get/update` (1617–1650) | same TypeBase data | |
| discr/sel synthesis (915–942, 1180–1263) | synthesized, TypeBase recognizers/destructors unpopulated (only optionScript.sml:883–888) | ⚠ Q1 undeclared-Const representation |
| `optimized_case_def` (1589–1615) | `TypeBase.case_def_of`/`nchotomy_of` as semantic reference; construction is term-level | Q6 arg order |
| `is_quot_type` etc. (688–694, 783–806, 1998–2025) | ⚠ no per-type registry (quotient.sml:737, 3543–3575) — Refute registry (§5.2) | M4 |
| `register_codatatype` (641–670) | Refute registry (§5.1); built-ins from `src/coalgebras` | M4 fill, M3 shape |
| `is_well_founded_inductive_pred` (2107–2164), `termination_tacs` (2104) | `TotalDefn.guessR : defn -> term list` + `TotalDefn.proveTotal : tactic -> defn -> defn * thm option`, `WF_TAC`, `termination_ss` (src/num/termination/TotalDefn.sig:10–32) | M4; failure ⇒ unroll (sound) |
| `equational_fun_axioms` (2353–2365) | §2.3 assembly | **M3 core** |
| `card_of_type`/`bounded_*` (1016–1109), `is_finite_type` (1108) | direct port; add `fcpSyntax.dest_int_numeric_type` (src/n-bit/fcpSyntax.sig:10) / `wordsSyntax.dest_dimindex` (src/n-bit/wordsSyntax.sig:139) so `:'a word`/`:'a itself`-style finite types get exact cards (PLAN §3.5) | |
| `s_conj/s_disj/s_betapply/s_let/close_form` (333–356, 944–955, 1122–1178) | direct port over HOL4 term ops | `s_betapply`'s Let/If shortcuts map to `LET`/`COND` |
| `specialize_type`, `eta_expand`, `instantiate_type` (nitpick_util.ML:256–273) | `Term.inst`, `Type.match_type`, `Drule`/`HolKernel` eta utils | |
| numerals `do_numeral` (1666–1696) | `numSyntax.dest_numeral`/`mk_numeral` (src/num/theories/numSyntax.sig:121–122), `intSyntax.int_of_term`/`dest_injected` (src/integer/intSyntax.sig:34–38) | §8 |
| sets: `is_set_type`/`elem_type`/`pseudo_*` (482–536) | collapse — `'a set` is a parse abbreviation for `'a -> bool` (pred_setScript.sml:75); only the fun-type cases survive | simplification |
| `Set.member` (built-in) | `bool$IN`, definitionally `\x f. f x` (boolScript.sml:252–253) | keep built-in (don't unfold) for the Kodkod set rep |
| meta-logic helpers (`Trueprop`, `Logic.*`) | delete / object-level `!`, `==>` | |

---

## 8. nat/int in M3

### 8.1 Isabelle's constant tables (what gets handed to nitpick_kodkod)

`built_in_typed_consts` (397–415) — arity 0 means "translate the bare
constant as a fixed Kodkod relation", 2 means "needs 2 args first":

| Isabelle const @ type (arity) | HOL4 constant (verified) |
|---|---|
| `zero_class.zero : nat` (0) | `num$0` (numSyntax.sml:15) |
| `one_class.one : nat` (0) | numeral `1` = `NUMERAL (BIT1 ZERO)` — no dedicated const; handled by literal path |
| `plus : nat⇒nat⇒nat` (0) | `arithmetic$+` (numSyntax.sml:40) |
| `minus : nat…` (0) | `arithmetic$-` (numSyntax.sml:35) — both cut-off subtraction |
| `times : nat…` (0) | `arithmetic$*` (numSyntax.sml:37) |
| `Rings.divide : nat…` (0) | `arithmetic$DIV` (numSyntax.sml:23); Isabelle also tabulates `mod` via `nitpick_kodkod` built-ins — HOL4 `arithmetic$MOD` (numSyntax.sml:36) |
| `less : nat⇒nat⇒bool` (2) | `prim_rec$<` (numSyntax.sml:16; def prim_recScript.sml:75–77) |
| `less_eq : nat⇒nat⇒bool` (2) | `arithmetic$<=` (numSyntax.sml:32) |
| `of_nat : nat⇒int` (0) | `integer$int_of_num` (integerScript.sml:501, numeral form `&`, 578) |
| `zero/one : int` (0) | int literals via `int_of_num` numerals |
| `plus/minus/times/divide : int…` (0) | `integer$int_add` (Overload `+`, integerScript.sml:529), `int_sub` (557), `int_mul` (531), `int_div` (1989/1992), `int_mod` (2074/2077) |
| `uminus : int⇒int` (0) | `integer$int_neg` (integerScript.sml:497) |
| `less/less_eq : int⇒int⇒bool` (2) | `integer$int_lt` (530), `int_le` (561) |

Plus from `built_in_consts`: `Suc` → `num$SUC` (numSyntax.sml:14),
`nat` (int→nat truncation) → `integer$Num` (integerScript.sml:1887;
overload `num_of_int`, 1891), `nat_gcd`/`nat_lcm` →
`gcd$gcd`/`gcd$lcm` (gcdScript.sml:94, 368; M4).

Set ops relevant to M3 goals over nat/int sets: membership `IN`
(built-in), `FINITE`/`CARD` (ersatz `card'`), the rest (UNION, INTER,
IMAGE, …) are ordinary definitional constants in `pred_setTheory` and
go through the normal unfold/equational path — Nitpick does the same
(only `finite`, `Collect`, `member`, `Id`, `converse`, `trancl`,
`relcomp` are special).

Kodkod side (context, not M3-HOL work): these constants become fixed
tabulated relations (`suc_rel`, `nat_add_rel`, `int_less_rel`, … in
`nitpick_peephole.ML`/`nitpick_kodkod.ML` — see baseline report §1);
the M3 job in `Refute_ModelFinder_HOL` is only to *recognize* them
(`is_built_in_const`) so they are neither unfolded nor axiomatized.

### 8.2 Literals — Isabelle `numeral` vs HOL4 `BIT1/BIT2` numerals

Isabelle: binary literals are `numeral :: num ⇒ 'a` applied to a
`num`-tree; `unfold_defs_in_term` intercepts them (`do_numeral`,
1666–1696, uminus wrapper 1691–1693): for `nat`/`int` (and word/frac
types), `HOLogic.dest_numeral` produces the integer `j` and the term
is replaced by an **internal constant** `Const (numeral_prefix ^
string_of_int j, T)` = `Nitpick.num$<j>` (299) — `j = 1` is left as
is (unfolds to `one`). Downstream, `nitpick_nut`/`nitpick_kodkod` map
`Nitpick.num$j` to the atom for value `j` (or `Unrep` if out of
scope). Non-integer number types re-route through
`of_int (Nitpick.num$j)` (1680–1682).

HOL4: literals are `arithmetic$NUMERAL` applied to a `ZERO`/`BIT1`/
`BIT2` tree — constants `arithmetic$NUMERAL/BIT1/BIT2/ZERO` and
`num$0` (numSyntax.sml:15–39; definitions arithmeticScript.sml:66–91).
Port of `do_numeral`:
- intercept any `NUMERAL t` subterm (and bare `num$0` / `arithmetic$ZERO`)
  with `numSyntax.dest_numeral : term -> Arbnum.num`
  (numSyntax.sig:121–122) → internal numeral marker for `j`;
- int literals: `intSyntax.int_of_term : term -> Arbint.int` /
  `dest_injected` (intSyntax.sig:34–38) handle `&n` and `-&n`
  (`int_neg ∘ int_of_num ∘ NUMERAL`) — the uminus wrapper case
  (1691–1693) maps to `int_neg`;
- **crucially, never unfold `NUMERAL/BIT1/BIT2`** (their definitions
  `BIT1 n = n + (n + SUC 0)` etc., arithmeticScript.sml:82–83, would
  explode into unary arithmetic): add all four to the built-in list so
  `def_of_const` refuses them, exactly as Isabelle keeps
  `numeral` builtin;
- `num_CASE` on literals: covered by the `case_nat_unfold` analog
  (§3.3) plus the literal path; `literal_case` (`bool$literal_case =
  λf x. f x`, boolScript.sml:247–248) appears in HOL4 pattern-matches
  over literals — treat like `Let` (β-reduce; same definition shape).

The internal numeral representation hits open question Q1 (it is
another fabricated constant in Isabelle). Whatever mechanism Q1
selects (reserved vars / IR node), numerals use it too.

### 8.3 Unary encoding scope

M3 is **unary only** (binarize = false everywhere):
`binarize_nat_and_int_in_type/term` (908–913), `unarize_*`
(417–435), `is_word_type`/`is_bit_type` (510–515) port as stubs or
identities; `nat`/`int` cardinality `k` means values `0..k-1` /
`⌈k/2⌉`-window (that policy lives in scope/kodkod modules). The
`is_integer_type` test (508) = `num` or `int`;
`is_integer_like_type` (515) loses the iterator/word summands until
M4.

---

## 9. Open design questions (for the M3 plan)

Ranked; each needs an owner decision or a recorded default.

- **Q1 — Representing fabricated constants.** Isabelle freely builds
  undeclared `Const`s for selectors/discriminators (`Nitpick.sel<n>$C`,
  `Nitpick.is$C`), internal numerals (`Nitpick.num$j`), skolems
  (`Nitpick.sk…`), eval bindings, specialized/unrolled constants. HOL4's
  `mk_thy_const` requires declared constants; declaring them at runtime
  violates the theory-hygiene invariant (PLAN §0.1). Options:
  (a) reserved-prefix **free variables** (`mk_var ("refute$sel0$C", T)`)
  — cheap, works with all term utilities, needs a name-capture
  discipline (goal frees are renamed away from the prefix first);
  (b) a wrapper IR: do the preproc on a HOL-term-with-extras datatype
  — heavyweight, duplicates term utilities;
  (c) genuine constants in a scratch theory — rejected (hygiene).
  Recommendation: (a), with a single smart-constructor module owning
  the naming scheme (port of lines 298–331) and an invariant check.
- **Q2 — Const-table keying.** Isabelle `Symtab` keys on the full
  internal name. HOL4 constant identity is `{Thy, Name}`.
  Recommendation: `KNametab` (precedent: IndDefLib.sml:61); the
  `special_fun`/`wf_cache` pairs `(string * typ)` become
  `(term (*const instance*))` or `({Thy,Name} * hol_type)`.
- **Q3 — Source of definitional equations & precedence.** Isabelle's
  fallback table is raw definition axioms with "`List.last` wins"
  (1413–1415). HOL4 offers *both* raw `DB.definitions` (primitive,
  possibly WFREC-encoded) and `DefnBase` userdefs (clean equations).
  Recommendation: fallback table from DefnBase userdefs first, raw
  definitions only for constants without userdefs; `refute_unfold`
  overrides both. Needs a decision because it changes unfolding
  behavior for TotalDefn functions (raw defs mention `WFREC`).
- **Q4 — `ground_thm_table`.** Port (via `DB.listDB()`, expensive at
  ~every-theorem scale, rebuilt per invocation) or drop the
  `If`-ground-condition optimization (1712–1718) in M3?
  Recommendation: drop; revisit if benchmarks demand.
- **Q5 — Typedef support in M3.** HOL4 has no queryable typedef
  registry (`Typedef.get_info` analog). Options: name-convention
  harvesting of `new_type_definition` artifacts; a registration API;
  or restricting M3 `is_data_type` to TypeBase + registries and
  reporting raw typedefs as unsupported. Recommendation: the latter
  (matches M3 scope; records/datatypes unaffected).
- **Q6 — Case-constant argument order.** HOL4 case constants take the
  scrutinee first (`num_CASE x z s`; TypeBase `case_const_of`), Isabelle
  last. The `case_names` table should store (const, #constructors) and
  the unfold site (1757–1769) must pick args accordingly.
  Mechanical, but worth an explicit conformance test (nested cases,
  partial application — HOL4 partially-applied case constants exist and
  need the same η-expansion path 1759–1760).
- **Q7 — Sets.** No `set` type constructor in HOL4 (pred_setScript.sml:75).
  Decide: keep `IN` built-in (recommended, mirrors `Set.member`) and
  translate `'a -> bool` uniformly; `GSPEC`/set-builder needs an
  unfold lemma (`GSPECIFICATION`) or NOT_SUPPORTED in M3.
- **Q8 — Curried relations.** Isabelle's relational built-ins
  (`Id/converse/trancl/relcomp`, `wf'`'s `acyclic`) are set-of-pairs;
  HOL4's (`Id/relinv/TC/O/WF`) are curried. M3 can treat them as
  ordinary constants; M4 must decide whether to add curried-relation
  Kodkod special-casing and define `refute$acyclic` (e.g.
  `irreflexive (TC r)`; `set_relation$acyclic`,
  src/pred_set/src/set_relationScript.sml:552, is set-of-pairs only).
- **Q9 — `nondefs` source & classification.** Confirm the rule: HOL4
  `DB.axioms` of non-core theories = user nondefs; `new_specification`
  results = choice-spec (§2.5); everything in `DB.definitions` with
  standard form = defs. Edge: `Theory`-level `temp` axioms and
  oracle-tagged theorems — propose: axioms only, ignore tags.
- **Q10 — Descriptions.** HOL4 has `@` (Hilbert choice, `min$@`,
  boolScript.sml:311) but no definite-description `The`. Port
  `is_descr` as `{min$@, refute$safe_The}`; ship an `Eps_psimp` analog
  (from `SELECT_AX`) in `refuteScript`. `?!` unfolds via
  `EXISTS_UNIQUE_DEF` (boolScript.sml:135–138).
- **Q11 — `simp_table` mutability.** Only M4 paths mutate it
  (2263/2267/2322). Keep the ref now (cheap, faithful) or pass
  functionally until M4? Recommendation: keep the ref.
- **Q12 — Registry persistence.** Codatatype/quotient/frac/ersatz
  registries (§5): theory-data-persisted (ThmSetData/ThyDataSexp) vs
  session-only ML refs with built-in seeds. Recommendation: session
  refs in M3 (no user-facing registration yet), revisit at M4 with the
  PLAN §3.4 persistence design.
- **Q13 — Choice-spec close form.** Isabelle recognizes spec props via
  `Choice_Specification.close_form` round-tripping (1541–1560). HOL4
  `new_specification` stores the instantiated property directly;
  proposal: classify by `nonstdform` (§2.5) and skip the round-trip
  equivalence check (its purpose — distinguishing user-restated spec
  axioms — has no HOL4 analog).
- **Q14 — WFREC ersatz.** Whether to ersatz `relation$WFREC`
  (relationScript.sml:1449) à la `wfrec ↦ wfrec'` (Nitpick.thy:196–202).
  If Q3 prefers DefnBase equations, `WFREC` never surfaces in M3 goals;
  recommend: defer, add only if raw-definition unfolding is enabled.
- **Q15 — `min$ind`.** Isabelle models `ind` with `Zero_Rep`/`Suc_Rep`
  pseudo-constructors (988). HOL4's `ind` has no TypeBase entry;
  recommend: unsupported in M3 (occurs in no realistic goal).

---

### Cross-reference: where each §-item lands in the PLAN module map

- §1, §2, §3, §4, §5 recognizers/tables → `Refute_ModelFinder_HOL.sml`.
- §2.4 collector, §2.6 flags → `Refute_ModelFinder_Preproc.sml`.
- §3.3 lemmas, ersatz/registry theory content → `refuteScript.sml`.
- §8 built-in recognition → `Refute_ModelFinder_HOL`; tabulation →
  `Refute_ModelFinder_Kodkod`/`Refute_ModelFinder_Peephole` (M3, separate research).
