# Nitpick_Examples corpus survey — M4 acceptance research

*Date: 2026-07-19.*

*Method: complete read of every file in
`~/.local/opt/Isabelle2025-2/src/HOL/Nitpick_Examples/` — the 14 `.thy`
files listed in `Nitpick_Examples.thy` plus `minipick.ML` (skimmed:
signature, rep type, `kodkod_problem_from_term`, `minipick_expect`).
HOL4 side verified by direct reads/greps of this repository:
`src/HolRefute/selftest.sml` (M3 MF acceptance corpus, lines
7349–7605), `src/HolRefute/Refute_Core.sml` (mf sub-record, lines
71–105 and defaults 152–186), `src/HolRefute/Refute.sig` (updaters),
`src/HolRefute/refuteTableZooScript.sml`, `src/HolRefute/refuteScript.sml`
(rf enum types), and the HOL4 theories cited per claim below
(`relationScript.sml`, `fixedPointScript.sml`, `llistScript.sml`,
`arithmeticScript.sml`, `pred_setScript.sml`, `integerScript.sml`,
`pairScript.sml`, `numScript.sml`, `boolScript.sml`,
`src/quotient/src/quotient.sig`, `src/coretypes/`, `src/rational/`,
`src/IndDef/CoIndDefLib.*`, `Theory.sig` for `new_type_definition`).
Plan context: PLAN.md §4 (M4), PLAN_M3.md §6 (mf config) and §13
(test structure). Nothing below is guessed; per-lemma data is
transcribed from the `.thy` sources.*

## Contents

1. [Corpus overview](#1-corpus-overview)
2. [Per-file inventory (params, per-lemma detail, portability)](#2-per-file-inventory)
3. [M4 feature coverage and recommended acceptance subset](#3-m4-feature-coverage-and-recommended-acceptance-subset)
4. [Option-surface completeness check](#4-option-surface-completeness-check)
5. [Open questions / owner-decision candidates](#5-open-questions--owner-decision-candidates)

### Notation used throughout

- Goals are verbatim from the `.thy` files, with Isabelle symbols
  transliterated: `!`/`?`/`?!` for ∀/∃/∃!, `%` for λ, `==>` for ⟹
  (meta), `-->` for ⟶, `<->` for ⟷, `~` for ¬, `~=` for ≠, `:`/`~:`
  for ∈/∉, `Un`/`Int` for ∪/∩, `<=s`/`<s` for ⊆/⊂, `**` for ×
  (type product), `=>` for ⇒ (function type), `==` for ≡, `!!` for ⋀,
  `^-1` for converse, `^*`/`^+` for rtrancl/trancl, `^^` for funpow,
  `O(...)` untouched. `f(x := y)` is Isabelle function update.
- Options column: only the per-invocation options; the file's
  `nitpick_params` defaults (given per file) always apply underneath.
  `c` = card, `mp` = max_potential, `una`/`bin` = unary_ints /
  binary_ints, `dbox` = dont_box, `dspec` = dont_specialize,
  `dstar` = dont_star_linear_preds, `—` = expect only.
  Multiple invocations of one lemma are separated by ` ¶ `.
- Expect: `g` genuine, `n` none, `p` potential, `qg` quasi_genuine,
  `u` unknown.
- Port class: **A** directly portable (HOL4 types/constants exist —
  named), **B** portable with adaptation (HOL4 analog named),
  **C** not portable / meaningless in HOL4 (reason given).

## 1. Corpus overview

| File | Lines | Lemma lines | nitpick invocations | Expect histogram | Feature areas |
|---|---|---|---|---|---|
| Core_Nits.thy | 932 | 215 | 235 | 91 g / 136 n / 7 p / 1 bare | functional core: HO reps, boxing, quantifier alternation, sets, R^*, The/Eps, undefined, mono (1), destructors |
| Datatype_Nits.thy | 101 | 14 | 17 | 7 g / 9 n | datatypes, per-constructor `max`, FUNPOW, function-in-constructor |
| Hotel_Nits.thy | 59 | 1 | 2 (1 commented) | 2 g | records + inductive_set + typedecl + per-type cards + format/show_consts |
| Induct_Nits.thy | 156 | 21 | 53 | 18 g / 20 n / 12 p / 2 qg | inductive/coinductive; wf / non_wf / unroll / star; specialize interplay |
| Integer_Nits.thy | 239 | 44 | 85 | 18 g / 61 n / 5 p | unary vs binary nat/int, bits, SUM_IMAGE-style set sums |
| Manual_Nits.thy | 470 | 47 | 61 | 37 g / 17 n / 2 p / 1 qg / 1 u | guided tour: skolemization, THE, typedef, quotient, record, real, (co)inductive preds, codata+bisim, boxing, mono, eval, CFG + AA-tree case studies |
| Mini_Nits.thy | 110 | 0 (83 ML checks) | — | none/genuine/unknown at explicit cards | Minipick (total-semantics mini translator), not Nitpick proper |
| Mono_Nits.thy | 204 | 0 (69 ML checks) | — | — | mono calculus unit tests (`const`/`nonconst`/`mono`/`nonmono`) |
| Pattern_Nits.thy | 139 | 21 | 22 | 18 g / 3 n | destroy_constrs: case nests, fun patterns, constructor existentials |
| Record_Nits.thy | 87 | 15 | 16 | 12 g / 3 n | records incl. two levels of record extension |
| Refute_Nits.thy | 1303 | 252 | 261 | 213 g / 47 n | legacy breadth: prop/FOL/HOL, sets, The/Eps/undefined, nat, pairs, typedefs, datatype zoo (mutual/indirect/function-embedding), recursors, records, inductive sets, lfp/gfp, type classes |
| Special_Nits.thy | 171 | 21 | 47 | 10 g / 29 n / 7 p | specialize on/off pairs, bounded existentials, box interplay |
| Tests_Nits.thy | 16 | 0 | — | — | runs `Nitpick_Tests.run_all_tests` (the 22 rep round-trips — already ported in M3) |
| Typedef_Nits.thy | 196 | 36 | 41 | 10 g / 27 n / 3 p | typedefs: user subsets, `undefined`-dependent, cardinality-dependent, Isabelle bootstrap (prod/sum/nat/unit/rat/record) |
| minipick.ML | 435 | — | — | — | standalone translator (S_Rep/R_Rep, total semantics); consumed only by Mini_Nits |

Grand totals: ~700 lemma-level goals, ~840 nitpick invocations.
Isabelle runs each at `timeout = 240`, `max_threads = 1`, MiniSat.

## 2. Per-file inventory

### 2.1 Core_Nits.thy

`nitpick_params [verbose, card = 1-6, unary_ints, max_potential = 0,
sat_solver = MiniSat, max_threads = 1, timeout = 240]`; switched to
`max_potential = 1` for the THE/SOME-over-nat block (L872) and back to
0 at L920.

**Curry in a Hurry** (all `c 1-12`, `n`; feature: HO function reps,
curry/uncurry; Port **B** — `pairTheory.CURRY_DEF`/`UNCURRY`,
`case_prod` = UNCURRY):

- `(%f x y. (curry o case_prod) f x y) = (%f x y. (%x. x) f x y)`
- `(%f p. (case_prod o curry) f p) = (%f p. (%x. x) f p)`
- `case_prod (curry f) = f` ; `curry (case_prod f) = f`
- `case_prod (%x y. f (x, y)) = f`

**Representations** (feature: Func/Opt reps, boxing, sets-as-relations):

- `?f. f = (%x. x) /\ f y = y` — — → n; A
- `(?g. !x. g (f x) = x) --> (!y. ?x. y = f x)` — `c 'a=25, c 'b=24` → g ¶ `c 1-10, mono` → n; **the one `mono`-option lemma in the corpus**; A
- `?f. f = (%x. x) /\ f y ~= y` — `c 1` → g; A
- `P (%x. x)` — `c 1` → g; A
- `{(a::'a**'a, b::'b)}^-1 = {(b, a)}` — `c 1-12` → n; **B** (set-of-pairs converse: HOL4 relations are curried; `relationTheory.inv` or transcribe as pair-set with `IMAGE (\(x,y). (y,x))`)
- `fst (a, b) = a` — `c 1-20` → n; A (`pairTheory.FST`)
- `?P. P = Id` — `c 1-20` → n; **B** (`Id` set-relation → curried `(=)` or `pred_setTheory` pair set)
- `(a::'a=>'b, a) : Id^*` — `c 1-2` → n; B (`relationTheory.RTC`, curried — verified `Inductive RTC`, relationScript.sml:94)
- `(a::'a**'a, a) : Id^* Un {(a, b)}^*` — `c 1-4` → n; B (RTC + union of curried rels `RUNION`)
- `(a, a) : Id` — `c 1-50` → n; `((a::'a, b::'a), (a, b)) : Id` — `c 1-10` → n; B
- `(x::'a**'a) : UNIV` — `c 1-50` → n; A (`pred_setTheory.UNIV`)
- `{} = A - A` — `c 1-100` → n; A (`DIFF`, `EMPTY`)
- `g = Let (A \/ B)` — `c 1` → n ¶ `c 12` → g; A (`boolTheory.LET`)
- `(let a_or_b = A \/ B in a_or_b \/ ~ a_or_b)` — — → n; A
- `A <=s B` — `c 100` → g; `A = {b}` — `c 100` → g; `{a, b} = {b}` — `c 50` → g; A (`SUBSET`, `INSERT`)
- `(a::'a**'a, a::'a**'a) : R` — `c 1` → g ¶ `c 10` → g ¶ `c 5, dbox` → g; **boxing**; B (curried R)
- `f (g::'a=>'a) = x` — `c 3, dbox` → g ¶ `c 8` → g; **boxing**; A
- `f (a, b) = x` — `c 10` → g; `f (a, a) = f (c, d)` — `c 10` → g; A
- `(x::'a) = (%a b c. if c then a else b) x x True` — `c 1-10` → n; A
- `?F. F a b = G a b` — `c 2` → n; A
- `f = case_prod` — `c 2` → g; B (UNCURRY)
- `(A::'a**'a, B::'a**'a) : R ==> (A, B) : R` — `c 15` → n; B
- `(A,B) : R \/ (?C. (A,C) : R /\ (C,B) : R) ==> A = B \/ (A,B) : R \/ (?C. (A,C) : R /\ (C,B) : R)` — `c 1-25` → n; B
- `f = (%x::'a**'b. x)` — `c 8` → g; A

**Quantifiers** (feature: quantifier nesting/alternation, boxed
domains):

- `x = y` — `c 'a=1` → n ¶ `c 'a=100` → g; A
- `!x. x = y` — `c 'a=1` → n ¶ `c 'a=100` → g; A
- `!x::'a => bool. x = y` — `c 'a=1` → g ¶ `c 'a=100` → g; A
- `?x::'a => bool. x = y` — `c 'a=1-15` → n; `?x y::'a => bool. x = y` — `c 1-15` → n; A
- `!x. ?y. f x y = f x (g x)` — `c 1-4` → n; A
- `!u. ?v. !w. ?x. f u v w x = f u (g u) w (h u w)` — `c 1-4` → n; A
- `!u. ?v. !w. ?x. f u v w x = f u (g u w) w (h u)` — `c 3` → g; A
- `!u. ?v. !w. ?x. !y. ?z. f u v w x y z = f u (g u) w (h u w) y (k u w y)` — `c 1-2` → n; A
- same with `(h u w y)` — `c 1-2` → g; same with `(g u w)`+`(h u w)` — `c 1-2` → g; A
- `!u::'a**'b. ?v::'c. !w::'d. ?x::'e**'f. f u v w x = f u (g u) w (h u w)` — `c 1-2` → n; A
- same with `(g u w)`/`(h u)` — `c 1-2, dbox` → g; **boxing**; A
- `!u::'a=>'b. ?v::'c. !w::'d. ?x::'e=>'f. f u v w x = f u (g u) w (h u w)` — `c 1-2, dbox` → n; A
- same with `(g u w)`/`(h u)` — `c 1-2, dbox` → g; A
- `!x. if (!y. x = y) then False else True` — `c 1` → g ¶ `c 2-5` → n; A
- `!x::'a**'b. if (!y. x = y) then False else True` — `c 1` → g ¶ `c 2` → n; A
- `!x. if (?y. x = y) then True else False` — — → n; A
- `(?x::'a. !y. P x y) \/ (?x::'a ** 'a. !y. P y x)` — `c 'a=1` → g; A
- `?x. if x = y then (!y. y = x \/ y ~= x) else (!y. y = (x, x) \/ y ~= (x, x))` — — → n; A (and the `?y.` twin — — → n; A)
- `let x = (!x. P x) in if x then x else ~ x` — — → n; and the `'a ** 'b` twin — — → n; A

**Schematic Variables** (6 `schematic_goal`s, `x = ?x`, `!x. x = ?x`
(g), `?x. x = ?x`, `?x::'a=>'b. x = ?x`, `!x. ?x = ?y`, `?x. ?x = ?y`) —
**C**: HOL4 has no schematic goals; Nitpick's special treatment of
schematics (existential reading) has no HOL4 counterpart.

**Known Constants**:

- `x == Pure.all ==> False` — `c 1` → g ¶ `c 1, box "('a => prop) => prop"` → g ¶ `c 6` → g; **C** (Pure metalogic; note: only example of explicit `box "<type>"` syntax)
- `!!x. f x y = f x y` — — → n; `!!x. f x y = f y x` — — → g; **B** (⋀ = plain ∀ in HOL4)
- `Pure.all (%x. Trueprop (f x y = f x y)) == Trueprop True` — — → n; ditto `== Trueprop False` — → g; C (metalogic)
- `I = (%x. x) ==> Pure.all P == Pure.all (%x. P (I x))` — — → n; C
- `x == (==) ==> False` — `c 1` → g; C
- `P x == P x` — `c 1-10` → n; `P x == Q x ==> P x = Q x` — `c 1-10` → n; `P x = Q x ==> P x == Q x` — `c 1-10` → n; B (≡ collapses to =)
- `x == (==>) ==> False` — — → g; C
- `I == (%x. x) ==> ((==>) x) == (%y. ((==>) x (I y)))` — — → n; C
- `P x ==> P x` — `c 1-10` → n; A
- `True ==> True` / `False ==> True` / `False ==> False` — — → n; `True ==> False` — — → g; A
- `x = Not` — — → g; `I = (%x. x) ==> Not = (%x. Not (I x))` — — → n; A (`$~`)
- `x = True` — — → g; `x = False` — — → g; A
- `x = undefined` — — → g; `(False, ()) = undefined ==> ((), False) = undefined` — — → g; `undefined = undefined` — — → n; `f undefined = f undefined` — — → n; `f undefined = g undefined` — `c 33` → g; `?!x. x = undefined` — `c 15` → n; **B** — `undefined` ↦ HOL4 `ARB` (unspecified constant, boolScript.sml:245 `new_constant("ARB",alpha)`); `()`/unit ↦ `oneTheory.one`
- `x = All ==> False` — `c 1, dbox` → g; `!x. f x y = f x y` — — → n; `!x. f x y = f y x` — — → g; `All (%x. f x y = f x y) = True` — — → n; `All (%x. f x y = f x y) = False` — — → g; A (`$!`)
- `x = Ex ==> False` — `c 1, dbox` → g; `?x. f x y = f x y` — — → n; `?x. f x y = f y x` — — → n; `Ex (...) = True/False` family (4 lemmas) — — → n/n/g/n; `I = (%x. x) ==> Ex P = Ex (%x. P (I x))` — — → n; A (`$?`)
- equality axioms: `x = y ==> y = x`, `x = y ==> f x = f y`, `x = y /\ y = z ==> x = z` — — → n; A
- `I = (%x. x) ==> (/\) = (%x. (/\) (I x))` (+ eta twin) — — → n; `(a /\ b) = (~ (~ a \/ ~ b))` — — → n; `a /\ b ==> a` / `==> b` — — → n; `(-->)` eta pair — — → n; A
- `((if a then b else c) = d) = ((a --> (b = d)) /\ (~ a --> (c = d)))` — — → n; A (`COND`)
- `(if a then b else c) = (THE d. (a --> (d = b)) /\ (~ a --> (d = c)))` — — → n; **C** (`The` — no definite-description operator in HOL4; see §5 Q3)
- `fst`/`snd` family, 10 lemmas over `'a`, `'a=>'b`, `'a**'b` argument types + `I = (%x. x) ==> fst = (%x. fst (I x))` + `fst (x, y) = snd (y, x)` — — → n each; A (`FST`/`SND`)
- `(x, x) : Id`, `(x, y) : Id ==> x = y`, `I = ... ==> Id = {x. I x : Id}` — — → n; B (as above)
- `{} = {x. False}` — — → n; `x : {}` — — → g; `{a, b} = {b}` — — → g; `{a, b} ~= {b}` — — → g; `{a} = {b}` — — → g; `{a} ~= {b}` — — → g; `{a, b, c} = {c, b, a}` — — → n; A (GSPEC/INSERT)
- `UNIV = {x. True}` — — → n; `x : UNIV <-> True` — — → n; `x ~: UNIV` — — → g; `I = ... ==> (:) = (%x. ((:) (I x)))` — — → n; A/B (∈ = `IN`)
- `insert = (%x y. insert x (y Un y))` — — → n; A (INSERT/UNION)
- `I = ... ==> trancl = (%x. trancl (I x))` — `c 1-2` → n; `rtrancl = (%x. rtrancl x Un {(y, y)})` — `c 1-3` → n; `(x, x) : rtrancl {(y, y)}` — — → n; `((x, x), (x, x)) : rtrancl {}` — `c 1-5` → n; **B** (`TC`/`RTC` curried, relationScript.sml:77/94)
- `(Un)`/`(Int)` eta + membership lemmas (6) — `c 1-5` or — → n; `x : ((A::'a set) - B) <-> x : A /\ x ~: B` — `c 1-5` → n; A
- `(<s)` eta, `A <s B ==> ...`, `A <=s B ==> ...`, `A <=s B ==> A <s B` (g at `c 5`), `A <s B ==> A <=s B` (n) — A (`PSUBSET`/`SUBSET`)
- `uminus` eta on sets — `c 1-7` → n; `A Un - A = UNIV` — — → n; `A Int - A = {}` — — → n; `A = -(A::'a set)` — `c 'a=10` → g; A (`COMPL`)
- `finite A` — — → n (!); `finite A ==> finite B` — — → n; `All finite` — — → n; **B** (`pred_setTheory.FINITE`; verdict-none relies on the `finite'` ersatz — M4 must reproduce)

**The and Eps** (feature: `safe_The`, SELECT; `The`-goals **C** in
HOL4 — no definite description; `Eps`-goals **A** via `$@`/`SELECT`):

- `x = The` — `c 5` → g; `?x. x = The` — `c 1-3` → (no expect); `P x /\ (!y. P y --> y = x) --> The P = x` — — → n; `P x /\ P y /\ x ~= y --> The P = z` — — → g; `P x /\ P y /\ x ~= y --> The P = x \/ The P = y` — `c 2` → n ¶ `c 3-5` → g; `P x ==> P (The P)` — `c 1-2` → n ¶ `c 8` → g; `(!x. ~ P x) --> The P = y` — — → g; `I = ... ==> The = (%x. The (I x))` — `c 1-5` → n; all C
- `x = Eps` — `c 5` → g; `?x. x = Eps` — `c 1-3` → n; `P x /\ (!y. P y --> y = x) --> Eps P = x` — — → n; `P x /\ P y /\ x ~= y --> Eps P = z` — — → g; `P x ==> P (Eps P)` — `c 1-8` → n; `!x. ~ P x --> Eps P = y` — — → g; `P (Eps P)` — — → g; `Eps (%x. x : P) : (P::nat set)` — — → g; `~ P (Eps P)` — — → g; `~ (P::nat => bool) (Eps P)` — — → g; `P ~= bot ==> P (Eps P)` — — → n; nat twin — — → n; all A
- `P (The P)` / nat twin / negations / `The P ~= x` / nat twin / `P x ==> P (The P)` / nat twin — — → g each; C
- `P = {x} ==> (THE x. x : P) : P` — — → n; nat twin — — → n; C
- `consts Q :: 'a` block (12 lemmas repeating the Eps/The patterns
  with an unspecified constant `Q`, incl. the noted-unfortunate
  `(Q::nat=>bool) (Eps Q)` — — → n): Eps ones **B** (declare a HOL4
  constant via `new_constant`), The ones C
- `Q = (%x::'a. x = a) ==> (Q::'a => bool) (The Q)` — — → n; nat twin — — → n; C

**THE/SOME over nat, `max_potential = 1`** (feature: **potential
verdicts**, unary nat):

- `(THE j. j > Suc 2 /\ j <= 3) ~= 0` — `c nat=2` → p ¶ `c nat=6` → p ("unfortunate"); C
- `(THE j. j > Suc 2 /\ j <= 4) = x ==> x ~= 0` — `c nat=2` → p ¶ `c nat=6` → n; C
- `(THE j. j > Suc 2 /\ j <= 4) = x ==> x = 4` — `c nat=2` → p ¶ `c nat=6` → n; C
- `(THE j. j > Suc 2 /\ j <= 5) = x ==> x = 4` — `c nat=6` → g; `... ==> x = 4 \/ x = 5` — `c nat=6` → g; C
- `(SOME j. j > Suc 2 /\ j <= 3) ~= 0` — `c nat=2` → p ¶ `c nat=6` → g; **A** (`@j. ...` over `num`)
- `(SOME j. j > Suc 2 /\ j <= 4) = x ==> x ~= 0` — `c nat=2` → p ¶ `c nat=6` → n; A
- `(SOME j. j > Suc 2 /\ j <= 4) = x ==> x = 4` — `c nat=2` → p ¶ `c nat=6` → n; A
- `(SOME j. j > Suc 2 /\ j <= 5) = x ==> x = 4` — `c nat=6` → g; A
- `(SOME j. j > Suc 2 /\ j <= 5) = x ==> x = 4 \/ x = 5` — `c nat=6` → n; A

**Destructors and Recursors**:

- `(x::'a) = (case True of True => x | False => x)` — `c 2` → n; A
- `x = (case (x, y) of (x', y') => x')` — — → n; A (`pair_CASE`)

### 2.2 Datatype_Nits.thy

`nitpick_params [verbose, card = 1-8, max_potential = 0, MiniSat,
max_threads = 1, timeout = 240]`. Definitions: 16-constructor enum
`nibble`, `primrec rot` (cyclic successor), `datatype ('a,'b) pd = Pd
"'a ** 'b"` with `fs`/`sn` projections, `datatype ('a,'b) fn = Fn "'a
=> 'b"` with `app`.

| Goal | Options | E | Feature | Port |
|---|---|---|---|---|
| `rot n ~= n` | `c 1-8,16, verbose` | n | 16-enum, primrec | **A** (`Datatype`/`EnumType`; `Define`) |
| `rot Nibble2 ~= Nibble3` | `c 1` ¶ `c 2, max Nibble4 = 0` ¶ `c 2, max Nibble2 = 0` | n ¶ g ¶ n | **per-constructor `max`** (mf `max` field) | A |
| `(rot ^^ 15) n ~= n` | `c 17` | n | FUNPOW | **A** (`arithmeticTheory.FUNPOW`, arithmeticScript.sml:214) |
| `(rot ^^ 15) n = n` | `c 17` | g | FUNPOW | A |
| `(rot ^^ 16) n = n` | `c 17` | n | FUNPOW | A |
| `fs (Pd p) = fst p` | `c 12` | n | wrapped pair, fun-pattern | A |
| `fs (Pd p) = snd p` | — | g | | A |
| `sn (Pd p) = snd p` | `c 12` | n | | A |
| `sn (Pd p) = fst p` | — | g | | A |
| `fs (Pd ((a, b), (c, d))) = (a, b)` | — | n | nested pairs | A |
| `fs (Pd ((a, b), (c, d))) = (c, d)` | — | g | | A |
| `app (Fn g) y = g y` | — | n | **function inside constructor** (FunBox-relevant) | A (HOL4 `Datatype` allows `Fn ('a -> 'b)`) |
| `app (Fn g) y = g' y` | — | g | | A |
| `app (Fn g) y = g y'` | — | g | | A |

### 2.3 Hotel_Nits.thy

`nitpick_params [verbose, max_potential = 0, MiniSat, max_threads = 1,
timeout = 240]`. Definitions: `typedecl guest/key/room`; `record state`
with 7 fields (`owns : room => guest option`, `currk`, `issued : key
set`, `cards : guest => keycard set`, `roomk`, `isin : room => guest
set`, `safe : room => bool`); `inductive_set reach : state set` with 4
rules (init/check_in/enter_room/exit_room; enter_room carries the
deliberately planted bug — a cancelled `k' = currk s r` conjunct).

One theorem:

- `s : reach ==> safe s r ==> g : isin s r ==> owns s r = Some g`
  — `c room=1, c guest=2, c "guest option"=3, c key=4, c state=6,
  show_consts, format = 2` → **g** (a second, cards-only invocation is
  commented out as "slow").
  Features: records with function/set fields, non-wf inductive set
  (unrolling), per-type cards incl. a *compound* type (`guest
  option`) and the record type itself, `show_consts`, `format`.
  Port: **B** — `typedecl` ↦ HOL4 type variables or `new_type`;
  `record` ↦ HOL4 record `Datatype`; `inductive_set` ↦ `Hol_reln`
  (curried predicate over the state record); `(currk s)(r := k)` ↦
  `combinTheory.UPDATE` (`(r =+ k) (currk s)`); `inj initk` ↦
  `ONE_ONE`/`INJ`; `range initk` ↦ `IMAGE initk UNIV`; `option` ↦
  `optionTheory`. All ingredients exist; see §5 Q1 for the port/skip
  decision.

### 2.4 Induct_Nits.thy

`nitpick_params [verbose, card = 1-8, unary_ints, MiniSat,
max_threads = 1, timeout = 240]` — note `max_potential` stays at its
default 1, so `p` verdicts are expected outcomes here. Definitions:
`inductive p1` (`p1 0`, `p1 n ==> p1 (n+2)`); `coinductive q1` (same
rules); `inductive p2` (`p2 n ==> p2 n`); `coinductive q2` (same);
mutual `inductive p3 p4` / `coinductive q3 q4` (even/odd via Suc).

All Port **B**: `Hol_reln` / `CoIndDefLib.Hol_coreln` (verified
`src/IndDef/CoIndDefLib.sml`); `bot`/`top` on `nat => bool` ↦
`\n. F` / `\n. T` (or `EMPTY`/`UNIV` under set syntax); `inf`/`sup` ↦
pointwise `/\`/`\/` (`RINTER`/`RUNION` names exist in relationTheory
for binary case; for unary predicates spell out). M3 currently
*refuses* all of these (`Refute_ModelFinder.sml:118` "inductive
predicate ...: unsupported until M4") — this file is the core M4
wf/unroll/star acceptance set.

| Goal | Options | E | Feature |
|---|---|---|---|
| `p1 = q1` | — ¶ `wf` ¶ `non_wf` ¶ `non_wf, dstar` | n ×4 | wf detection, unroll, star |
| `p1 ~= q1` | — ¶ `wf` ¶ `non_wf` ¶ `non_wf, dstar` | p ×4 | potential on pred equality |
| `p1 (n - 2) ==> p1 n` | — ¶ `non_wf` ¶ `non_wf, dstar` | g ×3 | linear pred, star trick |
| `q1 (n - 2) ==> q1 n` | — ¶ `non_wf` ¶ `non_wf, dstar` | g ×3 | coinductive |
| `p2 = bot` | — ¶ `dstar` | n ×2 | empty lfp |
| `q2 = bot` | — ¶ `dstar` ¶ `wf` | g, g, **qg** | gfp ≠ lfp; **wf-override degrades verdict to quasi_genuine** |
| `p2 = top` | — ¶ `dstar` | g ×2 | |
| `q2 = top` | — ¶ `dstar` ¶ `wf` | n, n, **qg** | |
| `p2 = q2` | — ¶ `dstar` | g ×2 | |
| `p2 n` | — ¶ `dstar` ¶ `dspec` | g ×3 | specialize interplay |
| `q2 n` | — ¶ `dstar` | n ×2 | |
| `~ p2 n` | — ¶ `dstar` | n ×2 | |
| `~ q2 n` | — ¶ `dstar` ¶ `dspec` | g ×3 | |
| `p3 = q3` / `p4 = q4` | — ¶ `non_wf` | n ×2 each | mutual induction/coinduction |
| `p3 = top - p4` / `q3 = top - q4` | — ¶ `non_wf` | n ×2 each | complement of mutual preds |
| `inf p3 q4 ~= bot` / `inf q3 p4 ~= bot` | — ¶ `non_wf` | p ×2 each | essentially-existential over nat |
| `sup p3 q4 ~= top` / `sup q3 p4 ~= top` | — ¶ `non_wf` | p ×2 each | |

### 2.5 Integer_Nits.thy

`nitpick_params [verbose, card = 1-5, bits = 1,2,3,4,6, MiniSat,
max_threads = 1, timeout = 240]`. Every arithmetic lemma is run twice:
`nitpick [unary_ints, expect = X]` then `nitpick [binary_ints, expect
= X]` — the file *is* the binary-ints acceptance suite. Port: all
**A** — `num` (`SUC`, `+`, `-`, `*`, `DIV`, `<`, `<=`) and
`integerTheory int` (`int_add` etc., `&` = int_of_num, `Num`
verified at integerScript.sml:1887).

nat block (each ¶ = una then bin, same expect unless split):

- `Suc x = x + 1` → n; `x < Suc x` → n; `x + y >= (x::nat)` → n;
  `y ~= 0 ==> x + y > (x::nat)` → n; `x + y = y + (x::nat)` → n;
  `x > y ==> x - y ~= (0::nat)` → n; `x <= y ==> x - y = (0::nat)` → n;
  `x - (0::nat) = x` → n; `[|x ~= 0; y ~= 0|] ==> x * y ~= (0::nat)` → n;
  `0 * y = (0::nat)` → n; `y * 0 = (0::nat)` → n;
  `[|x ~= 0; y ~= 0|] ==> x * y >= (x::nat)` → n; `... >= (y::nat)` → n
- `x * y div y = (x::nat)` → **g** (both); `y ~= 0 ==> x * y div y =
  (x::nat)` → n (both)
- `5 * 55 < (260::nat)` → n (una) ¶ n (bin) ¶ **g** with `bin,
  bits = 9` (overflow behaviour is *expected*: 260 ≥ 2^8 wraps)
- `nat (of_nat n) = n` → n (both) — HOL4 `Num (&n) = n`

int block (same ¶ discipline):

- `x + y >= (x::int)` → **g**; `[|x >= 0; y >= 0|] ==> x + y >=
  (0::int)` → n; `y >= 0 ==> x + y >= (x::int)` → n; `x >= 0 ==> x +
  y >= (y::int)` → n; `x >= 0 ==> x + y >= (x::int)` → **g**;
  `[|x <= 0; y <= 0|] ==> x + y <= (0::int)` → n;
  `y ~= 0 ==> x + y > (x::int)` → **g**; `x + y = y + (x::int)` → n;
  `x > y ==> x - y ~= (0::int)` → n; `x <= y ==> x - y = (0::int)` →
  **g**; `x - (0::int) = x` → n; `[|x ~= 0; y ~= 0|] ==> x * y ~=
  (0::int)` → n; `0 * y = (0::int)` → n; `y * 0 = (0::int)` → n;
  `[|x ~= 0; y ~= 0|] ==> x * y >= (x::int)` → **g**; `... >=
  (y::int)` → **g**; `x * y div y = (x::int)` → **g**
- `y ~= 0 ==> x * y div y = (x::int)` → n (una) ¶ n with `bin, c 1-4,
  bits = 1-4`
- `(x * y < 0) <-> (x > 0 /\ y < 0) \/ (x < 0 /\ y > (0::int))` → n
- `-5 * 55 > (-260::int)` → n ¶ n ¶ **g** with `bin, bits = 9`
- `nat (of_nat n) = n` (duplicate) → n

`datatype tree = Null | Node nat tree tree` + `primrec labels` (set of
labels) block — Port **B** (`pred_setTheory.SUM_IMAGE`/`SIGMA` for
`∑`, verified pred_setScript.sml:5917; `CARD`):

- `labels (Node x t u) ~= labels (Node y v w)` — — → **p** ("unfortunate")
- `labels (Node x t u) ~= {}` — — → n
- `card (labels t) > 0` — — → **p** ("unfortunate")
- `(SUM n : labels t. n + 2) >= 2` — — → **p** ("unfortunate")
- `t ~= Null ==> (SUM n : labels t. n + 2) >= 2` — — → **p** ("unfortunate")
- `(SUM i : labels (Node x t u). f i::nat) = f x + (SUM i : labels t. f i) + (SUM i : labels u. f i)` — — → **p** ("unfortunate")

### 2.6 Manual_Nits.thy

`nitpick_params [MiniSat, max_threads = 1, timeout = 240]` (§2; card
defaults to 1–10, `max_potential` default 1); §3 case studies add
`max_potential = 0`. Imports `HOL.Real` and
`HOL-Library.Quotient_Product`.

§2 tour:

| Goal | Options | E | Feature | Port |
|---|---|---|---|---|
| `P <-> Q` | — ¶ — 1 ¶ — 2 | g ×3 | propositional; subgoal selection | A (subgoal selection C — HOL4 tactic applies to one goal) |
| `x : A ==> (THE y. y : A) : A` | `verbose` | g | THE + type var | **C** (The) |
| same | `show_consts` ¶ `dspec, show_consts` | g ×2 | specialization + show_consts | C |
| `?!x. x : A ==> (THE y. y : A) : A` | — ¶ `c 'a=1-50` | n ×2 | THE sound case | C |
| `?g. !x. g (f x) = x ==> !y. ?x. y = f x` | — | g | **skolemization** | A |
| `?x. !f. f x = x` | — | g | skolem under ∀ | A |
| `refl r ==> sym r` | — | g | set-relations | B (`relationTheory.reflexive/symmetric` curried, relationScript.sml:21–36) |
| `[|i <= j; n <= (m::int)|] ==> i * n + j * m <= i * m + j * n` | — ¶ `bin, bits = 16` | g ×2 | int, **bits=16** | A |
| `!n. Suc n ~= n ==> P` | `c nat=100` | **p** | infinite-axiom potential | A |
| `P Suc` | — | n | underspecified rep (Opt) | A |
| `P ((+)::nat=>nat=>nat)` | `c nat=1` ¶ `c nat=2` | g ¶ n | tabulated + | A |
| `hd (xs @ [y, y]) = hd xs` | — ¶ `show_consts, show_types` | g ×2 | lists | A (`HD`, `APPEND`) |
| `[|length xs = 1; length ys = 1|] ==> xs = ys` | `show_types` | g | lists | A (`LENGTH`) |
| `[|A : X; B : X|] ==> c : X` (over `typedef three = {0,1,2}`) | `show_types` | g | **typedef** + defined abs-values | B (`new_type_definition`, Theory.sig:105; `A == Abs_three 0` etc. as `new_definition`s) |
| `add x y = add x x` (over `quotient_type my_int = "nat ** nat" / my_int_rel`) | `show_types` | g | **quotient** | B (`quotientLib.define_quotient_types`, quotient.sig:294) |
| same, after registering a term postprocessor | `show_types` | (no expect) | model-output postprocessor API | B (Refute term-postprocessor registry, PLAN §3.4) |
| `Xcoord (p::point) = Xcoord (q::point)` (record, 2 int fields) | `show_types` | g | records | A |
| `4 * x + 3 * (y::real) ~= 1 / 2` | `show_types` | g | **real via Frac ersatz** | B (`realTheory`; needs the M4 Frac representation) |
| `?n. even n /\ even (Suc n)` (`inductive even`) | `c nat=50, una, verbose` | **p** | essentially-existential over unrolled pred | B (Hol_reln) |
| `?n <= 49. even n /\ even (Suc n)` | `c nat=50, una` | g | bounded ∃ ⇒ genuine | B |
| `?n : {0, 2, 4, 6, 8}. ~ even' n` (`even'` with `m + n` rule) | `c nat=10, una, verbose, show_consts` | g | non-wf pred, unroll | B |
| `even' (n - 2) ==> even' n` | `c nat=10, show_consts` | g | | B |
| `nats = (%n. n : {0, 1, 2, 3, 4})` (`coinductive nats`) | `c nat=10, show_consts` | g | **coinductive pred** | B (Hol_coreln) |
| `odd n ==> odd (n - 2)` (`inductive odd` depending on `even`) | `c nat=4, show_consts` | g | pred depending on pred | B |
| `xs ~= LCons a xs` (`codatatype 'a llist`) | — | g | **codatatype** | **B** (`llistTheory` LNIL/LCONS verified llistScript.sml:121–124; `register_codatatype`) |
| `[|xs = LCons a xs; ys = iterates (%b. a) b|] ==> xs = ys` | `verbose` | g | corecursion (`iterates`) | B (`LUNFOLD` verified llistScript.sml:367; no direct `iterates` — define or use `LUNFOLD (\a. SOME (f a, a))`) |
| `[|xs = LCons a xs; ys = LCons a ys|] ==> xs = ys` | `bisim_depth = -1, show_types` ¶ `c 1-5` | **qg** ¶ n | **bisim_depth**, bisimilarity axiom | B |
| `~ loose t 0 ==> subst1 s t = t` (λ-calculus `tm`, de Bruijn) | `verbose` ¶ `eval = "subst1 s t"` | g ×2 | **boxing** (fun arg under datatype), **eval** | A (`Datatype`; `Define`; core `evals`) |
| `~ loose t 0 ==> subst2 s t = t` (correct lift) | `c 1-5` | n | | A |
| `length xs = length ys ==> rev (zip xs ys) = zip xs (rev ys)` | `verbose` | g | **scope monotonicity narrative** | A (`REVERSE`, `ZIP`) |
| `?g. !x::'b. g (f x) = x ==> !y::'a. ?x. y = f x` | `mono` ¶ — | n ¶ g | **mono option: unsound finitization demo** | A |
| `n : reach ==> 2 dvd n` (`inductive_set reach` over nat: 4, 3n+1, n+2 rules) | (after induct+auto) `c 1-4, bits = 1-4` → n; (after thin_tac) — → g | n/g | inductive-strengthening workflow | B (`Hol_reln`, `divides`; the *tactic workflow* is manual — port as two separate goals) |
| `n : reach ==> 2 dvd n /\ n ~= 0` | ditto | n/g | | B |

§3.1 context-free grammar (datatype `alphabet = a | b`,
`inductive_set` S/A/B families over `alphabet list`; Port B —
Hol_reln over lists, `LENGTH (FILTER (\x. x = a) w)` for
`length [x <- w. x = a]`):

- `S1_sound: w : S1 --> length [x <- w. x = a] = length [x <- w. x = b]` — — → g
- `S2_sound` (same statement over S2) — — → g
- `S3_sound` — `c 1-5` → n; `S3_complete` (converse) — — → g
- `S4_sound` — `c 1-5` → n; `S4_complete` — `c 1-5` → n
- `S4_A4_B4_sound_and_complete` (3-part conjunction) — `c 1-5` → n

§3.2 AA trees (`datatype 'a aa_tree = Lam | N "'a::linorder" nat
"'a aa_tree" "'a aa_tree"`; `data`(= `undefined` on Λ), `dataset`,
`level`, `left`, `right`, `fun wf/skew/split`, `insort1` (bugged: skew
∘ split omitted), `insort2`; Port **B** — `linorder` class constraint
must be dropped: use `num` payload or explicit order; `undefined` ↦
`ARB`):

- `dataset_skew_split: dataset (skew t) = dataset t` & `dataset (split t) = dataset t` — `c 1-5` → n
- `wf_skew_split: wf t ==> skew t = t` & `wf t ==> split t = t` — `c 1-5` → n
- `wf_insort1: wf t ==> wf (insort1 t x)` — — → g
- `wf_insort1_nat: wf t ==> wf (insort1 t (x::nat))` — `eval = "insort1 t x"` → g (**eval** on display)
- `wf_insort2: wf t ==> wf (insort2 t x)` — `c 1-5` → n
- `dataset_insort2: dataset (insort2 t x) = {x} Un dataset t` — `c 1-5` → n

### 2.7 Mini_Nits.thy

`nitpick_params [verbose, MiniSat, max_threads = 1, total_consts =
smart]`. Not lemmas: 83 `ML` lines calling
`Minipick.minipick_expect` = `none`/`genuine`/`unknown` at an explicit
single cardinality (1, 2, 3 or 4), e.g. `genuine 1 ‹x = Not›`,
`none 4 ‹{a} = {a, a}›`, `genuine 2 ‹{(a, b), (b, c)}^+ = {(a, b),
(a, c), (b, c)}›`, `none 2 ‹(!x. f x = fst x) --> f ((x, z), y) = (x,
z)›`, `none 4 ‹f = (%x. f x)›`. Exercises: bool/fun/prod/set kernel,
trancl, exact-card verdicts under Minipick's *total* (two-valued)
semantics (`R_Rep`), which deliberately differs from Nitpick's
three-valued one — `expect` values here are **not** Nitpick verdicts.
Port: **C as a tool** (Minipick is a second, independent translator;
we are not porting it). The *goals* are all class A, and a handful are
worth harvesting as exact-card MF cases (§3). `Tests_Nits.thy` (runs
`Nitpick_Tests.run_all_tests` iff `KODKODI` set) is already covered:
M3 ported the 22 representation round-trips
(selftest.sml:3390 comment block, `mf-kodkod-translation.kki`).

### 2.8 Mono_Nits.thy

No `nitpick_params`, no lemmas. Builds a bare `hol_context`
(`specialize = false`, `star_linear_preds = false`, `binary_ints =
SOME false`, `tac_timeout = 1.0`) and defines four ML checkers over
`Nitpick_Mono.formulas_monotonic`:

- `mono t` / `nonmono t` — is the formula monotonic in `'a`;
- `const t` / `nonconst t` — is `dummyP = t ==> False` monotonic
  (i.e. is the *term* constructive in the mtype calculus).

69 assertions: 48 `const` (e.g. `A::('a=>'b)`, `(A::'a set) = A`,
`(%x::'a set. a : x)`, `{{a::'a}} = C`, `A Un (B::'a set)`, `finite
(A::'a set)`, `[A Un (B::'a set)] = [C]`, `p = (%x y. P x \/ ~ Q y)`,
`!a::'a. P a`, ...), 6 `nonconst` (`!P (a::'a). P a`, `THE x::'a. P
x`, `SOME x::'a. P x`, `(%A B x::'a. A x \/ B x) = myunion`,
`(%x::'a. False) = (%x::'a. True)`, plus a HO ∀-formula), 13 `mono`
(e.g. `Q (!x::'a set. P x)`, `{a} = {b::'a}`, `~ (!x::'a. P x)`,
`myall P = (P = (%x::'a. True))`), 2 `nonmono` (`A = (%x::'a. True)
/\ A = (%x. False)`, and the HO ∀-formula positive). The commented
tail is a whole-theory mono screening harness (AFP theories).

**Equivalent HOL4 test**: a JVM-free unit block in `selftest.sml`
calling the M4 `Refute_ModelFinder_Mono` entry point directly —
`formulas_monotonic`-analog on HOL terms with `alpha` as the pinned
type — asserting the same 69 verdicts (terms are all expressible:
sets as `'a -> bool`, lists, `THE`→ omit or replace by `@`; `myunion`/
`myall` are just free variables). This is the natural
`Refute_ModelFinder_Mono` correctness suite and needs no Kodkodi.
The two `THE`-containing cases: replace `THE` with `@` (Eps is also
`nonconst`) or drop.

### 2.9 Pattern_Nits.thy

`nitpick_params [verbose, card = 8, max_potential = 0, MiniSat,
max_threads = 1, timeout = 240]`. Feature: `destroy_constrs`
(M3-live already). All Port **A** (unit/bool/pair/nat/option/list
cases; `Define` with patterns, incl. non-exhaustive `f7`).

- `x = (case u of () => y)` → g; `x = (case b of True => x | False => y)` → g; `x = (case p of (x, y) => y)` → g; `x = (case n of 0 => x | Suc n => n)` → g; `x = (case opt of None => x | Some y => y)` → g; `x = (case xs of [] => x | y # ys => y)` → g — all bare `nitpick [expect = genuine]`
- 4-level nested case (`xs`/`ys`/`option`/pair) → g
- `x = f1 y u` (`f1 x () = x`) → g; `x = f2 x y b` (bool patterns) → g; `x = f3 p` (pair pattern) → g; `x = f4 x n` (nat patterns) → g; `x = f5 x opt` → g; `x = f6 x xs` → g; `x = f7 x xs` (`f7 _ (y # Some (a, b) # zs) = b` etc., non-exhaustive) → g
- `u = ()` → n; `?y. (b::bool) = y` → n; `?x y. p = (x, y)` → n
- `?x. n = Suc x` → g; `?y. x = Some y` → g; `?y ys. xs = y # ys` → g; `?y a b zs. x = y # Some (a, b) # zs` → g

### 2.10 Record_Nits.thy

`nitpick_params [verbose, card = 1-6, max_potential = 0, MiniSat,
max_threads = 1, timeout = 240]`. `record point2d = xc :: int, yc ::
int`; `record point3d = point2d + zc :: int`; `record point4d =
point3d + wc :: int`. Port: point2d **A** (HOL4 record `Datatype`,
`p with <| xc := x |>`); point3d/point4d **B** — HOL4 records have no
extension/inheritance; port as independent flat 3- and 4-field
records (verdicts unaffected; Isabelle's `_ext` typedef scheme is what
is really being exercised, which HOL4 lacks — noted in §5 Q4).

- `(|xc = x, yc = y|) = p(|xc := x, yc := y|)` → n; `... = p(|xc := x|)` → g; `p(|xc := x, yc := y|) ~= p` → g; `p(|xc := x, yc := y|) = p` → g
- `(|xc, yc, zc|) = p(|xc := x, yc := y, zc := z|)` → n; `... = p(|xc := x|)` → g; `... = p(|zc := z|)` → g; `p(|xc, yc, zc updates|) ~= p` → g; `... = p` → g
- `(|xc, yc, zc, wc|) = p(|all four := |)` → n; `... = p(|xc := x|)` → g; `... = p(|zc := z|)` → g; `... = p(|wc := w|)` → g; `p(|all four|) ~= p` → g; `... = p` → g

### 2.11 Refute_Nits.thy

`nitpick_params [verbose, card = 1-6, max_potential = 0, MiniSat,
max_threads = 1, timeout = 240]`. 252 lemmas; unless an options cell
is shown, invocations are bare `nitpick [expect = X]`.

- Header: `P /\ Q` — (after `rule conjI`) subgoal 1 → g, subgoal 2 →
  g, — → g, `c 5` → g, `sat_solver = SAT4J` subgoal 2 → g — the one
  explicit **SAT4J** pin; A (subgoal selection C).

**Propositional** (all A): `True` → n; `False` → g; `P` → g; `~ P` →
g; `P /\ Q` → g; `P \/ Q` → g; `P --> Q` → g; `(P::bool) = Q` → g;
`(P \/ Q) --> (P /\ Q)` → g.

**Predicate logic** (A): `P x y z` → g; `P x y --> P y x` → g;
`P (f (f x)) --> P x --> P (f x)` → g.

**Equality** (A): `P = True` → g; `P = False` → g; `x = y` → g; `f x
= g x` → g; `(f::'a=>'b) = g` → g; `(f::('d=>'d)=>('c=>'d)) = g` → g;
`distinct [a, b]` → g (twice, around `simp`) — `ALL_DISTINCT`
(listScript.sml:2441).

**First-Order Logic** (A): `?x. P x` → g; `!x. P x` → g; `?!x. P x` →
g (`?!` = `EXISTS_UNIQUE`, boolScript.sml:135); `Ex P` → g; `All P` →
g; `Ex1 P` → g; `(?x. P x) --> (!x. P x)` → g; `(!x. ?y. P x y) -->
(?y. !x. P x y)` → g; `(?x. P x) --> (?!x. P x)` → g; `(!x y. P x y
--> P y x) --> (!x. P x y) --> P y x` → n; `~ distinct [a, b, c, d,
e]` → g ×2; `distinct [a, b, c, d]` → g ×2; refl∧sym⇒trans HO version
→ g; drinker `?x. f x = g x --> f = g` → n; `(?x. f x = g x) --> f =
g` → g; `?x. f x = x` → g; `f (g x) = g (f x)` → g; `((P::('a=>'b)
=>bool) f = P g) --> (f x = g x)` → g.

**Higher-Order Logic** (A): `?P. P` → n; `!P. P` → g; `?!P. P` → n;
`?!P. P x` → g; `P Q \/ Q x` → g; `x ~= All` → g; `x ~= Ex` → g; `x
~= Ex1` → g; `trans_closure T P --> (?x y. T x y)` → g (HO defs
`trans`/`subset`/`trans_closure` — `new_definition`s in HOL4, A);
union-of-transitive-closures 4-premise lemma → g; `(!y. ?x. y = f x)
--> (?g. !x. g (f x) = x)` → g; converse → g; `?f. f x = x` — `c 1-7`
→ n; AC wrong `(!x. ?y. P x y) --> (?!f. !x. P x (f x))` → g; AC
right — `c 1-4` → n; AC unique — `c 1-3` → n.

**Metalogic** (**C** — Pure connectives; the first two are B as plain
HOL): `!!x. P x` → g (B: `!x. P x`); `f x == g x` → g (B: `=`);
`P ==> Q` → g (B); `[|P; Q; R|] ==> S` → g (B); `(x == Pure.all) ==>
False` → g (C); `(x == (==)) ==> False` → g (C); `(x == (==>)) ==>
False` → g (C).

**Schematic variables** (C): `?P` → n; `x = ?y` → n.

**Abstractions** (A): `(%x. x) = (%x. y)` → g; `(%f. f x) = (%f.
True)` → g; `(%x. x) = (%y. y)` → n.

**Sets** (A; `pred_setTheory`): `P (A::'a set)` → g; `P (A::'a set
set)` → g; `{x. P x} = {y. P y}` → n; `x : {x. P x}` → g; `P (:)` →
g (B: `IN` partial app); `P ((:) x)` → g (B); `P Collect` → g (B:
`GSPEC`); `A Un B = A Int B` → g; `(A Int B) Un C = (A Un C) Int B` →
g; `Ball A P --> Bex A P` → g (B: `!x. x IN A ==> P x` /
`?x. x IN A /\ P x`, or res-quantifiers).

**undefined** (**B** — `ARB`): `undefined` → g; `P undefined` → g;
`undefined x` → g; `undefined undefined` → g.

**The** (**C**, no definite description): `The P` → g; `P The` → g;
`P (The P)` → g; `(THE x. x=y) = z` → g; `Ex P --> P (The P)` → g.

**Eps** (**A** — `$@`): `Eps P` → g; `P Eps` → g; `P (Eps P)` → g;
`(SOME x. x=y) = z` → g; `Ex P --> P (Eps P)` → n.

**Nat operations** (A): `(x::nat) + y = 0` → g; `(x::nat) = x + x` →
g; `(x::nat) - y + y = x` → g; `(x::nat) = x * x` → g; `(x::nat) < x
+ y` — `c 1` → g.

**Pairs** (A): `P (x::'a**'b)` → g; `!x::'a**'b. P x` → g; `P (x,
y)` → g; `P (fst x)` → g; `P (snd x)` → g; `P Pair` → g; `P (case x
of Pair a b => f a b)` → g.

**Subtypes/typedecl** (**B**): `typedef 'a myTdef = insert
(undefined::'a) (undefined::'a set)`; `(x::'a myTdef) = y` → g —
`new_type_definition` over `ARB INSERT ARB` (nonempty witness needs
choosing; fine). `typedecl myTdecl` ↦ `new_type` or a type variable;
`typedef 'a T_bij = {f::'a=>'a. !y. ?!x. f x = y}`;
`P (f::(myTdecl myTdef) T_bij)` → g — B.

**Datatypes** (A unless noted; recursor lemmas **B** — HOL4 exposes
case constants, not named `rec_T` recursors; port via `Define`d
recursor or the TypeBase axiom's witness):

- unit: `P (x::unit)` → g; `!x::unit. P x` → g; `P ()` → g; `P (case
  x of () => u)` → g — `oneTheory` (src/coretypes/oneScript.sml)
- option: `P (x::'a option)` → g; `!x. P x` → g; `P None` → g; `P
  (Some x)` → g; case → g — `optionTheory`
- sum: `P (x::'a+'b)` → g; `!x. P x` → g; `P (Inl x)` → g; `P (Inr
  x)` → g; `P Inl` → g; case → g — `sumTheory`
- `datatype T1 = A | B`: `P (x::T1)` → g; `!x. P x` → g; `P A` → g;
  `P B` → g; `rec_T1 a b A = a` → n; `rec_T1 a b B = b` → n; `P
  (rec_T1 a b x)` → g; case → g
- `datatype 'a T2 = C T1 | D 'a`: `P x` → g; `!x. P x` → g; `P D` →
  g; `rec_T2 c d (C x) = c x` → n; `rec_T2 c d (D x) = d x` → n; `P
  (rec_T2 c d x)` → g; case → g
- `datatype ('a,'b) T3 = E "'a => 'b"` (function embedding): `P x` →
  g; `!x. P x` → g; `P E` → g; `rec_T3 e (E x) = e x` — `c 1-4` → n;
  `P (rec_T3 e x)` → g; case → g
- nat: `P (x::nat)` → g; `!x. P x` → g; `P (Suc 0)` → g; `P Suc` —
  `c 1-7` → n; `rec_nat zero suc 0 = zero` → n; `rec_nat zero suc
  (Suc x) = suc x (rec_nat zero suc x)` → n; `P (rec_nat zero suc
  x)` → g; nat case → g — recursor B via `prim_rec`/`num_case`
- list: `P (xs::'a list)` → g; `!xs. P xs` → g; `P [x, y]` → g;
  `rec_list nil cons [] = nil` — `c 1-5` → n; `rec_list ... (x#xs) =
  ...` — `c 1-5` → n; `P (rec_list nil cons xs)` → g; case → g;
  `(xs::'a list) = ys` → g; `a # xs = b # xs` → g — recursor B
  (`FOLDR`-style or `Define`)
- `datatype BitList = BitListNil | Bit0 BitList | Bit1 BitList`: 3
  `P …` → g; 3 recursor equations → n; recursor applied → g — A/B
- `datatype 'a BinTree = Leaf 'a | Node tree tree`: 3 `P …` → g; 2
  recursor equations (`c 1-5` for Node) → n; applied → g; case → g
- mutual `'a aexp`/`'a bexp` (ITE/Equal): 5 `P …` → g; 3 recursor
  equations — `c 1-3` → n; 2 applied → g; 2 cases → g — A/B (HOL4
  `Datatype` mutual recursion)
- mutual `X = A | B X | C Y` / `Y = D X | E Y | F`: 11 `P (…deep
  constructor nest…)` → g; 6 recursor equations — `c 1-5` → n; 2
  applied → g — A/B
- indirect recursion `XOpt = CX "XOpt option" | DX "bool => XOpt
  option"`: 3 `P …` → g; 1 recursor applied → g — A (HOL4 handles
  nested/indirect via `Datatype`)
- `'a YOpt = CY "('a => 'a YOpt) option"`: 3 `P …` → g — A
- `Trie = TR "Trie list"`: 3 `P …` → g — A
- `InfTree = Leaf | Node "nat => InfTree"` (infinitely branching): 2
  `P …` → g; `P (Node (%n. Leaf))` → g; 2 recursor equations —
  `c 1-3` → n; applied → g — A/B
- `'a lambda = Var 'a | App … | Lam "'a => 'a lambda"`: 2 `P …` → g;
  `P (Lam (%a. Var a))` — `c 1-5` → n ¶ `c 'a=4, c "'a lambda"=5` →
  g; 3 recursor equations — `c 1-3` → n; applied → g — A/B
- nested-via-mutual `(dead 'a, 'b) T = C "'a => bool" | D "'b list"`,
  `'c U = E "('c, 'c U) T"`: `P (x::'c U)` → g; `!x. P x` → g; `P (E
  (C (%a. True)))` → g — A (`dead` annotation is BNF-specific noise)

**Records** (A/B as §2.10): `record ('a,'b) point = xpos ypos`:
`(x::('a,'b) point) = y` → g; extension `('a,'b,'c) extpoint = point
+ ext`: `(x::extpoint) = y` → g (extension → flat 3-field record, B).

**Inductively defined sets** (**B** — `Hol_reln` as curried preds;
`undefined` ↦ `ARB`): `undefined : undefinedSet` rule, goal `x :
undefinedSet` → g; `evenCard :: 'a set set` ({} plus add-two-elements
rule), goal `S : evenCard` → g; mutual `even/odd :: nat set`, goal `n
: odd` → g; `a_even/a_odd :: 'a set` over free `f` and `undefined`,
goal `x : a_odd` → g.

**Special functions**: `card x = 0` → g (B: `CARD`, needs `card'`
ersatz); `finite x` → n (B: `FINITE` via `finite'` ersatz); `xs @ []
= ys @ []` → g (A `APPEND`); `xs @ ys = ys @ xs` → g (A); `f (lfp f)
= lfp f` — `c 2` → g; `f (gfp f) = gfp f` — `c 2` → g; `lfp f = gfp
f` — `c 2` → g (**B**: `fixedPointTheory.lfp/gfp`, fixedPointScript.sml:19 —
set-lattice only, matching Isabelle's use here).

**Type classes and overloading** (**C** — no type classes in HOL4;
`class classA/classC/classD/classE`, three `P (x::'a::class…)` → g
lemmas, `?x y. (x::'a::classC) ~= y` → n, three `OFCLASS` lemmas →
n/n/g, `consts inverse` + three overloaded definitions with `inverse
b` → g, `P (inverse (S::'a set))` → g, `P (inverse (p::'a**'b))` → g).
The class-axiom machinery was *deliberately dropped* in the port
(PLAN §3.5 "No type classes"); nothing to test.

### 2.12 Special_Nits.thy

`nitpick_params [verbose, card = 4, MiniSat, max_threads = 1, timeout
= 240]` (`max_potential` default 1). Functions: `f1 a b c d e = a + b
+ c + d + e`; `f2 a b c d (Suc e) = …` (partial); `f3` (two partial
clauses); `function f4 x x = 1 | f4 y z = …` (overlapping patterns,
sequential); `f5 f (Suc a) = f a` (HO, partial). Port: all **A** —
`Define` accepts partial patterns (underspecification = `ARB`
branches), the HO `f5` is fine; `f4`'s overlapping-clause `function`
maps to a `Define` with disambiguated patterns or an if-then-else
body. Every lemma is the *specialize on/off* differential pair —
this is the M4 specialization acceptance suite.

- `f1 0 0 0 0 0 = f1 0 0 0 0 (1 - 1)` — — ¶ `dspec` → n ×2
- `f1 u v w x y = f1 y x w v u` — — ¶ `dspec` → n ×2
- `f2 0 0 0 0 0 = f2 (1 - 1) 0 0 0 0` — — ¶ `dspec` → n ×2
- `f2 0 (v - v) 0 (x - x) 0 = f2 (u - u) 0 (w - w) 0 (y - y)` — — ¶ `dspec` → n ×2
- `f2 1 0 0 0 0 = f2 0 1 0 0 0` — — ¶ `dspec` → g ×2
- `f2 0 0 0 0 0 = f2 0 0 0 0 0` — — ¶ `dspec` → n ×2
- `f3 a b c d e = f3 e d c b a` — — ¶ `dspec` → g ×2
- `f3 a b c d a = f3 a d c d a` — — ¶ `dspec` → g ×2
- `[|c < 1; a >= e; e >= a|] ==> f3 a b c d a = f3 e d c b e` — — ¶ `dspec` → n ×2
- `(!u. a = u --> f3 a a a a a = f3 u u u u u) /\ (!u. b = u --> f3 b b u b b = f3 u u b u u)` — — ¶ `dspec` → n ×2
- `f4 a b = f4 b a` — — ¶ `dspec` → n ×2
- `f4 a (Suc a) = f4 a a` — — ¶ `dspec` → g ×2
- `?one : {1}. ?two : {2}. f5 (%a. if a = one then 1 else if a = two then 2 else a) (Suc x) = x` — — ¶ `dspec` → n ×2 (bounded ∃ specialization)
- swapped-binder twin — — ¶ `dspec` → n ×2
- same with `1`/`2` swapped in the body — — → g; swapped twin — — → g
- `!a. g a = a ==> ?one : {1}. ?two : {2}. f5 g x = f5 (%a. …one/two…) x` — — ¶ `dspec` → n ×2
- `!a. g a = a ==> ?one : {2}. ?two : {1}. …` — — ¶ `dspec` → **p** ×2
- 11-bound-variable existential with `h b2` else-branch — — → **p** ¶ `dspec` → n ¶ `dbox` → n ¶ `dbox, dspec` → n (**box/specialize interplay**, expectations differ per option combination)
- 9-summand variant — `c nat=2, c 'a=1` {—, `dbox`, `dspec`, `dbox+dspec`} → n ×4
- `>=`-guard variant — same 4 option combinations → **p** ×4

### 2.13 Typedef_Nits.thy

`nitpick_params [verbose, card = 1-4, MiniSat, max_threads = 1,
timeout = 240]` (`max_potential` default 1). Imports `Complex_Main`
(for rat/real).

| Goal | Options | E | Feature | Port |
|---|---|---|---|---|
| `x = (y::three)` (`typedef three = {0::nat, 1, 2}`) | — | g | user typedef | **B** (`new_type_definition` + `define_new_type_bijections`) |
| `x = (y::unit one_or_two)` (`typedef 'a one_or_two = {undefined False::'a, undefined True}`) | — | n | typedef over `undefined`-set | **B** (`ARB`-based set; `{ARB F; ARB T}`) |
| `x = (y::bool one_or_two)` | — | g | | B |
| `undefined False <-> undefined True ==> x = (y::bool one_or_two)` | — | n | | B |
| `undefined False <-> undefined True ==> ?x (y::bool one_or_two). x ~= y` | `c 1` | **p** ("unfortunate") | | B |
| `?x (y::bool one_or_two). x ~= y` | `c 1` ¶ `c 2` | p ¶ n | | B |
| `x = (y::unit bounded)` (`typedef 'a bounded = {n::nat. finite (UNIV::'a set) --> n < card (UNIV::'a set)}`) | — | n | cardinality-dependent typedef | **B** (`FINITE univ(:'a)`, `CARD`) |
| `x = (y::bool bounded)` | — | g | | B |
| `x ~= (y::bool bounded) ==> z = x \/ z = y` | — | **p** ("unfortunate") | | B |
| `x ~= (y::(bool ** bool) bounded) ==> z = x \/ z = y` | `c 1-5` | g | | B |
| `True == ((%x::bool. x) = (%x. x))` | — | n | bootstrap defs | **C** (HOL4 T defined differently; ≡) |
| `False == !P. P` | — | n | | C |
| `() = Abs_unit True` / `() = Abs_unit False` / `Rep_unit () = True` | — | n ×3 | unit-as-typedef | **C** (HOL4 `one` is a typedef of `bool` too — `one_TY_DEF` — but Abs/Rep names and rep values differ; near-zero value) |
| `Rep_unit () = False` | — | g | | C |
| `Pair a b = Abs_prod (Pair_Rep a b)` | `c 1-2` | n | prod bootstrap | **B** (HOL4 `ABS_prod`/`REP_prod`/`MK_PAIR`, pairScript.sml:41–68) |
| `Pair a b = Abs_prod (Pair_Rep b a)` | `c 1-2` ¶ `dbox` | n ¶ g | + boxing | B |
| `fst (Abs_prod (Pair_Rep a b)) = a` | `c 2` | n | | B |
| `fst (Abs_prod (Pair_Rep a b)) = b` | `c 1-2` ¶ `dbox` | n ¶ g | | B |
| `a ~= a' ==> Pair_Rep a b ~= Pair_Rep a' b` | — | n | | B |
| `Abs_prod (Rep_prod a) = a` | `c 2` | n | | B |
| `Inl == %a. Abs_sum (Inl_Rep a)` | `c 1` | n | sum bootstrap | **B** (HOL4 sum has its own ABS/REP; names differ) |
| `Inl == %a. Abs_sum (Inr_Rep a)` | `c 1, c "'a + 'a" = 2` | g | per-compound-type card | B |
| `Inl_Rep a ~= Inr_Rep a` | — | n | | B |
| `Abs_sum (Rep_sum a) = a` | `c 1` ¶ `c 2` | n ×2 | | B |
| `0::nat == Abs_Nat Zero_Rep` | — | n | nat bootstrap | **B** (HOL4 `ZERO_REP`/`SUC_REP` over `ind`, numScript.sml:15–20; Abs/Rep constants differ) |
| `Suc n = Abs_Nat (Suc_Rep (Rep_Nat n))` | — | n | | B |
| `Suc n = Abs_Nat (Suc_Rep (Suc_Rep (Rep_Nat n)))` | — | g | | B |
| `Abs_Nat (Rep_Nat a) = a` | — | n | | B |
| `Abs_list (Rep_list a) = a` | (nitpick commented out "FIXME") | — | | — |
| `Abs_point_ext (Rep_point_ext a) = a` (record) | — | n | record-as-typedef | **C** (HOL4 records are datatypes; no `_ext` typedef) |
| `Fract a b = of_int a / of_int b` | `c 1` | n | rat via Frac | **B** (`ratTheory` `abs_rat`/`rep_rat`, src/rational; needs M4 Frac rep) |
| `Abs_rat (Rep_rat a) = a` | `c 1` | n | | B |
| `Rep_check (Abs_check n) = n ==> n < 2` (`typedef check = {x::nat. x < 2}`) | `c 1-3` | n | nat-subset typedef | **B** |
| `Rep_check (Abs_check n) = n ==> n < 1` | `c 1-3` | g | | B |

## 3. M4 feature coverage and recommended acceptance subset

### 3.1 Feature-area coverage by file

| M4 feature (PLAN §4 M4 bullet) | Files exercising it |
|---|---|
| Monotonicity calculus (`mono`) | **Mono_Nits** (the calculus itself, 69 checks); Core_Nits L47 + Manual_Nits §2.11 (the `mono` *option*, 2 lemmas) |
| Specialization | **Special_Nits** (21 lemmas × on/off pairs); Induct_Nits `dspec` (2); Manual_Nits `dspec` (1) |
| Boxing | Core_Nits `dbox` (8 lemmas); Manual_Nits §2.10 subst (2); Special_Nits `dbox` combos (3); Typedef_Nits `dbox` (2); Datatype_Nits `Fn` |
| Binary ints / `bits` | **Integer_Nits** (every lemma una/bin paired; bits=9 overflow pins); Manual_Nits (`bits = 16`, `bits = 1-4`) |
| Inductive wf/unroll/star | **Induct_Nits** (whole file); Manual_Nits §2.8/§2.12/§3.1; Hotel_Nits; Refute_Nits inductive sets |
| Codata/bisim | Manual_Nits §2.9 (llist, `bisim_depth = -1`, qg verdict) — *only* source in the corpus |
| Quotients | Manual_Nits §2.7 (`my_int`) — only source |
| Typedefs | **Typedef_Nits**; Manual_Nits `three`; Refute_Nits `myTdef`/`T_bij` |
| Multi-model (`max_potential`/`max_genuine` > 1) | **nowhere** — corpus uses mp ∈ {0, 1} only; M4 needs bespoke tests (§5 Q10) |
| Potential-verdict semantics (mp = 1) | Core_Nits THE/SOME block; Induct_Nits; Special_Nits; Typedef_Nits; Integer_Nits labels block; Manual_Nits |
| Per-constructor `max` | Datatype_Nits (1 lemma) — only source |
| `eval` terms | Manual_Nits (2 lemmas) — only source |
| `format` / `show_consts` / `show_types` | Hotel_Nits (`format = 2`); Manual_Nits |
| Records | Record_Nits; Hotel_Nits; Manual_Nits; Refute_Nits |
| Datatype breadth (mutual/indirect/fun-embedding/recursors) | Refute_Nits datatype zoo; Datatype_Nits |
| SAT solver variation | Refute_Nits header (SAT4J pin) — M3 already runs a SAT4J smoke tier |
| `wf` override → quasi_genuine | Induct_Nits (`q2`/`p2` `wf` cases); Manual_Nits bisim (qg) |

### 3.2 Already covered by M3 (do not duplicate)

M3's `mf_acceptance_cases` (selftest.sml:7427–7505, 19 cases):
HD/TL non-theorems, REVERSE ×2, tree shape/constructor, record
selector, set membership, function application, TotalDefn/DefnBase
equation mutations, unary nat/int arithmetic (`SUC n = n`, `i + 1 =
i`), choice-spec cert=NONE, essentially-existential `?n. n <> n`
(Potential), two small-scope ExpectNone theorems, RTC/GSPEC
ExpectUnknown refusals. Plus differential (5), soundness corpus,
and the 22 Nitpick_Tests round-trips. Consequences:

- Refute_Nits' propositional/FOL/equality/sets trivia (~60 lemmas)
  adds nearly nothing over M3 — take a thin slice only.
- The two M3 refusal cases (RTC, GSPEC-over-inductive) **flip
  expectation in M4** from `ExpectUnknown` to real verdicts — they
  must be rewritten, which is itself an M4 regression test.
- Unary Integer_Nits nat/int expectations partially overlap M3's two
  arithmetic cases; the *binary* halves are all new.

### 3.3 Recommended M4 acceptance subset (concrete)

Recommended structure: keep the M3 pattern (one
`mf_acceptance_case`-style record list, Kodkodi-gated, level-2,
MiniSat_JNI primary + SAT4J smoke flags), split into per-source-file
groups. Counts below are lemmas (invocation count in parens where
much larger). Total: **~205 lemmas / ~320 invocations**, plus 69
JVM-free mono checks.

| Source | Port | What |
|---|---|---|
| Induct_Nits | **21/21** (53 inv.) | entire file — the wf/unroll/star/quasi-genuine acceptance core; nothing in M3 covers it |
| Special_Nits | **21/21** (47 inv.) | entire file — specialization on/off differentials incl. the box interplay quartets |
| Integer_Nits | **40/44** (≈78 inv.) | all unary/binary pairs + both `bits = 9` overflow pins; from the labels/SUM block keep 2 (`labels (Node x t u) ~= {}` → n and `card (labels t) > 0` → p) and drop the other 4 "unfortunate" potentials (§5 Q2) |
| Datatype_Nits | **14/14** (17 inv.) | entire file — per-constructor `max`, 16-enum, FUNPOW, `Fn` function-embedding |
| Record_Nits | **15/15** | entire file, point3d/4d as flat records |
| Pattern_Nits | **21/21** | entire file — cheap (card 8), locks destroy_constrs + constructor existentials |
| Typedef_Nits | **14/36** | `three` (1), `one_or_two` (5), `bounded` (4), `check` (2), plus `Pair a b = Abs_prod …` dont_box pair adapted to `ABS_prod`/`MK_PAIR` (2). Skip: bootstrap `unit`/`sum`/`nat`/`rat` internals (C/low value), record-as-typedef (C) |
| Manual_Nits | **31/47** | skolemization (3), `refl ==> sym` (1), int (1), `P Suc`/`P (+)` (2), lists (2), typedef `three` (1), quotient `add` (1), record (1), real (1), inductive/coinductive preds §2.8 (6), **llist §2.9 (3)**, boxing subst (2), zip/mono §2.11 (2), CFG §3.1 (7), AA trees §3.2 (6, linorder→num). Skip: THE lemmas (3, C), propositional (1, dup), reach tactic-workflow pair (manual proof states) |
| Core_Nits | **35/215** | curry block (5), the `mono` lemma (1), dbox representative set (4: `(a,a):R` triple-inv, `f (g::'a=>'a) = x`, boxed-quantifier pair), quantifier-alternation block (8), if/let quantifier goals (4), sets (`A <=s B` c100, `A = -A`, `A Un -A`, `A Int -A`) (4), `finite` trio (3, ersatz pins), undefined→ARB block (4), SOME-over-nat potential block (5, mp = 1), destructor pair (2). Skip: Pure/≡ metalogic (C), schematic (C), The/THE (C), the ~90 known-constant `n` trivia (low marginal value; M3 soundness corpus already guards none-verdicts) |
| Refute_Nits | **40/252** | drinker pair (2), surjective/invertible pair (2), AC (3), fixed-point/composition (2), HO `x ~= All/Ex/Ex1` (3), trans_closure (2), sets Ball/Bex + distributivity (3), undefined (4), Eps (5), nat ops (5), pairs (2), `myTdef`/`T_bij` (2), datatype zoo: T3 `rec_T3` pair + `P E` (3), BinTree recursor pair (2), aexp/bexp mutual recursor (2), X/Y mutual (2), XOpt/YOpt/Trie/InfTree/lambda `P …` picks (5), `'c U` nested (1), records (2), inductive sets (4: undefinedSet, evenCard, even/odd, a_even), lfp/gfp (3), `card x = 0` + `finite x` (2), `distinct` (2). Skip: prop/FOL/equality trivia, metalogic, schematic, The, type classes/overloading/OFCLASS (all C or M3-covered) |
| Hotel_Nits | **1** (owner-gated, §5 Q1) | the pinned-cards invocation only |
| Mono_Nits | **69 ML checks** | JVM-free `Refute_ModelFinder_Mono` unit suite (§2.8); replaces `THE` by `@` in 1 case, drops 1 |
| Mini_Nits | 0 (harvest ≤10 goals as exact-card cases if desired) | tool not ported |
| Tests_Nits | 0 | done in M3 |

New M4-only supplements required (no corpus source): multi-model
tests (`max_genuine = 3` on a 3-element enum equality goal;
`max_potential = 2`), `iter` option pins, `whack`/`need`/`atoms`/
`finitize` smoke tests, codatatype registrations for `stream`/`ltree`
beyond llist, and rewriting M3's two `ExpectUnknown` refusal cases to
their real M4 verdicts.

## 4. Option-surface completeness check

Every nitpick option occurring anywhere in the examples, against
`Refute_Core.sml` (mf sub-record lines 71–105, core config 107–119)
and `Refute.sig` updaters (verified present, lines 73–122):

| Option in examples | HolRefute home | Status |
|---|---|---|
| `card = 1-6`, `card 'a = 25`, `card nat = 2`, `card "guest option" = 3`, `card "'a + 'a" = 2`, `card state = 6` | `mf.card : (hol_type option * int list) list` | ✓ (compound types are just hol_types) |
| `max Nibble4 = 0` | `mf.max : (term option * int list) list` | ✓ |
| `mono` | `mf.mono` override alist | ✓ |
| `wf` / `non_wf` | `mf.wf` → SOME true/false | ✓ |
| `dont_box`, `box "('a => prop) => prop"` | `mf.box` alist | ✓ (M4 unlock) |
| `dont_specialize` | `mf.specialize` | ✓ (M4 unlock) |
| `dont_star_linear_preds` | `mf.star_linear_preds` | ✓ (M4 unlock) |
| `unary_ints` / `binary_ints` | `mf.binary_ints : bool option` | ✓ (M4 unlock) |
| `bits = 1,2,3,4,6` / `bits = 9` / `bits = 16` | `mf.bits : int list` | ✓ |
| `bisim_depth = -1` | `mf.bisim_depth : int list` | ✓ |
| `max_potential = 0/1` | `mf.max_potential` | ✓ |
| `sat_solver = MiniSat/SAT4J` | `mf.sat_solver` | ✓ |
| `max_threads = 1` | `mf.max_threads` | ✓ |
| `timeout = 240` | core `timeout` | ✓ |
| `expect = …` | core `expect` (M3-D6 refined: Genuine/QuasiGenuine/Potential/None/Unknown) | ✓ |
| `verbose` | `Feedback` trace "Refute" | ✓ (by design) |
| `show_consts`, `show_types` | `mf.show_consts/show_types` | ✓ |
| `format = 2` | `mf.format` | ✓ |
| `eval = "subst1 s t"` | core `evals` | ✓ |
| `total_consts = smart` (Mini_Nits) | `mf.total_consts = NONE` | ✓ |
| `dont_specialize`+`dont_box` combos | independent fields | ✓ |
| `nitpick_params [...]` persistence | `Refute_Core.the_config` ref | ✓ |
| goal-number suffix (`nitpick … 2`) | — | N/A (HOL4 tactics see one goal) |

**No missing option.** Conversely, the examples never exercise
`iter`, `whack`, `need`, `atoms`, `finitize`, `max_genuine`,
`batch_size`, `user_axioms`, `destroy_constrs = false`,
`peephole_optim = false`, or the sym-break knobs — M4 acceptance
cannot rely on the ported corpus alone for those (§3.3 supplements).
Dropped-by-design Isabelle options (`merge_type_vars`, `spy`) do not
appear in the examples either.

## 5. Open questions / owner-decision candidates

1. **Hotel_Nits: port or skip?** One theorem, but the heaviest single
   problem in the corpus (7-field record with set/function fields,
   4-rule inductive set, per-type cards incl. `card state = 6`;
   Isabelle comments the cards-free variant out as "slow"). All
   ingredients port (§2.3). Options: (a) port the pinned-cards
   invocation, level-2, generous per-case timeout; (b) defer to M5 as
   a showcase; (c) skip. Recommendation: (a) — it is the only test
   combining records × inductive unrolling × `format`/`show_consts`,
   and PLAN M4 acceptance names Induct/Typedef/Datatype/Core only, so
   it is optional but high-value.
2. **`expect = potential` fidelity.** Isabelle marks several
   potentials "unfortunate" (Integer_Nits labels/SUM block,
   Typedef_Nits card-1 cases, Core_Nits `(Q::nat=>bool) (Eps Q)` at
   `n`). These verdicts encode incidental engine weaknesses, and the
   HOL4 port may legitimately do better (e.g. different wf-prover
   strength, different ersatz coverage) or worse. Options: (a) pin
   Isabelle's verdict exactly (bug-compat); (b) accept
   {Genuine, Potential} for these flagged cases via a per-case
   looser expectation; (c) re-baseline each empirically at port time
   and document divergences. Recommendation: (c) with (b) as the
   mechanism for the flagged "unfortunate" cases only — never for the
   deliberate potentials (Induct_Nits, Special_Nits), which are
   semantic. Note the owner's no-bug-compat-flags preference
   (memory: isabelle-tactics strength parity) points the same way.
3. **`The` (definite description).** HOL4 has no `THE` operator;
   ~40 corpus lemmas use it (Core_Nits The-block, Manual_Nits §2.2/
   §2.3, Refute_Nits The-block). The Eps twins port directly (`$@`)
   and are kept. Options: (a) drop all The lemmas (recommended —
   `safe_The` machinery still gets exercised indirectly only if we
   ever add such a constant); (b) add a Refute-support definite
   description constant to refuteTheory to enable the ports —
   conflicts with keeping the support theory minimal and would be a
   user-visible new constant. Recommendation: (a); note that the M4
   port of `safe_The`/`safe_Eps` handling then only covers Eps.
4. **Record extension.** point3d/point4d/extpoint rely on Isabelle's
   record-extension typedef scheme; HOL4 records are flat datatypes.
   Porting as flat 3-/4-field records preserves every verdict but not
   the *feature* (extension). Accept flat ports (recommended) or drop
   the extended-record lemmas as C? Recommendation: flat ports — the
   goals still pin multi-field update/selector translation depth.
5. **Timeout budget at HOLSELFTESTLEVEL=2.** Isabelle allows 240 s ×
   ~840 invocations (worst case >2 days; in practice minutes). M3
   uses 30 s per case (`mf_acceptance_config`). ~320 M4 invocations ×
   30 s worst case ≈ 2.7 h; typical expected wall time is minutes
   (small cards, MiniSat_JNI). Options: (a) 30 s cap, full subset at
   level 2, accept the theoretical tail; (b) two tiers — a ~60-case
   core at level 2, remainder behind level 3 (would be the first use
   of a level above 2 in this repo); (c) trim the subset. Needs an
   owner call once first-run timings exist; recommendation: (a) with
   per-file `sat4j_smoke` flags kept as in M3, re-tiering only if the
   measured level-2 wall time exceeds ~10 min.
6. **M3 refusal-case flips.** The M3 corpus pins `RTC …` and the
   GSPEC fallback as `ExpectUnknown` ("unsupported until M4"). M4
   must flip both to real verdicts (RTC genuine/none per goal). Plan
   the edit as part of the M4 corpus task, not as a leftover.
7. **Mono_Nits port depth.** Port all 69 assertions, or a subset?
   The terms are small and the suite is JVM-free and fast;
   recommendation: all (minus the two `THE` terms per Q3, one
   replaceable by `@`), as unit tests colocated with the other
   JVM-free MF suites, not in the Kodkodi-gated corpus.
8. **Mini_Nits/minipick.** Recommendation: do not port the tool;
   optionally harvest ≤10 goals (trancl at exact card, fun-rep
   identities) into the MF corpus with explicit `card` rows —
   but note their Mini expectations assume total semantics and must
   be re-baselined against real Nitpick semantics if reused.
9. **Schematic-goal lemmas** (Core_Nits 6, Refute_Nits 2): C —
   confirm dropping without replacement (HOL4 free variables already
   behave as Nitpick's frees; there is no second "schematic" flavor).
10. **Multi-model tests.** `max_potential`/`max_genuine` > 1 appear
    nowhere in the examples, yet PLAN M4 lists batching + incremental
    multi-model as a deliverable. The M4 corpus needs invented cases
    (e.g. 3-element enum `x = e1` with `max_genuine = 3` asserting 2
    distinct models; a potential-generating goal with `max_potential
    = 2`); wants an owner-visible note that these are HOL4-authored,
    not Isabelle-derived, so their expectations have no upstream
    baseline.
