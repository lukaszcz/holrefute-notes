# M1 research: Quickcheck papers (Bulwahn, Berghofer–Nipkow)

Subagent research report, 2026-07-15, supporting `../PLAN_M1.md`.
Sources (all read in full):
- CPP 2012: `../papers/bulwahn-cpp2012-quickcheck.txt`
- LPAR-18 2012: `../papers/bulwahn-lpar2012-smart.txt`
- SEFM 2004: `../papers/berghofer-nipkow-sefm2004-random.txt`
- PhD thesis 2013: `../papers/bulwahn-phdthesis-2013.txt`

Saved verbatim from the research session.

---

## 1. Precise semantics of exhaustive and random testing

### Exhaustive: size bound = constructor depth, enumerated via CPS

- Type class `exhaustive :: (τ ⇒ result option) ⇒ nat ⇒ result option` (CPP §3.2; thesis §3.2.3). Generator takes a continuation (which ultimately checks the conjecture) and applies it to **all values of type τ up to the given size**; result is first `Some` found.
- Alternatives combined with left-biased `⊔` (`(Some x) ⊔ y = Some x; None ⊔ y = y`); the thesis notes `⊔` is expressed as an inlined case-expression so the second alternative is not evaluated strictly (thesis lines 1399–1406) — essential in ML.
- Datatype scheme (list, CPP §3.3 / thesis §3.2.4):
  `exhaustive_list c i = if i = 0 then None else (c Nil ⊔ exhaustive_α (λx. exhaustive_list (λxs. c (x·xs)) (i−1)) i)`
  i.e. size decremented on the **recursive** occurrence; non-recursive constructor tried first. Note the element generator receives `i` here, but the LPAR-18 generic scheme (`gen τ d`: every constructor argument gets `d−1`, LPAR lines 460–472, and `generate-list` where the element gets `size−1`) passes `d−1` to all arguments. **The two papers disagree on whether non-recursive arguments get `i` or `i−1`** — pick one deliberately and document it.
- **Size = maximal constructor depth (weight-1-per-constructor depth, not node count).** The thesis makes this exact via a `size` class: `size_list [] = 1`, `size_list (x·xs) = max (size x) (size_list xs)` (as printed — the cons equation appears to have lost a `+1`/successor in the text; the intent, matching the generator, is depth). Completeness statement (thesis §3.2.4, "Completeness of the Generators"):
  `(∃v. size v ≤ n ∧ is-some (f v)) ⟷ is-some (exhaustive f n)`
  captured as a type class `complete = exhaustive + size` and **proved per-datatype** (done for lists by induction on n; a general derivation procedure was judged possible but not implemented). Formalization: `src/HOL/Quickcheck_Examples/Completeness.thy` in the Isabelle repo.
- For `nat` (LPAR `generate-nat`): enumerates `0, 1, …, size−1` in increasing order — `size` bounds the count/depth of `Suc`s, so size i covers naturals `< i`.
- Function values, exhaustive (thesis §3.2.5): constant functions plus up to `i` pointwise updates — `exhaustive' c i j = if i=0 then None else exhaustive_β (λb. c (λx. b)) j ⊔ exhaustive' (λf. exhaustive_α (λa. exhaustive_β (λb. c (f(a:=b))) j) j) (i−1) j`. For **finite** argument/result types a separate class `check_all` (built on `enum`: `univ`, `all`, `ex`, `nlists`, `fun_of = the ∘ map_of ∘ zip`) enumerates all functions completely (thesis §3.3.3).
- Non-free "constructing functions" generators (rbt via `empty`/`insert`, CPP §3.4, thesis §3.2.5): explicitly documented caveats — duplicates are generated (insertion-order symmetry) and **no completeness guarantee** over the representation type.

### Random: distribution, size progression, iterations

- Type class `random :: nat ⇒ seed ⇒ τ × seed`; open state monad over the seed; parametrized by size (CPP §3.1; thesis §3.2.2).
- Alternatives chosen by `select` over weighted lists (non-uniform distribution allowed). Original SEFM design (Fig. 2, general scheme):
  - primitives `random l h` (uniform int in [l,h]), `one_of` (uniform choice), `frequency` (weighted choice, P(x_i) = k_i / Σk_j);
  - `gen_bool i = one_of [false, true]`; `gen_int i = one_of [~1, 1] * random 0 i` (magnitude uniform on 0..i, random sign — 0 is twice as likely);
  - datatype generators carry **two size arguments** `i j`: `frequency [(i, uniform choice among recursive constructors), (1, uniform choice among non-recursive constructors)]`, with `i` decremented on every recursive call and `j` passed unchanged to type-parameter generators; entry point `gen_t … i = gen'_t … i i`.
  - Distribution claim (SEFM §4): probability that `gen_list aG i` yields a list of length k is `i/(i+1) · (i−1)/i · … · 1/(i−k+1) = 1/(i+1)` — **list length uniformly distributed on 0..i**; the general scheme is designed so size is "equally distributed and does not exceed the limit specified by the user".
- Driver semantics (thesis §3.2.2, lines 1365–1370): one test program call = generate one value per variable, test, return result + next seed. Quickcheck runs it **a fixed number of iterations per size**, then increases size, "until the user-provided limit for the size is reached". SEFM (§7 end): "our testing tool gradually increases the size limit for the test data, until either a counterexample is found or the size limit exceeds a specified value"; output prints `Test data size: 0, 1, 2, …` — sizes start at 0 and increase by 1.
- Function variables, random (thesis §3.2.5 "Generators for Functions"): generated **lazily with a memo table** — at test-case start an ML `ref` holds an empty table + seed; each call to the generated function either replays the stored value for that argument or draws a fresh random value and stores it. This part is hand-written SML glued to generated code (unlike the exhaustive function generator, which is pure).

## 2. Smart-quantifier / premise-directed transformations

There are **four distinct layers** in the papers; only the last is the heavyweight LPAR-18 machinery.

### (a) Premise-ordered generator nesting (CPP §2, thesis §3.1)
Conjecture is treated as premises + conclusion; generation of each variable is postponed until after every premise not mentioning it. Canonical example:
```
sorted xs =⇒ sorted (insort x xs)
⇒  Gen(xs). if ¬ sorted xs then None
   else Gen(x). if sorted (insort x xs) then None else Some (reify (x, xs))
```
Thesis stresses this "turns the brute force enumeration into a backtracking one, in which a large number of candidates are avoided by a single test" — this alone made D3 (`distinct xs =⇒ distinct (zip xs ys)`) as fast as smart generators (only 0.025% of tests rejected).

### (b) Quantifier massaging (thesis §3.4.1)
Preprocessing rewrites to reach `∀x̄. A1 =⇒ … =⇒ An =⇒ C`:
- pull ∀ out: `(∀x. P x) ∧ Q ⤳ ∀x. P x ∧ Q` (and ∨, and both operand sides); `(∃x. P x) =⇒ Q ⤳ ∀x. P x =⇒ Q`; `P =⇒ (∀x. Q x) ⤳ ∀x. P =⇒ Q x`
- push through negation: `¬(∃x. P x) ⤳ ∀x. ¬P x`, `¬(∀x. P x) ⤳ ∃x. ¬P x`
- split conjunctive premises: `(P ∧ Q =⇒ R) ⤳ (P =⇒ Q =⇒ R)`
- function equality by extensionality: `f = g ⤳ ∀x. f x = g x`

### (c) Equality optimization — the "case/if from premises" transformation (thesis §3.4.2)
For equational premises `t = u`: analyze both sides; fresh variables occurring under constructors on one side are **computed by a generated case-expression** instead of enumerated; repeated variables produce extra `if` equality guards. Paper example:
```
m1 k = Some v =⇒ (m1 ⊕ m2) k = Some v
⇒  exhaustive (λ(m1, k).
     case m1 k of None ⇒ None
       | Some v ⇒ if (m1 ⊕ m2) k = Some v then None
                   else Some (reify (m1, k, v, m2)))
```
"In general, we analyze the left-hand and right-hand side of the equation and generate a case-expression to obtain the values of fresh variables on either side… If variables occur multiple times, the test program is extended with an if-expression with some further equality checks." This is the cheap, high-value transformation for M1 (no Horn-clause compiler needed).

### (d) Smart generators proper (LPAR-18; thesis ch. 4)
Full pipeline: **definitions → Horn clauses → function flattening → generator-mode analysis → CPS plus-monad compilation.**

1. Preprocessing: `P x = ∃y. Q1 u1 ∧ … ∧ Qn un` under-approximated as Horn clause `Q1 u1 =⇒ … =⇒ Qn un =⇒ P x`; rewrite ∀ to ¬∃¬, NNF, distribute ∃ over ∨; new predicates introduced for disjunctive/negated subformulas; special handling of if/case/let (thesis Fig. 4.1 gives the exact `flatten` equations: `flatten (if b then x else y)` adds guard `b`/`¬b` as premise; `flatten (case t of Ci yi ⇒ rhsi)` adds premise `r = Ci yi`; `let` chains; `f u1…un` becomes premise `fP res1 … resn r` when a flattened predicate exists).
   Example (both papers): `distinct` equations become `distinct []` and `distinct xs =⇒ x ∉ set xs =⇒ distinct (x·xs)`; `length` becomes `lengthP [] 0`, `lengthP xs n =⇒ lengthP (x·xs) (Suc n)`; premise `length xs = length ys` becomes `lengthP xs n ∧ lengthP ys n` (shared `n` expresses the constraint).
2. Mode analysis (Mellish-style): mode annotates each argument i/o; consistency for clause `Q1 u1 =⇒ … =⇒ Qn un =⇒ P t` via variable chain v0 = FV(t⟨M⟩), vj = vj−1 ∪ FV(uj), requiring FV(uj⟨Mj⟩) ⊆ vj−1 and FV(t) ⊆ vn, modulo premise reordering; side conditions require all their variables known.
3. **Generator extension**: when no consistent assignment exists, drop conditions (3)/(4) and fill gaps with type-based exhaustive generators; the all-output mode `o ⇒ … ⇒ o ⇒ bool` is the test-data generator. Heuristic to pick premise Qj and mode Mj locally: (1) minimize |FV(uj⟨Mj⟩) − vj−1| (missing values); (2) prefer functional predicates in functional mode; (3) prefer modes not needing generators themselves; (4) minimize output positions (check before compute); (5) prefer recursive premises (bottom-up generation). Each criterion has a worked example (LPAR Ex. 3–6, thesis Ex. 4–7).
4. Compilation: for each mode M generate `P_M`: inputs ↦ enumeration of output tuples; clause bodies = chains of type-based generators + premise calls glued with bind/case. Three CPS plus-monads: unbounded; depth-limited positive (`bind+ m f = λc i. if i = 0 then None else m (λa. f a c i) (i−1)` — underapproximation); depth-limited negative with `Unknown` third truth value (overapproximation; failure absorbs unknown, Kleene 3-valued); `not`-operations bridge them (unprovable ¬Q within depth ⇒ assume Q may hold).
   Key compiled examples:
   - `distinct_o = return+ [] ⊔ (distinct_o >>= (λxs. exhaustive_α >>= (λx. if x ∉ set xs then return+ (x·xs) else mzero+)))`
   - length/zip premise: `lengthP_oo >>= (λ(xs,n). lengthP_oi n >>= (λys. return+ (zip xs ys) …))` — enumerate (xs, n), then ys of that length, then compute zs.
   - hotel-trace generator `hotel_o` (thesis §6.3.2) shows the existential-quantifier payoff: `safe` had unbounded ∃ over infinite trace types, inexecutable for naive testing; the dataflow analysis eliminates the existentials automatically ("Smart generators include some processing that detects if the values of existential quantifiers are bound in the formula", CPP §7.3).
5. Extensions (thesis §4.2.6): invertible arithmetic (`a + b = c` solvable for any argument; nat subtraction yields interval enumeration `0 < a ≤ c`), and **predicate specialization** (derive `lookup-SomeP` from `lookupP … (Some v)` premise to enable modes the unspecialized clauses reject).

### Original Berghofer–Nipkow precondition transformation (SEFM §5.3)
Historical precursor to (d): rewrite rules `(∀x. P x) = ¬∃x. ¬P x`, `(P −→ Q) = (¬P ∨ Q)`, `¬¬P = P`, ∃/∧/∨ distribution; then introduce an auxiliary **inductive predicate** `R` with rule `(x,y) ∈ I =⇒ ¬P x y =⇒ x ∈ R` and test `¬ x ∈ R`, so `I` runs in mode {1} and *generates* y given x rather than testing a random (x,y). Generalizes to `∀ȳ1…ȳn. (x̄i, ȳi) ∈ Ii −→ … −→ P …`. Executed via lazy sequences (`Seq.empty/single/append/map/flat`, `:->` = flat∘map, `?? b` embeds boolean side conditions as 0/1-element sequences); well-modedness condition given explicitly (Vars(in_π(i)) ⊆ Vars(in_0) ∪ ⋃ Vars(out_π(j)), j<i). The paper notes the transformation "is performed by the system behind the scenes".

## 3. Genuine vs potentially-spurious counterexamples (underspecified functions)

(CPP §6.3; thesis §3.3.5 — thesis is more complete.)

- HOL functions are total, but definitions may lack equations (e.g. `hd`, only `hd (x·xs) = x`). Evaluating such a function in SML on an uncovered pattern raises `Match`.
- **Handling**: the test program catches `Match` via a special constant `catch_match :: α ⇒ α ⇒ α` with **no HOL definition** — it is mapped in code serialization to `(v handle Match ⇒ e)`. Counterexample result type extended to `(bool × result) option`; `True` = genuine, `False` = potentially spurious. Scheme:
  ```
  (if C x then None else Some (True, reify x))
  handle Match ⇒ if genuineonly then None else Some (False, reify x)
  ```
  A runtime flag `genuineonly` selects the mode, so **one code-generator invocation compiles both modes**.
- Semantics of the two modes stated explicitly: allow-spurious = *unsound but complete*; genuine-only = *sound but incomplete* (skipping a Match-raising assignment may miss a real counterexample under the actual totalization).
- Examples: `hd (append xs ys) = (if xs = [] then hd ys else hd xs)` is valid (both sides reduce to `hd []`), yet reported as potential counterexample `xs = [], ys = []`; `hd (map f xs) = f (hd xs)` is genuinely invalid at `xs = [], f = λx. a1` (choose `c ≠ hd []`). Quickcheck **cannot distinguish** the two cases; usefulness argued: (i) alerts user that the totalization choice matters; (ii) absence of potential counterexamples validates that the premises confine testing to the specified domain.
- The thesis sketches the *sound-and-complete* fix (not implemented): add an explicit `undef` parameter — `hd' undef (x·xs) = x`, `hd' undef [] = undef` — rewrite the conjecture and let Quickcheck enumerate `undef` as an extra free variable; on the first conjecture no counterexample is then found, on the second the genuine counterexample `xs = [], f = λx. a1, undef = a2` appears. Rejected as requiring "large modifications of the specification under test". Alternative (memoize a generated value for `undefined` at first use) also rejected as globally invasive. The exception-handling scheme is chosen as "the more minimal invasive method".
- Same mechanism reused for the definite-description operator on finite types: `ι P = (case filter P univ of [x] ⇒ x | _ ⇒ The' P)` where `The'` raises when evaluated → genuine counterexample if P single-valued, else potential.

## 4. Evaluation order, completeness claims, throughput, defaults

- **Completeness**: exhaustive generator covers all values of size ≤ n (type-class `complete`, proved per datatype; see §1). No formal order theorem, but the order is fully determined by the code: left-to-right through `⊔`, non-recursive constructors first, sizes effectively small-to-large within the DFS (nat: 0,1,2,…; lists: `[]` first, then depth-first over head element × smaller tails). Thesis Fig. 1.1 shows the first exhaustive test cases for `n ≤ m ∧ m ≤ length xs =⇒ take n (take m xs) = take n xs`: `(0,0,[])`, `(1,0,[])`, `(0,1,[])`, `(0,0,[a1])` — i.e. it visits many small values first and only lately reaches longer lists ("in the first four test cases there is not a single test case with a list of length 2" is cited as a *drawback*).
- Thesis conclusion (§7.2): "Quickcheck has a **fixed evaluation order** dominated by the evaluation order of the employed programming language" and a globally fixed value representation per type (contrasted with Nitpick) — a stated architectural limitation.
- Incompleteness for polymorphic conjectures: Quickcheck instantiates all type variables at the **same** cardinality without a monotonicity analysis; "incomplete in theory… we never observed missing a counterexample due to this incompleteness besides constructed examples" (thesis §3.6).
- **Throughput claims**: "test a conjecture with millions of test cases within seconds" (CPP §1, thesis §1.1); code-generated ML "can check millions of test cases within seconds, which is thousands of times faster than evaluating within the prover" (LPAR §1.1). Test-case counts: unrestricted nat-list search space at size 14 = 1,421,542,641 cases; distinct-restricted = 1,449,755; sorted-restricted = 8,191 (LPAR Table 1 / thesis Table 6.3). Run times: naive exhaustive D1 hits 509 s at size 14 and times out (1 h) at 15; smart generator does size 15 in 22 s, S1 to size 20 in <1 s (Tables 2 / 6.4). Reactivity: nearly all mutant counterexamples found within 4 s; random/exhaustive near asymptote within 0.5 s; Nitpick has 0.5 s startup; narrowing pays ~1 s GHC compile (thesis §6.1, Fig 6.1). Code-generator invocation itself costs ~100 ms per conjecture (thesis §6.4.1) — motivated batch compilation of many conjectures per invocation (≥10× speedup for IsaCoSy).
- **Default/parameter values mentioned**: SEFM mutation study: accepted-mutant count stabilizes at **~100 iterations**; size 1→2 removes ~300 mutants, →4 another ~40, beyond that little gain; "for most practical applications a maximum data size of 10 seems to be reasonable" — i.e. the empirical basis for Isabelle's classic defaults (size 10, 100 iterations). Data-structure studies use 2,000 and 20,000 iterations/size as the *boosted* settings (R2K/R20K); 100,000 iterations/size cited in the matching example. Time limits used: 30 s (mutants, AVL/RBT), 120 s (2-3 trees). Narrowing depth bound: refinement stops "at a fixed depth" via position length < `maximal-depth`.
- Strategy comparison verdict (thesis §7.1): exhaustive slightly outperforms random across benchmarks; raising random iterations "does not find any error that was not also found by testing exhaustively" — supports making exhaustive the default strategy in M1.

## 5. Paper-vs-source notes (contradictions / extensions)

1. **Element-size discrepancy (paper-vs-paper, resolves in source)**: CPP/thesis `exhaustive_list` passes full size `i` to the element generator and `i−1` to the tail; LPAR-18's generic scheme and `generate-list` pass `size−1` to *all* constructor arguments. The Isabelle sources follow the LPAR/`d−1`-for-all-arguments convention in the derived `exhaustive` instances; an implementation must choose one — this changes which values fall within "size n" (the thesis `size`/`complete` statement only fits one of the two).
2. **Random class type simplified in papers**: papers give `random :: nat ⇒ seed ⇒ τ × seed`. The actual Isabelle class is `natural ⇒ seed ⇒ (α × (unit ⇒ term)) × seed` — every generated value is paired with a **lazy term-reconstruction closure**, because a random value's term can't be recovered from the value alone (functions, abstract types). CPP §6.2 covers `term_of`/`typerep` reification but presents it as separate from the generator type; in source they are fused. Same for exhaustive: papers show `(τ ⇒ result option) ⇒ nat ⇒ result option` but the source's main class is `full_exhaustive` over `(τ × (unit ⇒ term)) ⇒ …`, with plain `exhaustive` only as an optimization when `term_of` exists. For HOL4, decide early whether generators carry term reconstruction (needed if values aren't reifiable post hoc).
3. **Genuine-flag extension**: CPP describes catching Match and "returning the values that yield the exception as counterexample"; only the thesis documents the `(bool × result) option` return type, the `genuineonly` runtime flag, and the single-compilation trick. Sources implement the thesis version. Papers' proposed sound-and-complete `undef`-enumeration is **not** in any source — it's a documented non-implementation.
4. **SEFM design is largely superseded**: `gen_int i = one_of [~1,1] * random 0 i` (int as the default polymorphic instantiation) was replaced by small finite types `[fin]` as the preferred instantiation (CPP §6.1: "Lately, Quickcheck prefers to use a set of small finite types"), precisely to make quantified formulas over the type refutable by finitely many tests. SEFM's lazy-`Seq`-based predicate execution was replaced by the CPS plus-monads with depth limits (LPAR/thesis).
5. **Weights**: SEFM fixes the recursive:non-recursive weight ratio at `i : 1` with uniform choice inside each group and proves uniform size distribution from it; CPP only says `select` takes user-visible weights (both alternatives weighted 1 in the α+β example). The uniform-size property depends on the SEFM weighting scheme; if you copy CPP's flat `select [(1,…),(1,…)]` form you lose it.
6. **Smart generators for red-black trees fail**: LPAR §7 admits that on RBT "the invariant was formulated in a way [where] our dataflow analysis cannot discover a reasonable ground dataflow and therefore the synthesized generators perform very poorly" — mode analysis is brittle against real invariant formulations; custom generators (CPP Table 2: Cu.G. 22 vs Sm.G. 19 on RBT) beat smart generators there. Relevant when scoping M1: (a)+(b)+(c) transformations plus type-based exhaustive/random are the robust core; (d) is a separate milestone.
7. **Narrowing generator axiomatization**: the narrowing `Type` descriptions are infinite trees, axiomatized (not defined) in Isabelle at the time because codatatypes were missing (thesis §5.4.3 end) — an acknowledged soundness wart confined to Quickcheck.

## 6. Berghofer–Nipkow historical design still visible in code

- **Generator = size-indexed function** `int ⇒ τ` built compositionally per type constructor: `gen_t :: (int ⇒ α1) ⇒ … ⇒ (int ⇒ αn) ⇒ int ⇒ (α1,…,αn) t`, assembled by `mk_gen` recursing on type structure (polytypic construction, "reminiscent of polytypic programming"), automatic from datatype declarations — this per-type-constructor combinator shape (and the type-class dispatch that replaced explicit `mk_gen` in later versions) persists throughout all later designs.
- **Two size arguments** `i j` in the auxiliary `gen'_t`: `i` decremented per recursive constructor call (bounds recursion depth and shrinks recursion probability), `j` held constant and passed to type-parameter generators (element size does not shrink with list position). Set Γ of mutually-recursive type constructors decides whether a recursive call goes to `gen'_t … i` (inside the SCC, extra size arg) or `gen_t … i` (fresh, resets `i := j`). The two-size pattern survives in Isabelle's random instances.
- **frequency/one_of/random primitives** with `(i, recursive) , (1, non-recursive)` weighting and the 1/(i+1) uniform-size derivation (§1 above) — the origin of the size-uniform distribution goal.
- **Term reconstruction**: in SEFM there is none — the test driver evaluates `f r1 … rn` in the same ML session and, on `false`, "the arguments ri are returned as a counterexample" directly (Isabelle runs inside the ML runtime, values interpreted as terms). The value/term pairing in the modern `random` class is the later answer to the same problem once code generation targeted detached programs and function values appeared; SEFM's design is why the random path needed the pairing retrofitted (and why the random function generator needs the ML-side memo table, §1).
- **Function variables**: SEFM has **no generator for function types at all**; its executable fragment is datatypes + recursive functions + inductive predicates. The formalization workaround is visible in its case study: states modeled as `nat list` instead of `nat ⇒ nat` "since [functions] would render equality between states undecidable" (footnote 1, §6.1). Function-variable generation (random memo-table; exhaustive constant+updates; `check_all` for finite domains; narrowing `ffun` datatype `Constant β | Update α β (α,β) ffun`) is entirely post-SEFM (thesis §3.2.5, §3.3.3, §5.6).
- **Inductive predicates via mode analysis + lazy `Seq`**: SEFM §5 is the seed of the predicate compiler (modes as index sets, well-modedness, `:->` composition, `?? b` for side conditions, preprocessing rewrite rules, auxiliary predicate `R` for preconditions) — LPAR-18/the thesis re-house exactly this analysis in the smart-generator compiler with CPS monads and depth limits replacing the unbounded lazy sequences.
- **Driver loop**: size starts at 0 and gradually increases until counterexample or user size limit; iterations-per-size a fixed parameter; mutation testing used to tune both (size 10 / ~100 iterations, §4 above). This driver structure (per-size iteration loop, increasing size, report first counterexample) is unchanged through the CPP-era tool.
