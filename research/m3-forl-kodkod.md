# M3 research: porting Isabelle's Kodkod interface layer to HOL4/Poly-ML

*Date: 2026-07-16.*

*Method: line-by-line reading of the verified Isabelle2025-2 snapshots
`.agent-files/source/kodkod.ML` (1092 lines), `kodkod_sat.ML` (99 lines),
`nitpick_tests.ML` (226 lines); direct inspection of the HOL4 repo at
`worktrees/nitpick` (HolSmt, portableML, Systeml, Lib) with every claimed
structure/function grepped and read in source. Baseline facts about the
Isabelle distribution (Kodkodi wrapper script, jars, JNI layout, system
options) are taken as verified from
`.agent-files/research/kodkod-try-integration.md` and are marked
"[baseline]" where used. All bare line numbers refer to the snapshot
files; HOL4 references carry full paths.*

## Table of contents

1. [FORL AST: datatypes and invariants](#1-forl-ast-datatypes-and-invariants)
2. [The .kki textual format](#2-the-kki-textual-format)
3. [The output parser](#3-the-output-parser)
4. [Invocation protocol, batching, and the problem cache](#4-invocation-protocol-batching-and-the-problem-cache)
5. [kodkod_sat.ML: SAT solver configuration](#5-kodkod_satml-sat-solver-configuration)
6. [nitpick_tests.ML and its port](#6-nitpick_testsml-and-its-port)
7. [HOL4 porting map](#7-hol4-porting-map)
8. [Deliberately not ported](#8-deliberately-not-ported)
9. [Open design questions](#9-open-design-questions)

---

## 1. FORL AST: datatypes and invariants

All types are declared twice — in the signature (kodkod.ML 8-171) and the
structure (173-307), textually identical. Line references below are to
the structure copies.

### 1.1 Scalar/index types

- `type n_ary_index = int * int` (176) — **(arity, index)**. The index
  may be *negative*; negative indices print with a prime suffix
  (`base_name`, 507-508: `~1 -> "0'"`, `~2 -> "1'"`, i.e. `~j-1`
  followed by `'`). Nitpick uses negative indices for its own
  bookkeeping (e.g. auxiliary relations); the output parser maps primed
  names back to negative indices (878-880).
- `type setting = string * string` (178) — a raw key/value pair emitted
  verbatim as a `.kki` header line. kodkod.ML itself never interprets
  settings except in `settings_equivalent` (487-494), which special-cases
  keys `"delay"` (value ignored) and `"solver"` (only the first two
  comma-separated fields compared, `chop_solver` = `take 2 o
  space_explode ","`, 485).

### 1.2 Tuples and tuple sets (bounds language)

`datatype tuple` (180-183):

| Constructor | Meaning |
|---|---|
| `Tuple of int list` | explicit tuple of atom indices |
| `TupleIndex of n_ary_index` | the j-th tuple of arity n in lexicographic order (`A`/`P`/`T` names) |
| `TupleReg of n_ary_index` | tuple register reference (`$A`/`$P`/`$T`) |

`datatype tuple_set` (185-195):

| Constructor | Meaning |
|---|---|
| `TupleUnion (ts1, ts2)` | `+` |
| `TupleDifference (ts1, ts2)` | `-` |
| `TupleIntersect (ts1, ts2)` | `&` |
| `TupleProduct (ts1, ts2)` | `->` |
| `TupleProject (ts, c)` | `ts[c]`, column projection (int column, not int_expr) |
| `TupleSet of tuple list` | `{t, ...}` (possibly empty: `{}`) |
| `TupleRange (t1, t2)` | `{t1 .. t2}` lexicographic range; prints `{t1}` when `t1 = t2` (572) |
| `TupleArea (t1, t2)` | `{t1 # t2}` "rectangular area" |
| `TupleAtomSeq (k, j0)` | the k unary tuples starting at atom j0; prints as the named sequence `u<k>[@<j0>]` |
| `TupleSetReg of n_ary_index` | tuple-set register (`$a`/`$p`/`$t`) |

`datatype tuple_assign` (197-199): `AssignTuple of n_ary_index * tuple`
and `AssignTupleSet of n_ary_index * tuple_set` — Kodkodi register
assignments, serialized `reg := value` one per line (581-584).

`type bound = (n_ary_index * string) list * tuple_set list` (201). The
first component is a list of (relation, comment) pairs — **several
relations may share one bounds declaration**; the comment becomes an
inline `/* ... */` after the relation name. The second component is the
list of tuple sets: by construction 1 element = exact bound, 2 elements
= [lower, upper]; the serializer brackets the list whenever its length
is not 1 (586-589) and imposes no other constraint (the 1-vs-2
distinction is a Kodkodi-grammar fact, not enforced here).

`type int_bound = int option * tuple_set list` (202): `SOME n` maps the
integer value n to the given tuple sets; `NONE` omits the value prefix
(591-594). What Kodkodi does with the `NONE` form is not determinable
from this file (unverified here).

### 1.3 Formulas, relational expressions, integer expressions

Mutually recursive `datatype formula` / `rel_expr` / `int_expr` /
`decl` / `expr_assign` (204-288).

`formula` (204-229), 25 constructors:
`All (decl list, formula)`, `Exist (decl list, formula)`,
`FormulaLet (expr_assign list, formula)`,
`FormulaIf (formula, formula, formula)`, `Or`, `Iff`, `Implies`, `And`
(each `formula * formula`), `Not of formula`,
`Acyclic of n_ary_index`,
`Function of n_ary_index * rel_expr * rel_expr` (relation is a total
function from r1 to r2), `Functional of ...` (partial function; both
print as `FUNCTION(...)` differing only in `one`/`lone`, 714-719),
`TotalOrdering of n_ary_index * rel_expr * rel_expr * rel_expr`
(relation, ordered set, first, last),
`Subset (r1, r2)` (`in`), `RelEq`, `IntEq`, `LT`, `LE`,
`No`, `Lone`, `One`, `Some` (multiplicity tests on `rel_expr`),
`False`, `True`, `FormulaReg of int`.

`rel_expr` (230-255), 25 constructors:
`RelLet (expr_assign list, rel_expr)`, `RelIf (formula, r1, r2)`,
`Union`, `Difference`, `Override` (`++`), `Intersect`, `Product`
(`->`), `IfNo (r1, r2)` (`r1\r2`: r2 if r1 empty, else r1),
`Project of rel_expr * int_expr list` (`r[cols]`; columns are
*int_exprs*), `Join` (`.`), `Closure` (`^`), `ReflexiveClosure` (`*`),
`Transpose` (`~`), `Comprehension of decl list * formula`,
`Bits of int_expr`, `Int of int_expr` (int-to-relation casts),
`Iden`, `Ints`, `None`, `Univ` (constants),
`Atom of int`, `AtomSeq of (int * int)` (k atoms from j0),
`Rel of n_ary_index`, `Var of n_ary_index`, `RelReg of n_ary_index`.

`int_expr` (256-278), 22 constructors:
`Sum of decl list * int_expr`, `IntLet`, `IntIf`,
`SHL`, `SHA` (`>>`, arithmetic), `SHR` (`>>>`, logical),
`Add`, `Sub`, `Mult`, `Div`, `Mod`,
`Cardinality of rel_expr` (`#(r)`), `SetSum of rel_expr` (`sum(r)`),
`BitOr`, `BitXor`, `BitAnd`, `BitNot`, `Neg`, `Absolute`, `Signum`,
`Num of int`, `IntReg of int`.

`decl` (279-284): `DeclNo | DeclLone | DeclOne | DeclSome | DeclSet`,
each `of n_ary_index * rel_expr` — a bound variable `Var x` ranging
over the rel_expr with the given multiplicity. Nitpick nearly always
uses `DeclOne`; all five serialize as `VAR : <mult> <expr>` (813-822).

`expr_assign` (285-288): `AssignFormulaReg of int * formula`,
`AssignRelReg of n_ary_index * rel_expr`, `AssignIntReg of int *
int_expr` — register definitions used both in `let` binders and as
top-level problem assignments.

### 1.4 Problems and outcomes

`type problem` (290-298):

```sml
{comment: string,             (* block comment, "//"-prefixed *)
 settings: setting list,      (* key: value header lines *)
 univ_card: int,              (* universe size; univ = u<card> *)
 tuple_assigns: tuple_assign list,
 bounds: bound list,
 int_bounds: int_bound list,
 expr_assigns: expr_assign list,
 formula: formula}            (* the "solve" goal *)
```

`type raw_bound = n_ary_index * int list list` (300) — a parsed
instance entry: relation and its tuple list.

`datatype outcome` (302-305):

```sml
Normal of (int * raw_bound list) list  (* sat: (problem idx, instance) *)
          * int list                   (* unsat problem indices *)
          * string                     (* first stderr error, "" if none *)
| TimedOut of int list                 (* unsat-so-far indices *)
| Error of string * int list
```

`exception SYNTAX of string * string` (307) — raised by the output
parser (function name, message).

### 1.5 Auxiliary functions and the invariants they encode

- `fold_formula/fold_rel_expr/fold_int_expr/fold_decl/fold_expr_assign`
  (317-413) and `fold_tuple*` (419-444): generic bottom-up folds; note
  they wrap `n_ary_index` occurrences as `Rel x` / `Var x` /
  `FormulaReg x` etc. before calling the leaf function (e.g. 329, 404,
  411), so a single `rel_expr_func` sees every relation/variable
  occurrence. Used by nitpick_kodkod to collect registers/relations.
- `max_arity univ_card = floor (ln 2147483647 / ln univ_card)`
  (446-447): the largest arity n with univ_card^n <= 2^31 - 1 (Kodkod
  indexes tuples with Java ints). Exported (sig 164).
- `arity_of_rel_expr` (449-475): the typing rule the serializer
  assumes. Binary ops take the arity of the *left* argument (operands
  are assumed arity-equal for Union/Difference/Override/Intersect/
  IfNo/RelIf); `Product` sums arities; `Join` is a1 + a2 - 2 (must be
  >= 1); `Project` has arity = number of columns; `Closure`,
  `ReflexiveClosure`, `Transpose`, `Iden` are arity 2 (arguments
  assumed binary); `Bits`, `Int`, `Ints`, `None`, `Univ`, `Atom`,
  `AtomSeq` are arity 1 (note: FORL `none` is treated as unary);
  `Rel/Var/RelReg (n, _)` have arity n; `Comprehension` sums its decl
  arities (462-463, decl arity = its index's first component, 476-480).
  None of this is *checked* — ill-typed ASTs produce `.kki` text that
  Kodkodi rejects.
- Implicit well-formedness assumed by the serializer: atom indices in
  `Atom`/`Tuple`/`TupleAtomSeq` lie below `univ_card`; registers are
  assigned before use; every `Rel` appearing in the formula is declared
  in some `bound`. All unchecked in kodkod.ML.
- `is_problem_trivially_false` (482-483): `#formula = False` (used to
  skip problems); a formula of exactly `True` short-circuits batching
  (see §4.2).
- `problems_equivalent` (496-503): componentwise SML structural
  equality of `univ_card`, `formula`, `bounds`, `expr_assigns`,
  `tuple_assigns`, `int_bounds`, plus `settings_equivalent` (487-494);
  the `comment` field is deliberately ignored. All AST types are SML
  equality types (only int/string/list components) — this survives a
  direct port.

## 2. The .kki textual format

Serializer: `write_problem out problems` (688-854), where
`out : string -> unit` is an output callback — an abstraction worth
keeping verbatim in the port (it lets HOL4 stream straight to a
`TextIO.outstream` instead of Isabelle's `Buffer`).

### 2.1 Identifier naming schemes (507-525)

`base_name j` (507-508): `j >= 0` prints as decimal; `j < 0` prints as
`~j - 1` followed by `'` (so index -1 is `0'`).

`n_ary_name (n, j) p1 p2 pn` (510-512): arity 1 uses prefix `p1`,
arity 2 uses `p2`, arity n >= 3 uses `pn ^ n ^ "_"`; then `base_name j`.

| Entity | arity 1 | arity 2 | arity n>=3 | source |
|---|---|---|---|---|
| relation (`Rel`) | `s<j>` | `r<j>` | `m<n>_<j>` | 522 |
| variable (`Var`) | `S<j>` | `R<j>` | `M<n>_<j>` | 523 |
| tuple index (`TupleIndex`) | `A<j>` | `P<j>` | `T<n>_<j>` | 521 |
| tuple register | `$A<j>` | `$P<j>` | `$T<n>_<j>` | 524 |
| tuple-set register | `$a<j>` | `$p<j>` | `$t<n>_<j>` | 525 |

Non-arity names: atom `A<j>` (514) — note atoms and arity-1 tuple
indices share the `A` prefix; atom sequence `u<k>` or `u<k>@<j0>`
(515-516); formula register `$f<j>` (517); rel register `$e<j>` (518);
int register `$i<j>` (519). `RelReg (n, j)` prints `$e<j>` — the arity
is dropped in printing (773, 828).

Integers print via `signed_string_of_int` (593, 806): Isabelle's
convention is a leading `-` for negatives, **not** SML's `~`. This is a
correctness-critical detail for the port (SML `Int.toString` produces
`~5`, which Kodkodi would reject).

### 2.2 Comments (527-535)

- Inline (relation comments in bounds): `" /* " ^ ... ^ " */"` with
  `\n` mapped to space and `*` to `* ` to avoid closing the comment
  early (527-530). Empty comment prints nothing.
- Block (problem comment): each line prefixed `// ` plus trailing
  newline (532-533).

### 2.3 Tuple/tuple-set syntax (537-594)

- `Tuple js` -> `[A0, A1, ...]` (537); `TupleIndex`/`TupleReg` by name.
- Tuple-set operator precedences (541-552): `no_prec = 100`; TupleUnion
  = TupleDifference = 1, TupleIntersect = 2, TupleProduct = 3,
  TupleProject = 4. Rendering (554-579): parenthesize iff child prec <
  context prec; `+` and `-` print the right operand at `prec + 1`
  (left-associative), `&` and `->` print both sides at `prec`
  (associative); `ts[c]` for projection; `{t, ...}`, `{t1 .. t2}` (or
  `{t1}` if equal), `{t1 # t2}` as in §1.2.
- Tuple assignments: `<reg> := <tuple-or-set>\n` (581-584).
- Bounds line (586-589):
  `bounds <rel /* cmt */>, ... : <ts>` if exactly one tuple set, else
  `bounds ... : [<ts1>, <ts2>, ...]`.
- Int-bounds element (591-594): `<n>: [<ts>, ...]` or `[<ts>, ...]`.

### 2.4 Formula/expression precedence table (596-686)

```
prec_All       1   (All, Exist, FormulaLet, FormulaIf;
                    RelLet, RelIf; Sum, IntLet, IntIf)
prec_Or        2   (||)
prec_Iff       3   (<=>)
prec_Implies   4   (=>)
prec_And       5   (&&)
prec_Not       6   (!)
prec_Eq        7   (in, =, <, <=)
prec_Some      8   (no/lone/one/some r)
prec_SHL       9   (<<, >>, >>>)
prec_Add      10   (+, -, Union, Difference)
prec_Mult     11   (*, /, %)
prec_Override 12   (++)
prec_Intersect 13  (&, BitOr |, BitXor ^, BitAnd &)
prec_Product  14   (->)
prec_IfNo     15   (\)
prec_Project  17   (r[cols])       -- 16 is unused
prec_Join     18   (.)
prec_BitNot   19   (~, -, abs, sgn, ^r, *r, ~r)
no_prec      100   (atoms, constants, registers, ACYCLIC/FUNCTION/
                    TOTAL_ORDERING, Comprehension, Bits[], Int[],
                    #(), sum(), Num, True/False)
```

Parenthesization rule (out_f/out_r/out_i, 693-809): emit `( ... )` iff
`precedence < outer_prec`. Associativity is encoded by which side gets
`prec + 1`:

- Right operand at `prec + 1` (left-associative): `Union`,
  `Difference` (749-751), `Join` (757), `SHL/SHA/SHR` (789-791),
  `Add/Sub/Mult/Div/Mod` (792-796).
- Left operand at `prec + 1` (right-associative): `Implies` (710).
- Both at `prec` (associative / non-ambiguous): `Or`, `Iff`, `And`,
  `Override`, `Intersect`, `Product`, `IfNo`, `BitOr/BitXor/BitAnd`,
  and all binder bodies.

### 2.5 Concrete syntax emitted per constructor

Formulas (700-734): `all [decls] | f`, `some [decls] | f`,
`let [assigns] | f`, `if f then f1 else f2`, `f1 || f2`, `f1 <=> f2`,
`f1 => f2`, `f1 && f2`, `! f`, `ACYCLIC(rel)`,
`FUNCTION(rel, r1 -> one r2)`, `FUNCTION(rel, r1 -> lone r2)`
(Functional), `TOTAL_ORDERING(rel, r1, r2, r3)`, `r1 in r2`, `r1 = r2`,
`i1 = i2`, `i1 < i2`, `i1 <= i2`, `no r`, `lone r`, `one r`, `some r`,
`false`, `true`, `$f<j>`.

Rel exprs (744-773): `let [..] | r`, `if f then r1 else r2`, `r1 + r2`,
`r1 - r2`, `r1 ++ r2`, `r1 & r2`, `r1->r2` (no spaces), `r1\r2`,
`r1[i, ...]`, `r1.r2`, `^r`, `*r`, `~r`, `{[decls] | f}`
(comprehension; body at prec 0), `Bits[i]`, `Int[i]`, `iden`, `ints`,
`none`, `univ`, `A<j>`, `u<k>[@j0]`, `s/r/m` names, `S/R/M` names,
`$e<j>`.

Int exprs (783-807): `sum [decls] | i`, `let [..] | i`,
`if f then i1 else i2`, `i1 << i2`, `i1 >> i2` (SHA), `i1 >>> i2`
(SHR), `i1 + i2`, `i1 - i2`, `i1 * i2`, `i1 / i2`, `i1 % i2`, `#(r)`,
`sum(r)`, `i1 | i2`, `i1 ^ i2` (xor), `i1 & i2`, `~i`, `-i` (Neg —
prints unary minus, distinct from `Num` of a negative which prints
`-<n>` via signed_string_of_int), `abs i`, `sgn i`, `<n>`, `$i<j>`.

Decls (810-822): `VAR : no|lone|one|some|set EXPR`, comma-separated
inside the binder brackets. Assignments (823-831):
`$f<j>|$e<j>|$i<j> := <body at prec 0>`, comma-separated in `let`.

### 2.6 Problem layout (835-854)

Per invocation, once (851-853):

```
// This file was generated by Isabelle (most likely Nitpick)
// <ATP_Util.timestamp ()>
```

Then per problem (`out_problem`, 835-849), in this exact order:

1. `"\n"` + block comment (`// <comment>` lines);
2. one `key: value` line per setting, in list order (838-839);
3. `univ: u<univ_card>` (840; `atom_seq_name (univ_card, 0)`);
4. tuple assignments, one per line (841);
5. `bounds` lines, one per `bound` (842);
6. if `int_bounds` nonempty: single line
   `int_bounds: <b1>, <b2>, ...` (843-847);
7. expression assignments, each rendered `<assign>;` **with no
   newlines between them** (848);
8. `solve <formula>;\n` (849) — the top-level formula's conjuncts are
   split by `out_outmost_f` (690-692), which prints nested `And` chains
   as conjunct lines separated by `"\n   && "`, each conjunct at
   `prec_And`.

A constructed example (from the code above, not a captured transcript):

```
// This file was generated by Isabelle (most likely Nitpick)
// <timestamp>

// my_problem
solver: "MiniSat", "-cpu-lim=10"
symmetry_breaking: 20
univ: u10
$a0 := u4@2
bounds s0 /* x */: {[A0] .. [A3]}
bounds r1: [{}, u4->u4]
int_bounds: 0: [{[A5]}], 1: [{[A6]}]
$e0 := s0.r1;solve some s0
   && s0 in $e0;
```

(The `solver:`/`symmetry_breaking:` keys are supplied by nitpick.ML /
nitpick_kodkod.ML outside these snapshots; kodkod.ML prints whatever
pairs it is handed. The quoted-string solver value syntax is verified
from nitpick_tests.ML line 22, `("solver", "\"DefaultSAT4J\"")`, and is
consistent with `chop_solver`'s comma-splitting (485).)

## 3. The output parser

### 3.1 Markers and section structure (899-949)

```sml
val problem_marker  = "*** PROBLEM "      (* 899 *)
val outcome_marker  = "---OUTCOME---\n"   (* 900 *)
val instance_marker = "---INSTANCE---\n"  (* 901 *)
```

`read_section_body marker` (903-905): drop the marker, take everything
up to the first blank line (`"\n\n"`), via `Substring.position`.

`read_next_problems (s, ps, js)` (936-949): scan stdout for
`*** PROBLEM `; at each hit parse the following integer (Kodkodi
numbers problems from 1; `j = j_plus_1 - 1`, 943-945 — parse failure
raises `SYNTAX ("Kodkod.read_next_problems", "expected number after
\"PROBLEM\"")`, 948-949) then call `read_next_outcomes j`, and recurse
until no marker remains. Returns `(ps, js)` accumulated in reverse.

`read_next_outcomes j (s, ps, js)` (915-934): find the next
`---OUTCOME---`; stop (returning the state) if there is none **or** if
a `*** PROBLEM ` marker occurs before it (916-920) — i.e. consume all
outcomes belonging to problem j (there are several under `-solve-all`).
For each outcome section body:

- ends with `"UNSATISFIABLE"` -> `j` added to unsat list `js` (926-927);
- else ends with `"SATISFIABLE"` -> `(j, read_next_instance s2)`
  consed onto `ps` (928-929);
- otherwise `raise SYNTAX ("Kodkod.read_next_outcomes", "unknown
  outcome " ^ quote outcome)` (930-932).

**Porting trap:** the UNSAT test must come first — `"UNSATISFIABLE"`
also ends with `"SATISFIABLE"`. Using `String.isSuffix` keeps the code
robust to Kodkodi's outcome variants (e.g. a `TRIVIALLY_` prefix)
without hard-coding them; the exact outcome vocabulary of Kodkodi is
not verifiable from these snapshots.

`read_next_instance s` (907-913): from the current position, find the
next `---INSTANCE---` (raise `SYNTAX ("Kodkod.read_next_instance",
"expected \"INSTANCE\" marker")` if absent), take its section body, and
run `extract_instance`.

### 3.2 Instance grammar (858-897)

Preprocessing `strip_blanks` (862-870): working on the
one-character-string list from `raw_explode`, delete all spaces except
a single space *between two identifier characters*
(`is_ident_char` = ASCII letter/digit/`_`/`'`/`$`, 858-860).

Grammar (Isabelle `Scan` combinators, 872-889):

```
instance    ::= "relations:" "{" assign,* "}"
assign      ::= rel_name "=" tuple_set
tuple_set   ::= "[" tuple,* "]"
tuple       ::= "[" atom,* "]"
atom        ::= "A" nat
rel_name    ::= ("s" nat | "r" nat | "m" nat "_" nat) "'"?
```

`scan_rel_name` (875-880) rebuilds the `n_ary_index`: `s`->arity 1,
`r`->arity 2, `m<n>_<j>`->(n, j); a trailing `'` maps j to `~j - 1`,
inverting `base_name`. `parse_list` admits empty lists (883), so
`relations:{}` and empty tuple sets `[]` parse. The result type is
`raw_bound list`.

`extract_instance` (891-897): `Scan.finite Symbol.stopper` over the
stripped symbol list with `Scan.error (!! ...)` converting any parse
failure into `SYNTAX ("Kodkod.extract_instance", "ill-formed Kodkodi
output")`.

Note the parser never needs the tuple-set *expressions* of §2.3 —
instances are always flat tuple lists.

### 3.3 Outcome classification and exit codes (1037-1056)

After the run, with `out`/`err` the captured stdout/stderr and `rc` the
exit code:

- `(ps, nontriv_js)` from `read_next_problems`, both reversed back to
  document order and mapped through `reindex` (1037-1040) — see §4.2;
  `js = triv_js @ nontriv_js` (1041).
- `first_error` (1043-1050): split stderr into trimmed lines
  (`trim_split_lines`), strip an optional trailing `"."`
  (`unsuffix`), optional prefixes `"Solve error: "` and `"Error: "`
  (`unprefix`, each under `perhaps (try ...)`), then take the first
  line that is neither empty nor `"EXIT"`; default `""`.
- Classification (1052-1055):
  - `not (null ps) orelse rc = 0` -> `Normal (ps, js, first_error)` —
    sat instances win even on nonzero exit;
  - `rc = 2` -> `TimedOut js` (Kodkodi's timeout exit code);
  - `rc = 130` -> re-raise interrupt (`Isabelle_Thread.raise_interrupt
    ()`; 130 = 128+SIGINT from the shell);
  - otherwise `Error (first_error or "Unknown error", js)`.

`SYNTAX` escapes `uncached_solve_any_problem` to the caller
(nitpick.ML catches it there; not in these snapshots).

## 4. Invocation protocol, batching, and the problem cache

### 4.1 Entry point and timeout

```sml
solve_any_problem : bool -> bool -> bool -> Time.time -> int -> int
                    -> problem list -> outcome   (* sig 168-169 *)
(* kodkod_scala debug overlord deadline max_threads max_solutions *)
```

`deadline` is an **absolute** time; `timeout0 = Time.toMilliseconds
(deadline - Time.now ())` (980). On the external-process path,
`timeout = timeout0 - fudge_ms` with `val fudge_ms = 250` (959-960,
981) — compensating for JVM + bash startup so Kodkodi's internal clock
does not outlive the caller's deadline. `timeout <= 0` returns
`TimedOut triv_js` without invoking anything (987).

`max_threads0 = 0` falls back to the Isabelle system option
`kodkod_max_threads` (974-977); the flag is passed to Kodkodi only when
`> 0` (1018). `solve_all = max_solutions > 1` (983).

### 4.2 Batching: many problems, one invocation

`uncached_solve_any_problem` (962-1057):

1. If some problem's formula is exactly `True` (`find_index`, 964),
   only that single problem is submitted (`indexed_problems =
   [(j, nth problems j)]`, 965-966) — any instance of it settles the
   batch.
2. Otherwise all problems that are not trivially false are submitted,
   paired with their original indices (967-969); trivially-false
   problems' indices become `triv_js`, reported as unsat without
   solving (970-971).
3. `reindex` (972) maps positions in the submitted list back to
   original indices; Kodkodi reports `*** PROBLEM k` with k the 1-based
   position in the `.kki` file, so parsed index `k-1` is mapped through
   `reindex` (1040).
4. Empty submission -> `Normal ([], triv_js, "")` (985-986).

All submitted problems are serialized into **one** `.kki` string
(989-995: `write_problem` into a `Buffer` behind an
`Unsynchronized.ref`) and solved by **one** Kodkodi run; multiple
`---OUTCOME---`/`---INSTANCE---` sections per problem arise under
`-solve-all`, and each sat outcome contributes one `(index, instance)`
pair to `Normal`'s first component.

### 4.3 The external command line (996-1028)

Temp files (954-956): `serial_string_and_temporary_dir overlord` —
normal mode: fresh `serial_string ()` suffix, directory
`$ISABELLE_TMP`; overlord mode: empty suffix, directory
`$ISABELLE_HOME_USER` (stable, user-visible). Paths
`<dir>/kodkodi<serial>.{kki,out,err}` (1000-1003).

The command (1013-1021), run via `Isabelle_System.bash` which returns
the shell exit code:

```
cd <temp_dir>;
"$KODKODI/bin/kodkodi" -max-msecs <timeout_ms>
    [-solve-all]                     (* iff max_solutions > 1 *)
    -max-solutions <max_solutions>   (* always passed *)
    [-max-threads <n>]               (* iff n > 0 *)
    < <kki_path> > <out_path> 2> <err_path>
```

- Input over **stdin** (shell `<` redirect of the written file), never
  a positional argument.
- stdout and stderr both go to files, read back whole with `File.read`
  (1022-1023).
- Cleanup: `remove_temporary_files` deletes all three files unless
  overlord (1005-1007), and runs both on success and via the
  `\<^try> ... finally` on any exception (1009-1027).
- `$KODKODI/bin/kodkodi` is a wrapper that execs
  `"$ISABELLE_TOOL" java $KODKODI_JAVA_OPT isabelle.kodkodi.Kodkodi
  "$@"` with classpath antlr-runtime-3.1.1, kodkod-1.5,
  kodkodi-1.5.7, sat4j-2.3 and `KODKODI_JAVA_LIBRARY_PATH =
  $KODKODI/jni/<platform>` [baseline]. JVM options thus live entirely
  in the wrapper/settings, not in kodkod.ML.

### 4.4 The problem cache (1059-1088)

`cached_outcome : ((int * problem list) * outcome) option
Synchronized.var` (1059-1061) — a **single-slot** cache.

`solve_any_problem` (1063-1088): when neither `debug` nor `overlord`,
look up `(max_solutions, problems)` against the cached key using
`AList.lookup` over `the_list (Synchronized.value cached_outcome)`
with equivalence = same `max_solutions`, same length, and pairwise
`problems_equivalent` (1073-1077; §1.5 — comments ignored, `delay`
setting ignored, solver compared on first two comma-fields only, so a
re-run that only changed timeouts/comments hits the cache). On miss,
solve; cache the result **only** when it is `Normal (_, _, "")` — i.e.
no stderr noise (1080-1087). `debug orelse overlord` bypasses the
cache entirely (1070-1071).

Rationale (from Isabelle NEWS [baseline]): Nitpick re-solves the same
batch when the user re-runs a command; one slot suffices.

## 5. kodkod_sat.ML: SAT solver configuration

### 5.1 Data model (20-29)

```sml
datatype sink = ToStdout | ToFile
datatype availability = Java | JNI
datatype mode = Batch | Incremental
datatype sat_solver_info =
  Internal of availability * mode * string list
| External of string * string * string list
      (* env var, executable, extra args *)
| ExternalV2 of sink * string * string * string * string * string
                * (Time.time -> string list)
      (* sink, env var, exec, SAT marker, instance-line prefix,
         UNSAT marker, timeout-dependent args *)
```

`to_secs min time = Int.max (min, (ms + 999) div 1000)` (29) — ceiling
seconds for external solvers' own time limits.

### 5.2 Full static table (`static_list`, 34-51)

| Nitpick name | Kind | Config source | Kodkodi-side value(s) | Markers / args |
|---|---|---|---|---|
| `CryptoMiniSat` | External | `$CRYPTOMINISAT_HOME`/`cryptominisat` | — | no extra args |
| `MiniSat` | ExternalV2, ToFile | `$MINISAT_HOME`/`minisat` | — | SAT=`SAT`, inst=``, UNSAT=`UNSAT`; `-cpu-lim=<ceil secs>` (36-37) |
| `zChaff` | ExternalV2, ToStdout | `$ZCHAFF_HOME`/`zchaff` | — | `Instance Satisfiable` / `` / `Instance Unsatisfiable` (38-39) |
| `RSat` | ExternalV2, ToStdout | `$RSAT_HOME`/`rsat` | — | `s SATISFIABLE` / `v ` / `s UNSATISFIABLE`; arg `-s` (40-41) |
| `Riss3g` | External | `$RISS3G_HOME`/`riss3g` | — | (42) |
| `BerkMin` | ExternalV2, ToStdout | `$BERKMIN_HOME`/(`$BERKMIN_EXE` or `BerkMin561`) | — | `Satisfiable          !!` / `solution =` / `UNSATISFIABLE          !!` (43-45; `BERKMIN_EXE` read at 32) |
| `BerkMin_Alloy` | External | `$BERKMINALLOY_HOME`/`berkmin` | — | (46) |
| `SAT4J` | Internal Java, Incremental | always available | `DefaultSAT4J` | (47) |
| `SAT4J_Light` | Internal Java, Incremental | always available | `LightSAT4J` | (48) |
| `Lingeling_JNI` | Internal JNI, Batch | needs JNI dir | `Lingeling` | (49) |
| `CryptoMiniSat_JNI` | Internal JNI, Batch | needs JNI dir | `CryptoMiniSat` | (50) |
| `MiniSat_JNI` | Internal JNI, Incremental | needs JNI dir | `MiniSat` | (51) |

List order **is** preference order: `smart_sat_solver_name = fst o hd o
dynamic_list Time.zeroTime` (80). With no external `*_HOME` env vars
set, the first configured entry is `SAT4J` — the pure-Java,
always-available default (and the PLAN §3.5 default for HOL4).

### 5.3 Availability gating (`dynamic_entry_for_info`, 64-74)

- `Internal (Java, mode, ss)`: available unless (incremental requested
  and mode = Batch).
- `Internal (JNI, mode, ss)`: additionally requires some component of
  `$KODKODI_JAVA_LIBRARY_PATH` (split on the path separator) to be an
  existing directory (68-69).
- `External`/`ExternalV2`: only in non-incremental mode, and only if
  `getenv HOME_VAR <> ""` (62, 70-73).

### 5.4 How the choice reaches the .kki (53-62, 82-97)

`sat_solver_spec timeout name` returns `(name, args)` where `args` is
the string list that becomes the `solver:` setting's value elements:

- Internal: just the Kodkodi solver name, e.g. `["DefaultSAT4J"]`
  (64-65).
- External(V2) (`dynamic_entry_for_external`, 53-62):
  `["External"|"ExternalV2", <abs path> ( = $HOME_VAR/exec, with
  platform exe suffix), <inpath> ( = name ^ serial_string() ^ ".cnf",
  the DIMACS temp file Kodkodi will write), (V2 only:) "out" if
  ToFile else "", m1, m2, m3, args...]`.

The assembly of these elements into the final `("solver", "...")`
setting string (comma-separated, each element double-quoted) happens in
nitpick.ML, outside these snapshots — **unverified here**, but implied
by `chop_solver` (kodkod.ML 485) and the literal
`("solver", "\"DefaultSAT4J\"")` in nitpick_tests.ML 22.

Errors (82-97): unknown name vs known-but-unconfigured produce distinct
`error` messages listing supported/configured solvers.

## 6. nitpick_tests.ML and its port

### 6.1 What the tests are

`nitpick_tests.ML` is a **round-trip test of the Nitpick->Kodkod
translation stack**, not of kodkod.ML alone. Each test (46-184) is a
nut-layer (Nitpick's intermediate language) equality proposition
asserting that converting a free variable between two representations
(`cast_to_rep`, 24) and back is the identity:

- reps exercised: `Formula Neut`, `Atom (k, 0)`, `Struct [...]`,
  `Vect (k, R)`, `Func (R1, R2)` — the conversion matrix in the
  comment at 37-44;
- 22 named tests: `rep_conversion_formula_formula`, `_atom_atom`,
  `_struct_struct_1..3`, `_vect_vect_1..4`, `_func_func_1..2`,
  `_atom_formula_atom`, `_atom_struct_atom1`, `_atom_struct_atom_2`,
  `_atom_vect_func_atom_1..3`, `_atom_func_vect_atom_1..3` and `_5`,
  `_atom_vect_atom`, `_atom_func_atom`, `_struct_atom1_1`.

`problem_for_nut` (186-209) builds a Kodkod `problem` per test:
negate the proposition (`Op1 (Not, ...)`, 197), translate with
`kodkod_formula_from_nut` under `kodkod_constrs peephole_optim
nat_card int_card j0` with `nat_card = 4`, `int_card = 9`, `j0 = 0`,
`peephole_optim = true` (188-193); bounds from
`bound_for_plain_rel`, `univ_card` computed by Nitpick's `univ_card`,
declarative axioms conjoined via `fold_rev s_and` (200-204); settings
`[("solver", "\"DefaultSAT4J\"")]` (22); `comment = name` and empty
`tuple_assigns`/`int_bounds`/`expr_assigns` (206-208).

`run_all_tests` (211-224): solve **all 22 problems in one batch** with
`max_threads = 1`, `max_solutions = 1`; success iff the outcome is
`Kodkod.Normal ([], _, _)` — every negated identity is UNSAT
(222-223). Any sat instance, timeout, or error is a test failure
(`error "Tests failed"`).

### 6.2 Porting to HOL4 selftests

The tests depend on `Nitpick_{Rep,Nut,Kodkod,Peephole}` — i.e. on the
M3 ports `Refute_ModelFinder_{Rep,Nut,Kodkod,Peephole}` — so they belong to the
MF layer of `src/HolRefute/selftest.sml`, not to `Refute_Forl` alone.
Recommended three-tier structure (matching PLAN §5):

1. **Serializer goldens (no JVM):** hand-written `Refute_Forl.problem`
   values covering every constructor, every naming scheme (incl.
   negative indices), the precedence/associativity corners of §2.4
   (e.g. `Sub (i, Sub ...)` right-parens, `Implies` right-assoc,
   `IfNo` vs `Project`), settings/univ/bounds/int_bounds layout, and
   the `out_outmost_f` conjunct splitting — serialized against golden
   `.kki` files checked into `src/HolRefute/tests/`. Requires the
   header timestamp to be suppressible or injectable (§9, Q10).
2. **Parser tests (no JVM):** captured Kodkodi transcripts (sat,
   unsat, solve-all multi-instance, multi-problem batches, timeout,
   garbage) in `src/HolRefute/tests/`, fed to the ported
   `read_next_problems`/`extract_instance`; assert exact
   `raw_bound`s, including primed relation names -> negative indices,
   and that malformed input raises the ported SYNTAX exception. These
   run unconditionally in selftest.
3. **Live round-trips (gated on `Refute_Forl.is_configured()`):**
   (a) direct FORL problems with known outcomes (a trivially sat
   `some s0` under an exact bound; an unsat `no univ`-style problem;
   a two-problem batch mixing sat/unsat; a `-solve-all` case), checking
   `Normal` payloads; (b) once `Refute_ModelFinder_{Rep,Nut,Kodkod}` exist, the
   22 rep-conversion tests verbatim (same cards, same batch-of-22,
   expect `Normal ([], _, _)`). Gate with the HolSmt pattern: print
   `"(Kodkodi not configured, some tests will be skipped.)"` and make
   the test functions `Lib.K ()` when unconfigured
   (src/HolSmt/selftest.sml 28-35, 103-107).

## 7. HOL4 porting map

Every Isabelle facility used by the three files, with the verified
HOL4/Poly-ML replacement. "custom" = a few-line local definition in
`Refute_Forl`. HOL4 items were confirmed to exist by reading the named
file at the named line.

### 7.1 Straightforward replacements

| Isabelle facility (use site) | HOL4 replacement (verified location) |
|---|---|
| `Buffer.empty/add/content` + `Unsynchronized.ref` (992-995) | pass `write_problem` an `out` callback writing to the open `.kki` `TextIO.outstream` directly (the `out : string -> unit` abstraction already exists at 688); if an in-memory string is ever needed, a `string list ref` + `String.concat o List.rev`, or `DString` (src/portableML/DString.sig) |
| `Unsynchronized.ref/change` (992-993) | `Unsynchronized.change` — src/portableML/poly/Unsynchronized.sml:12-13 |
| `Synchronized.var/value/change` (1060, 1076, 1083) | `Synchronized` — src/portableML/poly/Synchronized.sml:10-15 (same Isabelle-derived API) |
| `AList.lookup/defined` (970, 1073; kodkod_sat 88-90) | `AList` — src/portableML/AList.sig:10-11 (Isabelle's alist.ML, identical signature/argument order) |
| `getenv` (955-956; kodkod_sat 32, 62, 68) | `OS.Process.getEnv` (HolSmt precedent: src/HolSmt/Z3.sml:24) or `Portable.getEnv` (Portable.sig:227). NB Isabelle's returns `""` when unset; wrap accordingly |
| `Isabelle_System.bash cmd` -> rc (1013) | see §7.2 (owner decision) |
| `File.write` (1011) | `TextIO.openOut/output/closeOut`; HolSmt helper `Library.write_strings_to_file` (src/HolSmt/Library.sml:38) |
| `File.read` (1022-1023) | `TextIO.openIn` + `TextIO.inputAll` (precedent src/HolSmt/Z3.sml:56-57) |
| `File.rm`/`try File.rm` (1007) | `OS.FileSys.remove path handle _ => ()` (precedent SolverSpec.sml:79) |
| `Path.explode`, `File.bash_path`, `Bash.string` (1000, 1013, 1019-1021) | plain strings; shell-quote with `Systeml.protect` (tools/Holmake/Systeml.sig:8, impl Systeml.sml:24) |
| `\<^try> ... finally` (1009-1027) | `Portable.finally` (src/portableML/Portable.sig:43); exact pattern in SolverSpec.make_solver (src/HolSmt/SolverSpec.sml:76-83) |
| `Time` arithmetic, `Time.toMilliseconds` (980-981) | SML Basis `Time` (identical) |
| `Timeout.end_time` (tests 216) | compute `deadline = Time.now () + timeout` at the call site; `Timeout.apply` exists at src/portableML/poly/concurrent/Timeout.sig:4 for the orchestration layer |
| `Isabelle_Thread.raise_interrupt ()` (1054) | `raise Exn.Interrupt` / `Exn.interrupt ()` (src/portableML/poly/Exn.sml:56-58, `= Thread.Thread.Interrupt`) |
| `Options.default_int kodkod_max_threads` (976) | `Multithreading.max_threads ()` (src/portableML/poly/Multithreading.sml:45; uses `Thread.numProcessors`, line 34) or simply omit `-max-threads` when the config value is 0 and let Kodkodi pick — see §9 Q8 |
| `error` (kodkod_sat 90-96) | `raise Feedback.mk_HOL_ERR "Refute_ForlSat" ...` |
| `serial ()`/`serial_string ()` (956; kodkod_sat 56) | no equivalent with the same semantics; `Portable.unique_tmp_suffix` is pid-only (src/portableML/poly/MLSYSPortable.sml:81-82) — see §9 Q2. Recommended: pid ^ "_" ^ `Portable.make_counter{init=0,inc=1}` (Portable.sig:104), or `OS.FileSys.tmpName ()` (HolSmt precedent, SolverSpec.sml:24) |
| `File.platform_path (Path.variable home + Path.platform_exe (Path.basic exec))` (kodkod_sat 58) | `getEnv home ^ "/" ^ exec` (+ `".exe"` when `Systeml.OS = "winNT"`); `OS.Path.concat` |
| `File.is_dir` over `Path.split (getenv ...)` (kodkod_sat 68) | `String.fields (fn c => c = #":")` + `OS.FileSys.isDir` (with `handle _ => false`) |

### 7.2 Process invocation (the one facility needing a decision)

Isabelle's `Isabelle_System.bash` returns the shell's **integer exit
code**, which §3.3 depends on (`rc = 2` timeout, `rc = 130`
interrupt). HOL4's `Systeml.system_ps` is just `OS.Process.system`
(tools/Holmake/Systeml.sml:57) returning the abstract
`OS.Process.status`; HolSmt only ever ignores it or tests
`isSuccess`. Two viable Poly/ML-on-Unix routes (HolRefute is
Poly-gated per PLAN §3):

1. `Unix.execute ("/bin/sh", ["-c", cmd])` then
   `Posix.Process.fromStatus (Unix.reap proc)` giving
   `W_EXITED | W_EXITSTATUS w | W_SIGNALED s | ...` — precedent for
   the `Unix` structure in the repo:
   src/postkernel/prooftrace/ProofTraceParser.sml:6.
2. `OS.Process.system cmd` and decode the status with
   `Posix.Process.fromStatus` (the Poly/ML `OS.Process.status` on Unix
   is the raw wait status). Less self-documenting than (1).

Recommendation: (1); it also yields the child pid should we later want
hard kills on timeout. Windows has no `Unix`/`Posix` structures —
Kodkodi support would be Unix-only initially (§9 Q1).

### 7.3 Isabelle library idioms -> HOL4 idioms

| Isabelle (site) | HOL4 |
|---|---|
| `fold` (319 etc.), `#>` | `Portable.rev_itlist` is Isabelle's `fold`; define local `fun fold f = Portable.rev_itlist f` and `infix #>` (2-line local defs; neither name exists in Portable/Lib — verified by grep) |
| `|>`, `|>>`, `||>`, `apfst`, `apsnd` (1039-1040) | identical in Portable (Portable.sig:6-13) and Lib |
| `find_index` (964) | `Lib.index` **raises** on no-match (src/prekernel/Lib.sml:87-93) unlike Isabelle's `~1`; wrap: `Lib.index p l handle HOL_ERR _ => ~1`, or restructure with an option |
| `nth`, `take`, `null`, `the` | `List.nth`, `List.take`, `List.null`, `valOf` |
| `0 upto n` (969-971) | `Portable.upto` (Portable.sig:87) |
| `~~` (969) | `ListPair.zip` / `Lib.zip` |
| `filter_out` (967, 970) | `Portable.filter_out` (Portable.sig:75) |
| `AList`, `the_list`, `the_default` (1076, 1050) | `AList` (above); `Portable.the_list`/`the_default` (Portable.sig:55-56; also poly/fromIsabelle/CoreLib.sml) |
| `map_filter` (kodkod_sat 77) | `List.mapPartial` |
| `distinct (op =)` (kodkod_sat 86) | `Lib.mk_set` |
| `space_explode ","` (485) | `String.fields (fn c => c = #",")` |
| `commas` (537 etc.) | `String.concatWith ", "` |
| `implode` (838, 874) | `String.concat` (on string lists) |
| `translate_string` (529) | `String.translate` over chars (the three cases are single-char) |
| `prefix_lines "// "` (533) | custom: `String.concatWith "\n" (map (fn l => "// " ^ l) (String.fields (fn c => c = #"\n") s))` |
| `signed_string_of_int` (593, 806) | **custom, correctness-critical**: `fn i => if i < 0 then "-" ^ Int.toString (~i) else Int.toString i` (SML `Int.toString` emits `~`) |
| `string_of_int` | `Int.toString` |
| `quote` (932; kodkod_sat 86, 91) | `Portable.quote`/`Lib.quote` (src/portableML/Portable.sml:531 — plain `"..."` wrapping, same as Isabelle) |
| `try f` (1007, 1046) | `Lib.total f` |
| `perhaps` (1046-1048) | custom: `fun perhaps f x = Option.getOpt (f x, x)` composed with `Lib.total` |
| `unsuffix`/`unprefix` (1046-1048) | custom via `String.isSuffix/isPrefix` + `String.substring/extract` |
| `trim_split_lines` (1044) | custom: split on `#"\n"`, trim whitespace/CR per line |
| `find_first` (1049) | `List.find` |
| `not_equal #" "` (943) | `fn c => c <> #" "` |
| `String.isSuffix` (926-928), `Substring.*` (903-946), `Int.fromString`, `List.app` | SML Basis, identical in Poly/ML |
| `Math.ln`, `floor`, `Real.fromInt` (446-447) | SML Basis `Math.ln`, `Real.floor`, `Real.fromInt` |
| `raw_explode` (897) | `Portable.explode` (Portable.sig:209) gives 1-char strings; **recommended instead**: rewrite the parser over `char list` (`String.explode`) — see next row |
| `Scan` combinators, `Symbol.is_ascii_letter/digit`, `Symbol.stopper`, `$$`, `!!`, `Scan.this_string/finite/error/option/repeat1` (858-897) | **no equivalent anywhere in src/ (verified by repo-wide grep for `structure Scan`/`Scan.`)**. The instance grammar (§3.2) is regular and tiny; hand-roll ~40 lines of recursive-descent over `char list` (with `Char.isAlpha/isDigit` replacing `Symbol.is_ascii_*`), raising the ported SYNTAX exception on failure. Do not import a combinator library for this |
| `ATP_Util.timestamp ()` (852) | `Date.fmt "%Y-%m-%d %H:%M:%S" (Date.fromTimeLocal (Time.now ()))`; make it injectable for golden tests (§9 Q10) |
| `Config.T`, `Attrib.setup_option_bool`, `\<^system_option>` (976, 1090) | refs in the `Refute_Core` config record / `Feedback.register_trace`-style knobs |

### 7.4 Facilities with no good HOL4 equivalent (owner-decision candidates)

1. **Shell execution with exit-code capture** — §7.2 (mechanism choice;
   Unix-only either way).
2. **`serial_string ()`** — session-unique monotonic ids; pid+counter
   or `OS.FileSys.tmpName` (§9 Q2).
3. **`$ISABELLE_TMP` / `$ISABELLE_HOME_USER`** — HOL4 has no managed
   per-session temp dir or per-user state dir; nearest analogues are
   `OS.FileSys.tmpName ()`'s directory and the current directory /
   `$HOME` (§9 Q3).
4. **The Kodkodi launcher itself** — kodkodi-1.5.7's `bin/kodkodi`
   wrapper execs `$ISABELLE_TOOL java ...` [baseline], which does not
   exist outside Isabelle; pointing `HOL4_KODKODI` at the Isabelle
   contrib component may therefore *not* work as-is (§9 Q6).

## 8. Deliberately not ported

- **The Scala/in-JVM path** (sig 170; 962 `kodkod_scala` parameter;
  979 `external_process`; 1029-1035 the `XML.Encode`/`YXML`/
  `\<^scala>\<open>kodkod\<close>` round-trip; 1090 the
  `kodkod_scala` option). It exists to avoid JVM startup inside a
  running Isabelle/Scala session; HOL4 has no resident JVM, and
  Isabelle itself reverted the default to the external process for
  robustness of timeouts [baseline]. Dropping it removes the only
  consumer of XML/YXML and the `Config`/`Attrib`/system-option
  plumbing, and lets `write_problem` stream to disk instead of
  buffering the whole `.kki` in memory. Consequence: the
  `kodkod_scala`/`overlord` disjunction at 979 collapses —
  `external_process` is always true and `fudge_ms` always applies.
- **System options** `kodkod_scala`, `kodkod_max_threads` as *Isabelle
  options* (976, 1090) — replaced by Refute config (the max-threads
  *value* survives as config + `-max-threads`).
- **`Isabelle_Thread.raise_interrupt`** as a distinct facility — plain
  `raise Exn.Interrupt` suffices under HOL4's portableML thread model.
- **PIDE-specific bits**: there are none in kodkod.ML itself beyond
  the Scala path (verified — no `Output`/`Markup`/`Position` uses);
  nitpick_tests.ML's `Proof.context`/`Nitpick_Commands.default_params`
  usage (211-218) is replaced by the HOL4 selftest driver and Refute
  config defaults.
- **`Attrib.setup_option_bool`** registration (1090) — attribute
  syntax has no HOL4 analogue; not needed.
- kodkod_sat.ML's **`berkmin_exec` compatibility shim** (31-32,
  `BERKMIN_EXE`) can be kept trivially, but the comment ("for
  compatibility with \"SAT_Solver\"") refers to Isabelle's SAT
  interface; whether HOL4 keeps Isabelle's env-var names at all is §9
  Q11.

Everything else — AST, serializer, parser, batching, reindexing,
fudge, cache, solver table and gating — ports 1:1 (PLAN §3.5 lists
`Refute_Forl` including cache/solve_all/fudge as straight ports).

## 9. Open design questions

Q1. **Process mechanism & platform scope.** `Unix.execute`+`reap` vs
`OS.Process.system`+`Posix.Process.fromStatus` (§7.2); either commits
Kodkodi support to Unix (Poly/ML). Is `is_configured () = false` on
Windows acceptable? (Recommend: yes; QC backends unaffected.)

Q2. **Temp-file naming.** Isabelle: `kodkodi<serial>.{kki,out,err}` in
`$ISABELLE_TMP`. Options: (a) `OS.FileSys.tmpName ()` thrice (HolSmt
pattern, SolverSpec.sml:24-25 — but names carry no extension and land
wherever tmpName puts them, and the `.kki` basename is then opaque in
debugging); (b) pid + session counter suffix in a chosen dir,
preserving the `kodkodi<id>.kki` scheme (recommended — greppable in
overlord mode, collision-free across concurrent HOL sessions and
within one).

Q3. **Overlord/debug lifecycle.** Isabelle keeps files (stable names,
`$ISABELLE_HOME_USER`) in overlord mode and skips deletion. Where do
kept files go in HOL4 — current directory, `$HOME`, or a
`HOLDIR`-relative scratch? Also: HolSmt gates retention on
`!Library.trace >= 4` (SolverSpec.sml:78) — should Refute reuse its own
trace level instead of a separate overlord flag, or keep Nitpick's
`overlord` config (which also disables the cache and the serial
suffix, 954-956, 1070)?

Q4. **stdin vs file.** Keep Isabelle's write-file-then-`< file`
(recommended: preserves overlord debugging, keeps the command line
short) vs piping the kki through `Unix.execute` streams (no input temp
file, but nothing to inspect post-mortem).

Q5. **stderr routing and surfacing.** Keep the `2> err_path` capture +
`first_error` line-filter (1043-1050) verbatim; decide how
`Normal (_, _, first_error <> "")` and `Error` surface in Refute
verdicts (`Potential [reason]` vs `Unknown`), and whether raw
stderr is echoed at a trace level.

Q6. **`HOL4_KODKODI` semantics and the launcher.** PLAN D5/§3.5 says:
directory (`$HOL4_KODKODI/bin/kodkodi`) or direct executable path. But
the kodkodi-1.5.7 `bin/kodkodi` wrapper requires `$ISABELLE_TOOL`
[baseline]. Decide: (a) require a self-contained kodkodi installation
(document building one); (b) ship/emit our own launcher line —
`java $HOL4_KODKODI_JAVA_OPT -cp <jars> -Djava.library.path=$KODKODI/jni/<platform>
isabelle.kodkodi.Kodkodi "$@"` — when `HOL4_KODKODI` points at the
component; (c) both, probing which works. (b/c) needs a JVM-locating
story (`JAVA_HOME`? `java` on PATH?).

Q7. **`is_configured` probe depth.** Env-var-set-and-nonempty only
(Z3.is_configured pattern, Z3.sml:23-26) vs existence check of the
executable vs a live probe (run kodkodi on a trivial problem / `-help`
to verify the JVM works). Note the anti-pattern to avoid: `Z3version`
runs the solver **at structure load time** (Z3.sml:63-79) — Refute_Forl
must not exec anything at Holmake build time; any live probe must be
lazy and memoized (a `Synchronized.var` holding `bool option`).

Q8. **max_threads default.** Isabelle maps 0 -> system option (976).
Port options: 0 -> omit `-max-threads` (Kodkodi's own default), or
0 -> `Multithreading.max_threads ()`. Also: selftest determinism
(nitpick_tests pins `max_threads = 1`, line 217) suggests defaulting
the *selftest* to 1 regardless.

Q9. **Cache scope.** Keep the single-slot `Synchronized` cache keyed
by `(max_solutions, problems_equivalent)` with the only-cache-clean-
`Normal` rule (1080-1086), or drop it for M3 and add it when the MF
driver's re-run pattern exists? (Recommend: keep — it is ~25 lines and
PLAN §3.5 names it a straight port.)

Q10. **Deterministic serializer header.** The `// <timestamp>` line
(852) breaks golden-file tests. Make the header a parameter of
`write_problem` (or a config'd generator string, defaulting to
"generated by HOL4 Refute" + timestamp, with the selftest injecting a
constant).

Q11. **External SAT solver env-var surface.** Keep Isabelle's names
(`MINISAT_HOME`, `CRYPTOMINISAT_HOME`, ..., `KODKODI_JAVA_LIBRARY_PATH`,
`BERKMIN_EXE`) so existing Isabelle installations work, vs `HOL4_*`
prefixed names for consistency with `HOL4_KODKODI`/`HOL4_Z3_EXECUTABLE`,
vs both (HOL4_* overriding). PLAN §3.5 only fixes "SAT4J default;
external-solver env vars optional".

Q12. **JNI availability on the HOL4 side.** `dynamic_entry_for_info`
gates JNI solvers on `KODKODI_JAVA_LIBRARY_PATH` (kodkod_sat 68) — an
Isabelle-settings variable users won't have outside Isabelle. If we
ship our own launcher (Q6b), derive the JNI dir as
`$HOL4_KODKODI/jni/<platform>` and gate on its existence instead.

Q13. **Where `sat_solver_spec`'s temp `.cnf` name lands.** The
`inpath` (kodkod_sat 56) is created *by Kodkodi* relative to its
working directory — which the invocation sets to `temp_dir` via `cd`
(1013). Preserving the `cd` is therefore required for external SAT
solvers even though the kki/out/err paths are absolute; keep it.

Q14. **Interrupt propagation.** rc = 130 -> `raise Exn.Interrupt`
matches HOL4's Poly interrupt model, but the shell only returns 130 if
the JVM died from SIGINT; a HOL4-side `Timeout.apply` around the whole
call may also interrupt while the child lives. Decide whether the
invocation must kill the child on interrupt (argues for
`Unix.execute` + `Unix.kill`, Q1) — Isabelle relies on bash process
groups here, which `OS.Process.system` does not replicate.
