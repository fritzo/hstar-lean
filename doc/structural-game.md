# A structural alternating game

The game can use **S, K, J and application alone** as its syntax.
The pure programs for validation, comparison, evaluation, enumeration
and transition contain no numerical indexing or decoding. A, P and MU
build the validator. They need no extra syntax constructors.

The main Lean instance is
[`Structural.arena`](../Hstar/Oracle/ScottGame.lean) in
`Hstar.Observation.Completion`. See also the
[general game equations](subgoal-evaluation.md) and the
[rule sketch](structural-game.theory).

## What is a code?

Use a disambiguated sum with a product in the application branch.
Write F for K I. The constructor equations are

```text
T(S)   = inl (inl I)
T(K)   = inl (inr K)
T(J)   = inl (inr F)
T(t u) = inr (pair T(t) T(u))
```

[ScottTree](../Hstar/Oracle/ScottTree.lean) works over any testable
alphabet. Here the alphabet is Unit + Bool. The recursive shape is
MU of the operation taking X to the sum of the alphabet and X times X.
The sum and product casts use the existing A-based polynomial machinery.
A separate least fixed point checks the chosen branch, requiring both
fields of an application. Finally

```text
CODE  = P shape (fun x => check x BOT)
VALID = check composed with CODE
```

The extra conjunct propagates a test error to the whole code. This
matters even if the erroneous field itself is already a fixed point.
Inverting a *finite unfolding* of the passing test gives the finite
tree. [ScottSyntax](../Hstar/Oracle/ScottSyntax.lean) proves exact
structural equality and evaluation. Equality separates the codes in
order, so the completed total-data theorem applies.

[ScottCode](../Hstar/Oracle/ScottCode.lean) proves, for all completed x,

```text
CODE x = x and check x = I    iff   x = T(t) for some t
VALID x = I                   iff   CODE x = T(t) for some t
VALID x = TOP                 iff   CODE x = TOP
```

The term is unique. In particular `Structural.maximal` says that if
T(t) <= x, then CODE x is either T(t) or TOP. A strictly larger fixed
value with a passing test is impossible. Joining distinct trees gives
TOP after casting. This closes the `larger_fixed` loophole.

A raw value can still be partial. Every passing input is evaluated
**after casting**, and comparison uses exactly the same tree. A forged
raw evaluation as in `false_leaf` cannot change a passing program's
obligations. No claim about the raw evaluator on arbitrary junk is needed.

## Enumeration, transition and choice

[ScottEnum](../Hstar/Oracle/ScottEnum.lean) takes the least solution of

```text
enum f = f T(S) | f T(K) | f T(J)
       | enum (fun x => enum (fun y => f (inr (pair x y))))
```

Here | denotes join. The theorem `enum_le` tests the result against any
completed bound. Every finite unfolding stays below the bound if all
trees do, and structural induction gives the converse. This works
for arbitrary pure callbacks, including ones that duplicate their input.
Joining the trees before applying the callback would lose that property.

```text
RUN x = VALID x (EVAL (CODE x))
R x   = BOOX (RUN x)
E x   = enum (fun y => box (pair x y) | box (pair y x))
ME    = M E
```

M is the least X closed under BOOX y R <= X E implying y <= X.
The matching probe for a requested code a tests each offered x by
VALID x (eqCode (CODE a) (CODE x)). ASK gates the lookup by VALID a
and applies SEMI. The resulting pure transition and the definition of
M need neither an evaluator for arbitrary semantic values nor an
operation turning such values into syntax.

| Input x | R x | ASK x | box x <= M |
| --- | --- | --- | --- |
| VALID x = BOT | BOT | BOT | Always |
| CODE x = T(t) | BOOX D(t) | I on a win, BOT on a loss | D(t) <= ME |
| CODE x = TOP | TOP | TOP | Never |

D(t) denotes the program's behavior. In particular an invalid output
from a *valid* program yields R x = TOP and ASK x = BOT. A malformed
code itself can instead yield ASK x = TOP. Even x = BOT witnesses why
testing ASK x = I alone misses some members.

The shared [Arena](../Hstar/Oracle/Arena.lean) proofs specialize without
further hypotheses. In the following table d denotes `Structural.arena`.

| Result | Lean declarations |
| --- | --- |
| Exact probe and unary answers | `d.game_readout`, `Structural.ask_code` |
| Choice and conjunction | `d.fork_iff`, `d.either_way`, `d.both`, `d.clause_iff` |
| Seeds, error and range | `d.leaf`, `d.contradiction`, `d.ask_bot`, `d.ask_clash`, `d.ask_semi` |
| Self-reference and quantification | `d.loop_loses`, `d.game_all_num`, `Structural.all_code` |
| Exact coanalytic answers and hyperarithmetical decisions | `d.game_answers`, `d.game_boolean` |
| Universality on completed values | `Structural.game_universal`, `Structural.ask_universal` |
| First stabilization at the Church–Kleene ordinal | `Structural.game_sharp` |

The external lower bound still uses numerical graph vertices. The
[compiler](../Hstar/Oracle/GameStrength.lean) constructs application
syntax directly for each query. The conversion `pack` consumes existing
free Scott syntax, including for the self-referential example. The
older `GoalCode.arena` adapter retains its own numerical implementation.

## A small rule experiment

Use [structural-game.theory](structural-game.theory) with the base
order, SK, join, closures, A and types laws. CI means box. ME names
the completed result directly. The file never introduces bare E.
The first block, through the readout rules, uses at most one variable.
The two optional blocks use at most two. No quoting or definability
predicate is needed. This fragment uses named constants. Leastness remains a semantic
condition. Minimality of the rule count is open.

* The essential reflection rules are BOOX M = M, M R <= ME, and
  BOOX x R <= ME implying x <= M. Monotonicity supplies the other
  direction. Keep the boxed equivalence as a shortcut for both order
  and failure of order. M and ME are strict and preserve binary joins.
* [ScottRules](../Hstar/Oracle/ScottRules.lean) proves `membership`
  on every input. The test ASK x = VALID x needs the additional
  inequality ASK x <= I to exclude errors. The theorem `map_cast`
  removes CODE inside any callback to M.
* ENV is the join of the two outer constructors applied to TOP.
  M <= box ENV and ME <= box (pair ENV ENV). Outside ENV, CODE
  and R return TOP. Outside box TOP, a RUN result forces R to TOP.
  The output check must respect the validity gate. These envelopes
  give necessary conditions only.
* For a canonical pair, `fork_iff` and the exact answers turn membership
  in ME into I <= ASK x | ASK y. The two guards per field certify
  canonicity. The optional NODE evaluator equation follows by unfolding
  the evaluator once and projecting the constructed pair, even on raw
  fields. Only the cast, passing and conjunction rules require canonical
  children. Suppressing contraposition on the data checks leaves the
  two choice comparisons available in both directions.

One compilation experiment gave the following sizes, summing the byte
counts of optimized plans. The core stops before the first optional
block. The full sketch adds fourteen nullary names to the base signature.

| Version | Ground facts | Rewrite equations | Plan bytes |
| --- | ---: | ---: | ---: |
| Base | 2308 | 122 | 109336 |
| Base and core | 2352 | 130 | 115143 |
| Base and full sketch | 2392 | 132 | 122468 |

These sizes measure the compiler output only. Saturation cost, decision
density and proof lengths remain unmeasured. The theory text was compiled
separately from Lean. The Lean proofs establish the semantic laws and
do not certify the rule translator.

## Review

```sh
lake build Hstar.Oracle.ScottRules
lake test
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.Oracle.ScottRules
```
