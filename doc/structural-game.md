# A structural alternating game

The game can use **S, K, J and application alone** as its syntax.
The pure programs for validation, comparison, evaluation, enumeration
and transition contain no numerical indexing or decoding. A, P and MU
build the validator. They need no extra syntax constructors.

The main Lean instance is
[`Structural.arena`](../Hstar/Oracle/ScottGame.lean) in
`Hstar.Observation.Completion` (with a shape-agnostic Huffman generalization
in [`HuffmanCode`](../Hstar/Oracle/HuffmanCode.lean) and
[`CompletedHuffmanGame`](../Hstar/Pomagma/CompletedHuffmanGame.lean)). See
also the [general game equations](subgoal-evaluation.md).

> **Note:** For downstream oracle theories, the alternating game
> (`WIN`/`QWIN`/`TESTWIN`) is superseded by the stratified comparison oracle
> `OLESS`/`QLESS` over the same Hybrid Literal-Huffman `CodeShape` in
> [`HybridQLess`](../Hstar/Oracle/HybridQLess.lean) and
> [`CompletedHybridOracle`](../Hstar/Pomagma/CompletedHybridOracle.lean)
> (see [quoting-oracle.md](quoting-oracle.md)), which preserves Pi-1-1 /
> Delta-1-1 strength while avoiding `WIN`'s anti-tone `BOT` bias.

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
CODE     = P shape (fun x => check x BOT)
TESTCODE = check composed with CODE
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
TESTCODE x = I                iff   CODE x = T(t) for some t
TESTCODE x = TOP              iff   CODE x = TOP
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
RUN x  = TESTCODE x (EVAL (CODE x))
STEP x = BOOX (RUN x)
E x    = enum (fun y => box (pair x y) | box (pair y x))
QWIN   = WIN E
```

`WIN` is the least `X` closed under `BOOX y STEP <= X E` implying `y <= X`.
The matching probe for a requested code `a` tests each offered `x` by
`TESTCODE x (eqCode (CODE a) (CODE x))`. `TESTWIN` gates the lookup by
`TESTCODE a` and applies `SEMI`. The resulting pure transition and the
definition of `WIN` need neither an evaluator for arbitrary semantic values
nor an operation turning such values into syntax.

| Input x | STEP x | TESTWIN x | box x <= WIN |
| --- | --- | --- | --- |
| TESTCODE x = BOT | BOT | BOT | Always |
| CODE x = T(t) | BOOX D(t) | I on a win, BOT on a loss | D(t) <= QWIN |
| CODE x = TOP | TOP | TOP | Never |

D(t) denotes the program's behavior. In particular an invalid output
from a *valid* program yields `STEP x = TOP` and `TESTWIN x = BOT`. A
malformed code itself can instead yield `TESTWIN x = TOP`. Even `x = BOT`
witnesses why testing `TESTWIN x = I` alone misses some members.

The shared [Arena](../Hstar/Oracle/Arena.lean) proofs specialize without
further hypotheses. In the following table d denotes `Structural.arena`.

| Result | Lean declarations |
| --- | --- |
| Exact probe and unary answers | `d.game_readout`, `Structural.testwin_code` |
| Choice and conjunction | `d.fork_iff`, `d.either_way`, `d.both`, `d.clause_iff` |
| Seeds, error and range | `d.leaf`, `d.contradiction`, `d.ask_bot`, `d.ask_clash`, `d.ask_semi` |
| Self-reference and quantification | `d.loop_loses`, `d.game_all_num`, `Structural.all_code` |
| Exact coanalytic answers and hyperarithmetical decisions | `d.game_answers`, `d.game_boolean` |
| Universality on completed values | `Structural.game_universal`, `Structural.testwin_universal` |
| First stabilization at the Church–Kleene ordinal | `Structural.game_sharp` |

The external lower bound still uses numerical graph vertices. The
[compiler](../Hstar/Oracle/GameStrength.lean) constructs application
syntax directly for each query. The conversion `pack` consumes existing
free Scott syntax, including for the self-referential example. The
older `GoalCode.arena` adapter retains its own numerical implementation.

## Low-arity algebraic laws

[ScottRules](../Hstar/Oracle/ScottRules.lean) and
[CompletedHuffmanGame](../Hstar/Pomagma/CompletedHuffmanGame.lean) prove the
low-arity laws over all completed inputs:

* The essential reflection rules are `BOOX WIN = WIN`, `WIN STEP <= QWIN`,
  and `BOOX x STEP <= QWIN` implying `x <= WIN`. Monotonicity supplies the
  other direction. `WIN` and `QWIN` are strict and preserve binary joins.
* `membership` characterizes `box x <= WIN` on every input as
  `TESTWIN x = TESTCODE x` together with `TESTWIN x <= I` (excluding errors).
  `map_cast` removes `CODE` inside any callback to `WIN`.
* For a canonical pair, `fork_iff` turns `box (pair x y) <= QWIN` into
  `I <= TESTWIN x | TESTWIN y`, guarded by `CODE x = x` and `TESTCODE x = I`.

## Review

```sh
lake build Hstar.Oracle.ScottRules Hstar.Pomagma.CompletedHuffmanGame
lake test
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.Oracle.ScottRules
```
