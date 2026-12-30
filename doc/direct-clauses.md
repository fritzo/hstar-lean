# Thirteen clauses with at most two equations each

The [direct clauses](../Hstar/Oracle/LoopDirect.lean) give a
[callback stream translation](loop-arithmetic.md) of the full
second-order arithmetic source with shorter premise lists.
Comprehension now has two variables and one equality.
The Scott instance keeps the same six closed conversions, the two
application rules for substitution and constants, and one unary
predicate. The arithmetic targets are unchanged.

## Computing the conjunctions

A checked input now supplies both its rank and its body directly.
Write `x` for a program giving the rank and `y` for the body.
A single equation checks `x`.

```text
observer x = (λf. f x)
```

Here juxtaposition means application and the right side is the
program sending a function `f` to its value at `x`. Applying the
reader to the same `x` supplies an iterator. A Church iterator for
a number applies its first argument that many times to its second.
The iterator applied to the constant constructor and identity
computes the rank label. Pairing that label with `y` gives the
entry key used in a proof judgment.

The [iterator programs](../Hstar/Oracle/RankFoldClauses.lean)
compute the maximum of two ranks and align the two bodies for a
conjunction. Keeping the resulting iterator available as an expression
allows its reuse inside the next conjunction. Pullback keeps the
iterator, while negation and rejection increment it. Rank zero
has a fixed iterator.

Comprehension needs only one checked input. Its body and the fixed
membership test give two implications. Their conjunction is restricted
to data, which also have a fixed test. These four conjunctions use
no additional variables. In the [orbit rule](loop-clauses.md#the-orbit-clause),
two checked inputs supply the context and invariant. The remaining
four variables supply the seed, step and callbacks as before.

## Counts

[The checked profiles](../Hstar/Oracle/LoopDirectBounds.lean) count
program variables and equality premises in the literal clauses.
The theorem `collect_profile` checks both comprehension clauses,
from ten variables and sixteen equalities to two variables and one
equality. Proof premises do not count as equalities.

| Clause | Variables | Equalities |
| --- | ---: | ---: |
| Reflexivity | 2 | 1 |
| Transitivity | 3 | 0 |
| Pullback | 5 | 0 |
| Each of the two projections | 4 | 2 |
| Pairing | 6 | 2 |
| Each of introduction and elimination | 4 | 2 |
| Equation | 1 | 0 |
| Identity | 0 | 0 |
| Replacement | 2 | 1 |
| Comprehension | 2 | 1 |
| Orbit | 8 | 2 |

## Proof scope

The [ground theorems](../Hstar/Oracle/LoopDirectGround.lean) use the
namespace `Hstar.Observation.Completion.Reflection.Loop.Direct`.
For a valid orbit with a certified decoder, `compile` translates
source proofs for any membership action. For the converse,
`correct` also requires that every subset of the orbit be represented.
It proves truth under every assignment for every derived translation.
The theorem `source` combines both results. The Scott instance
`arithmetic` discharges all hypotheses. The theorems `orbit` and
`singletons` give the other two instances of the callback translation.

The distinction between conversion and equality of denotations
matters for arbitrary program keys. In `all_keys`, a proof using
canonical Church iterators and the generated equations gives a
raw derivation by [replay](../Hstar/Oracle/LoopDirectReplay.lean).
Every raw derivation in turn gives a proof with canonical iterators
[after identifying programs with equal denotations](../Hstar/Oracle/LoopDirectImage.lean).
In that quotient `semantic_iff` gives both directions on every key.
This leaves open whether every accepted iterator converts to a
Church numeral using the ground equations alone.

The clauses compute larger expressions inside a judgment. The counts
alone give no comparison of search cost or discovery yield.

```sh
lake build Hstar.Oracle.LoopDirectBounds Hstar.Oracle.LoopDirectGround
lake env leanchecker Hstar.Oracle.LoopDirectBounds Hstar.Oracle.LoopDirectGround
```
