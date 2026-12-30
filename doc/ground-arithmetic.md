# A finite ground presentation of second-order arithmetic

Seventeen Horn clauses on two unary predicates suffice over application
congruence, the substitution and constant combinator laws, and twelve
closed equations. The [presentation theorem](../Hstar/Oracle/SeededPresentation.lean)
applies to every based, recursive finite polynomial shape with its
canonical constructors. These hypotheses give a seed and a constructor
with a recursive argument. A tree with any fixed finite label works.
A thirteenth equation suffices for general certified orbits including
the power hierarchy.

The [literal clauses](ground-clauses.md) give the rules on raw terms.
Alternatively, [computing the ranks](rank-iteration.md) reduces the
seventeen clauses to thirteen over a single unary predicate.

## What is counted

Every program constant abbreviates a finite term. Congruence includes
the equivalence rules for equality. The two computation rules are
`S f g x = f x (g x)` and `K x y = x`, where juxtaposition is application.
Count the following equations in addition.

* The [six conversion equations](guarded-conversion.md) allow fresh
  equational reasoning and absorption by the two extreme behaviors.
* The [three formation equations](formation-equations.md) give seed
  membership, successor stability and decoding on data.
* Three of the [closure equations](seeded-closure.md) give strictness,
  the right unit for join and coverage. In the notation there, these
  are the fourth, fifth and third equations respectively.

The general version adds `k z = K` for decoder `k` and seed `z`.
On the specified shapes this follows by computation. These counts
are upper bounds. They do not measure the sizes of the equations
or assume they are available in another program theory.

There are four clauses for aligning ranks, twelve shared proof clauses
including impredicative comprehension, and the
[combined comparison and closure rule](../Hstar/Oracle/SeededFused.lean).
The alternative with separate rules takes eighteen clauses. Both
use the **same** conversions. Neither takes induction as an initial
sequent. The coverage equation is an induction principle in the
intended model. A positive premise matching a compound program still
requires the corresponding applications in a finite search.

## The local argument

Two global equations disappear because the induction argument only
reads a normalized predicate at a known datum. Write `N` for the
predicate normalizer, `DIV` for the strict nonzero test, `BOT` for
least behavior and `L x p` for restricted evaluation of `p` at `x`.
The definition of data gives `L x p = p x` there. Consequently

```text
N p x = L x (DIV ∘ p) = DIV (p x)
```

Here `∘` denotes composition. This proves the required vanishing at
the seed. For successor `s`, put `F p = p ∘ s`. The induction step
sends a zero of `p` at a datum to a zero of `p` at its successor.
The successor is also data, so we obtain a zero of `F (N p)`.
Using this predicate in the combined rule makes its conversion
premise just reassociation of `N ∘ F ∘ N`. There is no need for
`N ∘ F ∘ N = N ∘ F`. The evaluation equation in the older list
follows from the six conversion equations.
[Local induction](../Hstar/Oracle/SeededLocal.lean) uses these facts
to derive the same induction sequent.

## Scope of the theorem

In the namespace `Hstar.Observation.Completion.Reflection.Seeded.Ground`,
`Presentation.convert` proves **both directions** of the match between
program equality in the target quotient and the stated ground calculus.
`Presentation.compile` sends each proof of the [natural deduction
source](source-arithmetic.md) to a seventeen-clause proof.
`Presentation.correct` proves truth under every assignment for any
translated formula derived with the eighteen clauses.
`Seeded.Fused.Proof.embed` includes the former proofs in the latter.
This is a proof-theoretic lower bound. It does not assert a reverse
translation, or that either proof will be found at a given graph size.

```sh
lake build Hstar.Oracle.SeededPresentation
lake env leanchecker Hstar.Oracle.SeededLocalProof Hstar.Oracle.SeededPresentation
```
