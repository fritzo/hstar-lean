# What one closed separation law buys

Removing just the closed separation law from the
[annihilator theory](annihilators.md) loses the translation of
**the set of nonzero numbers exists**.
[Twin.deletion](../Hstar/Oracle/TwinDeletion.lean) checks both finite
derivability with the law and nonderivability without it. This includes
the six short background equations, combinatory computation, congruence,
and feedback from proofs to equality.

## The countermodel

Keep the same completed programs. Run a program simultaneously on
two independent environments. Read its outputs together.

* Equality means both coordinates agree.
* Conjunction and negation are ordinary classical operations on
  the resulting propositions.
* A bound variable ranges over pairs of arbitrary completed programs.
  The two components can differ.

[Unique decoding](../Hstar/Oracle/TwinMeaning.lean) uses disjoint
shapes as before. [Fixed point comparison](../Hstar/Oracle/TwinFixed.lean)
holds because any invariant on pairs gives an invariant on the union
of the two projections, tested with a common function in both components.
Unconditional equality still implies equality of the original programs
by using two identical inputs.

The [annihilator law](../Hstar/Oracle/TwinWitness.lean) holds for
**every** predicate on pairs. Take the enumerator of each projection
of the satisfying pairs. The two resulting programs both vanish on
their respective tests precisely when both tests vanish at every
satisfying pair. The correlations between coordinates make no difference.

## The lost instance

The data guard holds on every pair of numerals. A set name is a pair
of programs, so membership by vanishing holds on a rectangle. If it
includes `(0,1)` and `(1,0)`, it must include `(0,0)`. Yet negation of
equality to zero accepts both mixed pairs and excludes the zero pair.
[Twin.meaning_at](../Hstar/Oracle/TwinSentence.lean) reads precisely this
instance of the source comprehension axiom in the product.
[Twin.sound](../Hstar/Oracle/TwinModel.lean) checks the remaining
twenty-two clauses and their combined deduction rules.

This is a separation between two finite lists at a particular target
program. It leaves open alternative translations, other axiom lists,
and what might follow from stronger background rules. In particular
it is not a consistency strength upper bound on the smaller list.

```sh
lake build Hstar.Oracle.TwinDeletion
lake env leanchecker Hstar.Oracle.TwinModel Hstar.Oracle.TwinDeletion
```
