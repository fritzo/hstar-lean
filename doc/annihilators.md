# Comprehension from one law of vanishing tests

A collection is given by its action on tests. The fourteen unary
clauses in [AnnihilatorClauses](../Hstar/Oracle/AnnihilatorClauses.lean)
give [full second-order arithmetic](source-arithmetic.md).
Membership in the translated language is just `p x = BOT`.
There is no join, box or data parameter in the existence law.
The [two-variable reduction](two-variables.md) keeps this existence
law and reduces the total to twelve unary clauses.

## The existence law

Given any formed predicate `Q` and any environment, there exists
a program `p` such that for every program `f`

```text
p f = BOT    iff    for every x, Q x implies f x = BOT.
```

Here `BOT` is the least program. Call the tests vanishing everywhere
on `Q` its annihilator. The law asks for a name for this annihilator.
The [model](../Hstar/Oracle/AnnihilatorModel.lean) takes the ordinary
[enumerator](../Hstar/Oracle/BinaryGeneration.lean) of `Q`, the join
of all the maps `f ↦ f x` for selected `x`. The law only constrains which
outputs vanish. It requires neither unique names nor a uniform program
which constructs them.

This uses the [thirteen-clause list](thirteen-clauses.md) with two
changes. Replace the existence row with rejection of the denial of this
law. Add the one closed [separation law](orthogonality.md), saying
that if `t (f x) = t (f y)` for all observations `f` and `x ≠ y`,
then `t TOP = t BOT`, where `TOP` is the greatest program.
The premise involving observations is one function equality.

## A proof on any discrete domain

[Annihil.collect](../Hstar/Oracle/AnnihilatorLogic.lean) needs a
domain condition `D` and a test `w` with the two properties

```text
D x               implies w x x = TOP
D x, D y, x ≠ y   imply   w x y = BOT.
```

To name a query `q` on that domain, take the annihilator of
`Q y = D y and not q y`. Use the composite `p ∘ w` as the set name.
At a datum `x` its output vanishes precisely when `x` satisfies `q`.
The proof allows arbitrary free parameters, with the same witness
throughout the domain. Negation is applied to the query in the logic.
There is no operation on programs computing complements.

[Annihilator.compile](../Hstar/Oracle/AnnihilatorPrinciple.lean)
uses the [Scott comparison](../Hstar/Oracle/PolarScott.lean) as `w`.
The translated membership atom still costs only application and a
comparison with the least element. The comparator occurs in the proof
that a name suffices, outside the translated goal.

## What is checked

[Annihilator.source_of_algebra](../Hstar/Oracle/AnnihilatorBasis.lean)
uses the [background laws](background-laws.md).
[Annihilator.Feedback.short_arithmetic](../Hstar/Oracle/AnnihilatorFeedback.lean)
also gives a standalone list of twenty-three clauses including equality
feedback and truth for translated consequences at every assignment.
[Annihilator.source_iff](../Hstar/Oracle/AnnihilatorTruth.lean)
checks the exact semantic interpretation of open formulas.

```sh
lake build Hstar.Oracle.AnnihilatorBasis Hstar.Oracle.AnnihilatorFeedback
lake env leanchecker Hstar.Oracle.AnnihilatorModel Hstar.Oracle.AnnihilatorFeedback
```
