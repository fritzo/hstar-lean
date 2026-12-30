# Collections by double orthogonality

One extra closed law gives an alternative to
[local joins](local-joins.md). Every definable collection has a name
for its closure under vanishing tests. The rules mention neither a
carrier nor a comparison program. The [checked list](../Hstar/Oracle/PolarClauses.lean)
has fourteen clauses using the same unary predicate and at most
three variables.

## The two laws

Write `BOT` and `TOP` for the least and greatest programs,
`≤` for observational order, and `box x f = f x`. Call a test `f`
orthogonal to `x` when `f x = BOT`. For any formed predicate `Q` in
any environment, the existence clause requires some `p` with

```text
for every x,
  box x ≤ p   iff   for every f, (for every y, Q y implies f y = BOT) implies f x = BOT.
```

This is the double orthogonal of the points satisfying `Q`. The other
law is a single closed sequent. In an environment supplying `t,x,y` it says

```text
t ∘ box x = t ∘ box y,    x ≠ y    imply    t TOP = t BOT.
```

Here `∘` is composition. A nonconstant program used after arbitrary
observations can still distinguish any two different points. The
[model](../Hstar/Oracle/PolarModel.lean) uses the separation of distinct
points by observations with extreme values. These laws replace the
existence clause of [the thirteen clauses](thirteen-clauses.md).
The second law is encoded with the existing rejection operator. It
does not require a database of negative facts.

## Why this works

Use the join of `box y` for every `y` satisfying `Q`. This is the
[enumerator](../Hstar/Oracle/BinaryGeneration.lean) of the selected
points. The earlier [hull criterion](../Hstar/Oracle/InvariantData.lean)
identifies precisely the extra points below that enumerator.
[Polar.names](../Hstar/Oracle/Polar.lean) checks this for arbitrary
predicates. The empty collection has name `BOT`. A singleton includes
all points below its member in the closure.

The [logical proof](../Hstar/Oracle/PolarLogic.lean) specializes
`Q` to the conjunction of the data condition and a query. On data we
can exhibit one test for each omitted point. It vanishes on the selected
data and returns `TOP` on that point. The proof uses the
[recursive comparator](diagonal-equations.md), the closed separation
law and [simultaneous induction](../Hstar/Oracle/PolarScott.lean).
Thus intersection of the closure with the data is exactly the selected
subset. This argument does not assume comprehension to prove the
comparison facts.

## Proof boundary

[Flat.Double.source_of_algebra](../Hstar/Oracle/PolarBasis.lean)
translates [full second-order arithmetic](source-arithmetic.md) over
the [background laws](background-laws.md).
[Flat.Double.Feedback.short_arithmetic](../Hstar/Oracle/PolarFeedback.lean)
proves the lower bound and truth of every translated consequence for a
standalone list of twenty-three clauses including equality feedback.
Only the model constructs the join. The existence clause alone does
not specify a unique enumerator or a uniform program producing one.

```sh
lake build Hstar.Oracle.PolarBasis Hstar.Oracle.PolarFeedback
lake env leanchecker Hstar.Oracle.PolarModel Hstar.Oracle.PolarFeedback
```
