# Counting inputs for tests and higher-order observations

How many alternatives must we inspect to disprove a comparison of
functions? If the **functions themselves** violate the bound, one
argument suffices to expose that failure. A program receiving a function
can instead use it at many arguments.

## The arrow cast and its consumer

[JoinDegree.arrow_iff](../Hstar/ArrowDegree.lean) proves

```text
JoinDegree k (arrow a b) ↔ JoinDegree k b
```

There are no hypotheses on a or b. At argument x the arrow cast maps f
to b(f(a(x))). Evaluation at a(x) preserves joins and BOT, and constant
functions make it surjective. Thus this slice has the exact degree of b.
`JoinDegree.pointwise_iff` combines the slices without increasing the
bound. A counterexample to an upper bound can use the slice where it fails.

For example, the cast from Scott naturals to Booleans has degree two.
[checkPrefix](../Hstar/ArrowObserver.lean) is one consumer for which
the composition has **no finite degree**. Given f and a Scott numeral n,
it tests the outputs in descending order from n − 1 through zero.
Its equations are

```text
checkPrefix t f 0       = I
checkPrefix t f (n + 1) = (t (f n)) (checkPrefix t f n)
```

Each point function supplies one argument and returns BOT at every
other numeral. Joining the first n point functions before casting makes
all n tests pass. Any missing point makes the computation return BOT.
The same consumer works for every length because the length is its next
argument. `checkPrefix_unbounded` generalizes to any domain fixing all
numerals and any inhabited testable codomain whose cast fixes BOT.
`natArrow_no_finite` therefore rules out bounded exact selection even
for finite families. This explains the domain restriction in
[BoundedShape](typed-selections.md#mixing-finite-data-and-scott-naturals).

## Counting passes and errors separately

[TestDegree p e f](../Hstar/TestDegree.lean) says f is a three-valued
test. Whenever a finite join passes, some subset of size at most p
reproduces I. Whenever it errors, some subset of size at most e
reproduces TOP. BOT never violates an upper bound, so the ordinary join
degree is at most max(p,e).

For tests f and g with costs (p,e) and (q,d), respectively, the following
rules hold.

| Operation | Pass | Error |
|---|---:|---:|
| Choice, `testOr` | max(p,q) | max(e,d) |
| Parallel conjunction, `testAnd` | p + q | max(e,d) |
| Sequential conjunction, `tested` | p + q | max(e,p + d) |

Sequential conjunction evaluates g only after f passes. A failure of
an arbitrary comparison on a continuation of degree k therefore costs
at most max(e,p + k) by `TestDegree.tested_degree`. When two witnesses
are needed we take their union in the original family. The union is
still below the full input, so a required pass cannot turn into an
error when the full input also passes.

## Exact Boolean prefix cost

[boolPrefix_testDegree_iff](../Hstar/BoolPrefixDegree.lean) proves that for
a positive length n the smallest costs are **n for a pass and n + 1 for
an error**. `boolPrefix_degree_iff` gives ordinary degree exactly n + 1.
The empty prefix always passes and uses no inputs.

One Boolean check costs (1,2). If a join passes there must be a non-bottom
contribution. Its cast cannot be BOT by extensivity, or TOP by monotonicity.
A conflict can require two inputs. The sequential rule then gives the
upper bounds by induction. For the error lower bound, take these inputs
at length three.

| Alternative | f(2) | f(1) | f(0) |
|---|---|---|---|
| 0 | BOT | BOT | false |
| 1 | BOT | BOT | true |
| 2 | BOT | true | BOT |
| 3 | true | BOT | BOT |

Together they reach the conflict at zero. Losing either of the first two
alternatives removes the error. Losing either of the last two prevents
the program from reaching it. Every proper subset therefore satisfies
the upper bound I, which the full family violates.

## Review

```sh
lake build Hstar.BoolPrefixDegree
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.BoolPrefixDegree
lake test
```
