# Induction as a reflection principle

A single judgment about programs can express induction on a countable
graph. Write `Total f` when the least fixed point of the set operation
represented by a program `f` is the whole carrier. On streams this has
**exactly the expressive power of excluding a solution to an equation**.
There are short algebraic rules for proving it. No program can compute
the least fixed point uniformly, even if allowed arbitrary completed
parameters.

The results use the completed observation model. Lean names are relative
to `Hstar.Observation.Completion`. See [stream reflection](stream-reflection.md)
for the program comparisons, equation solving and higher levels of
reflection that led to this question.

## How a program acts on sets

Every program acts monotonically on sets after normalizing its input.
Write `ℕ` for the natural numbers, `BOT` for the least behavior, `≤` for
observational order, and `f x` for application. The extent of a program
`p` is the set of positions at which it returns `BOT` on a Scott numeral.
Let `name X` be the canonical program with extent `X`. The existing
[kernel projection](kernel-order.md) gives a program `P` satisfying

```text
P p = name (extent p)
P p ≤ P q    iff    extent q ⊆ extent p
```

Both naming and reading reverse order. Thus for every completed `f`
the following operation `F` on sets preserves inclusion. Write `D f` for
the normalized program acting on names, and `∘` for composition.

```text
F X = extent (f (name X))
D f = P ∘ f ∘ P
```

There is a precise restriction. For each output position `i`, either
`i` never belongs to `F X`, or there is a fixed set of prerequisites
`A(i)` such that `i` belongs exactly when `A(i) ⊆ X`.
[InductiveReflection](../Hstar/Oracle/InductiveReflection.lean) proves
both directions in `Kernel.operator_iff`. A monotone test such as
“zero or one belongs to the input” cannot occur as a row. This follows
by considering the two singletons and their empty intersection.

[Alternative induction rules](rule-induction.md) overcome this restriction
for countably many alternatives by comparing two graph programs on the
same set. A finite example separates their one-step expressive power.
[Witness reflection](witness-reflection.md) explains when least solutions
have names inside a smaller collection of programs.

In particular, take `A(i)` to be the successors of a vertex in a directed
graph. Closing under the rule that all successors suffice gives the
accessible vertices. The least fixed point contains every vertex exactly
when there is no infinite path. Arbitrary countable branching is allowed.

## The rule to try first

Induction is a conditional comparison between programs. In the notation
above, a set is closed when `F X ⊆ X`. The following are equivalent.

* `Total f`.
* The only closed set is the entire carrier.
* For every `p`, if `P p ≤ D f p` then `P p ≤ P BOT`.

The third form is `Kernel.total_iff`. It suggests a unary relation with
a forward rule that needs one premise about the candidate set. The
universal condition is a semantic specification. A search that has yet
to discover a counterexample cannot assert it.

[InductionAlgebra](../Hstar/Oracle/InductionAlgebra.lean) supplies positive
rules. Define the product `f * g = f ∘ P ∘ g`, so the operator represented
by the product is the composite of the two set operations.

| Known facts | Consequence | Lean name under `Kernel` |
|---|---|---|
| `Total g` and `f ≤ g` | `Total f` | `Total.down` |
| `Total f` | `D f BOT = P BOT` | `Total.strict` |
| `Total (g * f)` and `D f BOT = P BOT` | `Total (f * g)` | `Total.rotate` |
| `Total (f * f)` | `Total f`, and conversely | `total_square` |
| `Total g` and `f * f ≤ g` | `Total f` | `Total.of_square_le` |

There is a more general transport rule, `Kernel.Total.simulate`. Given
`Total g`, the following three comparisons with programs `r,l` suffice
for `Total f`.

```text
D r ∘ D f ≤ D g ∘ D r
P ≤ D l ∘ D r
D l BOT = P BOT
```

The first comparison sends any closed set for `f` to a closed set for
`g`. By induction for `g` this image is full. The last two comparisons
send the full image back inside the original set while preserving fullness.
These premises use only composition, order, equality and fixed programs.

[Modal induction](modal-induction.md) adds transitive closure, two rules
for terminating unions and a disjunctive transition invariant.

## A small check on the algebra

Squaring can shorten chains of relation products, though it costs extra
intermediate programs. For a graph with edge relation `R`, write `R^k`
for the pairs joined by a path of exactly `k` edges. Operator composition
for graph rules corresponds to relation composition. Indeed, requiring
every successor to satisfy a second successor requirement amounts to
checking all endpoints of two-edge paths. An empty relation gives the
full set at every input, a base case for induction.

I enumerated all 65,536 directed graphs on four labeled vertices, including
possible loops. Each graph is four rows of four bits. Starting at `R`,
either compose with `R` each time or square the current relation. The
first procedure tests through `R^4`, which is nonempty precisely for the
64,993 graphs with a cycle. The remaining graphs broke down as follows.

| Longest path in edges | Graphs | Products with the original relation to reach empty | Squarings to reach empty |
|---|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 86 | 1 | 1 |
| 2 | 264 | 2 | 2 |
| 3 | 192 | 3 | 2 |

This is an external check on the relation algebra. It measures neither
the cost of discovering empty products nor how many proofs fit in a
saturated database. In particular, a graph with arbitrarily long finite
paths and no infinite path passes induction while no finite power is empty.

One tempting inference fails already on two vertices. Take the graph
whose only edge goes from zero to one and the graph with the reverse
edge. Each passes induction. Their composite has a loop, and their union
has a cycle. So separate proofs of total induction do not suffice for
either operation.

## Checking a result and computing it

The ordinary least fixed point combinator already handles coinduction.
Let `Y` denote that combinator. The program `Y (D f)` is the canonical
name of the **greatest** fixed point of `F`, by order reversal
(`Kernel.greatest_at`).

For the least fixed point, check a proposed name `p` by two conditions.

1. `P p ≤ D f p`, so its extent is closed.
2. For every `q`, if `P q ≤ D f q` then `P q ≤ P p`, so every closed
   set contains its extent.

The second condition is exactly one `NoRoot` judgment, meaning the two
projections of a program's result never agree on any completed input.
`Kernel.least_iff` checks the two conditions and `Kernel.least_exists`
gives a completed name for each instance.

[InductiveLimit](../Hstar/Oracle/InductiveLimit.lean) shows why the
existence theorem matters. A finite program `later` takes a bit stream
to a graph. From each position, follow any strictly later true bit.
For streams with finitely many true bits, backward induction from the
last such bit covers every vertex. With infinitely many true bits, even
the empty set is closed. So total induction here detects precisely
finitely many true bits.

That property cannot be expressed by one comparison, even with arbitrary
completed programs. Thus no comparison uniformly detects total induction
(`StreamOrder.no_total_order`). If a program computed any name for the
least fixed point, comparing its projection with the name of the full
set would do exactly that (`StreamOrder.no_least_program`).

## Why this one induction judgment reaches all coanalytic stream properties

The graph itself can depend on a stream through open conditions on its
edges. An open condition is witnessed by a finite prefix. For any
coanalytic property the complement is empty or the continuous image of
Baire space, the space of sequences of natural numbers. In the image
case write `F` for the continuous map in this paragraph.

[AnalyticPaths](../Hstar/Oracle/AnalyticPaths.lean) builds a graph from
a countable dense sequence of potential preimages. A vertex records
a sample and a prefix length. An edge increases that length, preserves
the old input prefix and checks the new output prefix against the stream.
Any true preimage gives an infinite path by density and continuity.
Conversely an infinite path determines a single preimage by taking each
coordinate once it has stabilized. Continuity ensures its image agrees
with the entire stream.

[OpenGraph](../Hstar/Oracle/OpenGraph.lean) implements the operator
by selecting each edge and joining the results of the successor tests.
All rows inspect the same stream and proposed set.
[InductiveStreams](../Hstar/Oracle/InductiveStreams.lean) puts the directions
together. For any discrete Polish alphabet with separated letters,
`StreamOrder.induction_iff_reflection` says that the following describe
the same properties, uniformly over all names `x` of the input.

* `Total (f x)` for some completed program `f`.
* `NoRoot (q x)` for some completed program `q`.

The direction from induction to exclusion uses one fixed program
`totalTest`. The reverse direction uses an arbitrary continuous
presentation and completed joins. The theorem therefore leaves open
a finite translation in this direction, as well as any size bound.

**The restriction to stream names is essential.** On arbitrary program
inputs the reverse translation is impossible by program substitution.
Consider the following increasing chain, where `K a` is the constant
program returning `a` and `pair` builds a pair.

```text
K (pair BOT BOT) ≤ K (pair BOT TOP) ≤ K (pair TOP TOP)
```

Here `TOP` is the greatest behavior. Only the middle program satisfies
`NoRoot`. Both it and its complement therefore violate downward closure.
For every program `f`, the property `Total (f x)` is downward closed in
`x`. See [InductionBoundary](../Hstar/Oracle/InductionBoundary.lean),
`Kernel.no_uniform_induction`. This also explains why the direction of
the translation matters when choosing a primitive.

## What the literature suggests testing next

Three different distinctions guided the construction.

* [Gerhard Jäger on identity, equality and extensionality](https://home.inf.unibe.ch/gerhard.jaeger/21-handbook-bishop.pdf)
  separates operations from the classes they name. Here two programs can
  have the same extent. Projection gives the same canonical program to both.
* [Michael Rathjen on monotone inductive definitions](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/monotone-inductive-definitions-in-explicit-mathematics/74EC32B618371281B9F5B1A770C5A691)
  considers a principle giving least fixed points to monotone operations on
  classifications. The row restriction in `Kernel.operator_iff` makes the
  gap precise for this representation. A possible extension is to present
  membership in the output by a ranked judgment, with an explicit
  monotonicity premise. Existence of an extensional output name would
  then be a separate principle.
* [Alexandre Miquel on Krivine realizability, page 48](https://www.fing.edu.uy/~amiquel/realiz21/krivine.pdf#page=48)
  discusses universal quantification through unions of falsity values and
  orthogonality. Here an observer witnessing a failed inequality serves as
  a challenge. This analogy motivated the use of one challenge per level.
  No interpretation of classical realizability is claimed.

A finite translation on total streams remains open.
Start with two finite programs whose equation has a completed witness.
Construct a finite program enumerating the edges of a tree of consistent
finite approximations, then prove that an infinite path yields one shared
witness for the equation. The continuous presentation above need not be
effective. An explicit construction would test whether the equivalence
helps with small proofs.

## Review

These commands rebuild the main results, replay the kernel checks for
the two directions and run the repository tests.

```sh
lake build Hstar.Oracle.InductiveStreams Hstar.Oracle.InductionBoundary Hstar.Oracle.InductiveLimit
lake env leanchecker Hstar.Oracle.InductiveStreams
lake env leanchecker Hstar.Oracle.InductionBoundary
lake test
```
