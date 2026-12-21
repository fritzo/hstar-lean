# How many inputs must a typed computation retain?

Consider the four alternatives (true, BOT), (false, BOT), (BOT, true)
and (BOT, false). The exact Boolean pair cast needs all four. For example,
if we drop the first, (false, TOP) is a closed upper bound of the rest
that excludes the missing input. Each omission has a similar separator.

A single failed comparison may need fewer inputs. The difference matters
when a result will be shared by consumers with different demands.

## One selection for all observations

In `Hstar.TypeConstruction`, [SelectionBound](../Hstar/SelectionBound.lean)
k c says that from any indexed family v we can select at most k indices
preserving **all upper bounds fixed by c**. The indices can range over an
infinite type. For a closure, the cast of a finite join is its least
closed upper bound. The same reasoning works for a trace cover of x,
where each trace of x belongs to some v(i) and conversely.

* `SelectionBound.cover` gives exact equality of the cast results.
* `FiniteShape.aConstructor` specializes this to A. A single set of
  admissible pairs works for the whole result after the shape cast.
* `SelectionBound.degree` bounds the join degree of any consumer composed
  with the cast. Its converse for a single consumer would fail already
  for a constant consumer.

[FiniteShape](../Hstar/CastExpr.lean) computes two bounds. R counts possible
cast results including partial values and errors. W counts selected inputs.
Subscripts distinguish the two child shapes.

| Shape | R | W |
|---|---:|---:|
| Boolean | 4 | 2 |
| Product | R₁ R₂ + 1 | W₁ + W₂ |
| Sum | R₁ + R₂ + 2 | max(W₁, W₂) |
| Optional | R₁ + 3 | W₁ |
| Arrow | R₂ raised to R₁ | R₁ W₂ |

The table simplifies the maxima in the code since these shapes have
width at least two. [SelectionData](../Hstar/SelectionData.lean) also
handles smaller bounds. Product projections select independently, then
take the union of the original indices. Two conflicting tags force TOP.
With a single tag, select inside that branch. An arrow takes the union of
selections at every possible cast argument. [CastBound.arrow](../Hstar/CastBound.lean)
counts functions by their tables on those arguments. Some tables may be
unrealizable, so nested arrows can give very large overestimates.

For all arrow-free shapes [FiniteShape.selection_iff](../Hstar/SelectionSharp.lean)
proves optimality. [SeparatedFamily.essential](../Hstar/SeparatedFamily.lean)
gives finite counterexamples to any smaller bound. At products, pad each
input with BOT and each separator with TOP in the other coordinate.
At sums, embed the larger family in its own branch. This proves sharpness
for general families. Whether A callbacks can realize the extremal families
is a separate question.

## Calculating a program bound

The following examples run in Lean.

```lean
import Hstar.CastExpr
open Hstar.TypeConstruction

#eval FiniteShape.width (.prod .bool .bool)                    -- 4
#eval FiniteShape.width (.arrow .bool (.prod .bool .bool))     -- 16
#eval CastExpr.degree (.apply (.arrow .bool .bool) .input .input) -- 9
```

[CastExpr.apply_eq](../Hstar/CastExpr.lean) interprets an application
as f(x) applied to a(g(x)), with the recorded domain cast a.
`CastExpr.sound` proves the rule d(f) + W(a) d(g) using the S rule.
The last example uses the same x as function and argument. Both demands
are met by one subset of alternatives. Choice takes a maximum, constants
cost zero, and the input costs one. For existing functions fixed by an
arrow, `SelectionBound.subs` gives the same rule directly.
The calculator computes bounds in Lean. Finding suitable indices or
inferring where a cast may be inserted remains separate.

## Two ways of observing a recursive list

[boolListPrefix_iff](../Hstar/ListSelection.lean) gives exactly 2n inputs
for a Boolean list prefix of depth n. Depth zero closes everything to TOP.
Each step takes an optional pair of head and previous prefix.
`listPrefix_apply_listType` shows that the prefix absorbs the full list cast.
For any consumer unchanged by prefixing, `listType_degree_of_prefix`
bounds the degree after the full cast by n times max(2, W(head)).

For unbounded length, `listType_no_selection` rules out every uniform
selection budget as soon as the head cast has a positive separated family.
Even one fixed program can require arbitrarily many alternatives.
[Testable.list_testOn_unbounded](../Hstar/ListDegree.lean) works for
any inhabited testable element type whose cast fixes BOT. At length three
the inputs look like

```text
[x,   BOT, BOT]
[BOT, x,   BOT]
[BOT, BOT, x  ]
```

Here x is an encoded total element. Every closed upper bound contains
the fully populated list, by projecting each cons cell. Conversely that
list is a closed upper bound, so it is exactly the cast result. The
totality test passes. For any proper subset the list with holes at the
missing positions is still a closed upper bound. The test on that bound
fails, and monotonicity forces failure on the smaller result too.
The proof scales to k + 1 cells for every proposed degree k.

These are exact algebraic casts. The [raw polynomial classification](join-degrees.md)
allows unrestricted payloads and uses different casts.

## Review

```sh
lake build
lake test
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.SelectionSharp
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.ListSelection
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.ListDegree
```
