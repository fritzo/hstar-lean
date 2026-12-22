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

[FiniteShape](../Hstar/FiniteShape.lean) computes several bounds. R counts possible
cast results including partial values and errors. W counts selected inputs.
Subscripts distinguish the two child shapes.

| Shape | R | W |
|---|---:|---:|
| Boolean | 4 | 2 |
| Product | R₁ R₂ + 1 | W₁ + W₂ |
| Sum | R₁ + R₂ + 2 | max(W₁, W₂) |
| Optional | R₁ + 3 | W₁ |
| Arrow | R₂ raised to R₁ | min(R₁ W₂, C₁ T₂) |

The table simplifies the maxima in the code since these shapes have
width at least two. [SelectionData](../Hstar/SelectionData.lean) also
handles smaller bounds. Product projections select independently, then
take the union of the original indices. Two conflicting tags force TOP.
With a single tag, select inside that branch. An arrow takes the union of
selections at every possible cast argument. [CastBound.arrow](../Hstar/CastBound.lean)
counts functions by their tables on those arguments. Some tables may be
unrealizable, so nested arrows can give very large overestimates.

### Using monotonicity at arrows

[SelectionBound.arrow_chains](../Hstar/ChainSelection.lean) uses a cover
of the domain by C increasing sequences, and T monotone predicates that
determine the order of closed outputs. For each sequence and predicate,
find the earliest position at which any input function passes after
casting its output. Keep one such function. Monotonicity makes that
choice valid at every later position. This works even for infinite
sequences indexed by natural numbers.

The Boolean domain is covered by BOT, true, TOP on one chain and BOT,
false, TOP on another. On output, test whether true or false lies below
the closed result. This gives four selections in place of eight.
[boolArrow_selection_iff](../Hstar/BoolArrowSelection.lean) proves four
are necessary. The function taking x to x u v, with domain and result
casts, independently stores u at true and v at false. The product
separators therefore transfer to the function space.

[ShapeBounds](../Hstar/ShapeBounds.lean) composes the two counts.

| Shape | C | T |
|---|---:|---:|
| Boolean | 2 | 2 |
| Product | C₁ R₂ + 1 | T₁ + T₂ + 1 |
| Sum | C₁ + C₂ + 1 | R |
| Optional | C₁ + 1 | R |
| Arrow | R | R₁ T₂ |

Product chains vary the first coordinate at each fixed second value.
The extra predicate detects TOP, since projecting both fields alone
cannot distinguish TOP from the pair (TOP, TOP). At arrows, evaluate
each codomain predicate at each possible input. The fallback count R
uses singleton chains or comparisons against every range value.

### Optimality on data

For all arrow-free shapes [FiniteShape.selection_iff](../Hstar/SelectionSharp.lean)
proves optimality. [SeparatedFamily.essential](../Hstar/SeparatedFamily.lean)
gives finite counterexamples to any smaller bound. At products, pad each
input with BOT and each separator with TOP in the other coordinate.
At sums, embed the larger family in its own branch. This proves sharpness
for general families. For the full family of A instances, [one exact pair](sampling-a.md)
suffices for every finite shape, including arrows.

## What one observation costs

[ShapeDegree](../Hstar/ShapeDegree.lean) gives the exact degree W/2 + 1
for every arrow-free shape here, including Scott naturals. This is also
the smallest uniform bound over all consumers of that cast. For example,
a Boolean pair needs four alternatives to preserve the entire result but
at most three to refute any particular comparison.

For Boolean functions the three questions give three different answers.

| Question for Bool → Bool | Minimum uniform budget |
|---|---:|
| Refute an upper bound on the cast itself | 2 |
| Refute an upper bound after an arbitrary consumer | 3 |
| Preserve the whole cast result with a single selection | 4 |

[BoolArrowDegree](../Hstar/BoolArrowDegree.lean) proves the middle row.
Track where each Boolean output first becomes possible on the input
diamond. Each output needs at most two witnesses. If both need two,
the function returns BOT at BOT and TOP at both selectors. The theorem
`topBotPair_universallyAdditive` splits every observation into two
cases, each requiring a clash at just one selector.

The worst case instead stores a passing test at true and an error at
false. The consumer runs the tests in sequence. Dropping the first
input blocks the test, and dropping either of the other two removes the
error. More generally, `BoolArrow.lower` proves a lower bound of 2k + 1
when the result type has a `FirstOrderCost k` certificate. The matching
upper bound for arbitrary result types remains open.

## Calculating a program bound

The following examples run in Lean.

```lean
import Hstar.CastExpr
open Hstar.TypeConstruction

#eval FiniteShape.width (.prod .bool .bool)                    -- 4
#eval FiniteShape.width (.arrow .bool (.prod .bool .bool))     -- 10
#eval CastExpr.degree (.apply (.arrow .bool .bool) .input .input) -- 4
```

[CastExpr.apply_eq](../Hstar/CastExpr.lean) interprets an application
as f(x) applied to a(g(x)), with the recorded domain cast a.
`CastExpr.sound` proves the rule d(f) + consumerBound(a) d(g) using the S rule.
The calculator uses the exact consumer bounds above for arrow-free
domains and Bool → Bool, and W(a) otherwise.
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
[ListPrefixDegree](../Hstar/ListPrefixDegree.lean) sharpens this to
nk + 1 for positive depth n and a head with `FirstOrderCost k`.
This is the exact degree of the prefix cast. The full list cast itself
has unbounded degree under the same head hypothesis.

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

## What changes for Scott naturals?

The list proof uses a product at every recursive step. Scott naturals
use just the optional-value constructor. Every finite prefix has width
at most two, independently of depth.

[natType_cover](../Hstar/NatSelection.lean) recovers the entire cast value
from two inputs whenever the natural-number test after casting returns
a non-bottom result. A finite unfolding of the test witnesses this
result. At that depth the prefix distinguishes the full value from
every strictly smaller closed value. Apply prefix selection at that
depth and use extensivity to recover equality. This includes errors
as well as passing numerals. It gives a conditional two-instance
theorem for A (`natType_aConstructor`).

Consumers returning BOT on all closed values where the test returns BOT
have degree at most two after casting (`natType_degree_of_strict`).
The test itself has degree exactly two (`nat_testOn_degree`). Zero and
one pass individually, but together they force TOP.

The non-bottom hypothesis is essential for arbitrary covers.
`natLimit_cover` uses the infinite successor spine, the least fixed
point of the successor constructor. Its finite unfoldings from BOT
cover all its traces. Every finite selection is bounded by the numeral
at the largest selected depth, which is closed and excludes the infinite
spine. Thus `natLimit_no_finite` refutes every finite exact selection for
this cover. The test returns BOT there. This example makes no assumption
about which covers are realizable by A callbacks.

### The exact boundary

[NatDegree](../Hstar/NatDegree.lean) removes the test hypothesis for
**every finite join**. For an arbitrary trace cover, these conditions
are equivalent.

1. Some finite selection reproduces the whole cast result.
2. A selection of at most two inputs does.
3. If the result is the infinite successor spine, some individual input
   already casts to that spine.

The implications use `natLimit_mem` and `natType_cover_iff`. The key
step is [le_infinite_successor](../Hstar/InfiniteSuccessor.lean). A
behavior below every successor prefix ending in TOP lies below the
least infinite successor spine. For a finite Böhm tree, apply the bound
to enough arguments to expose the successor handler. Wide Church tuples
force the correct head, reveal its payload and check the forwarded
arguments. The payload has strictly smaller weight. Readback density
then gives the result on arbitrary behaviors.

Consequently the closed inputs with test result BOT are precisely the
finite successor prefixes ending in BOT and their single limit
(`nat_bot_cases`, `natLimit_closed`, `natLimit_test` and the successor
test equation). If the result is finite and partial, a family missing its
last successor would be bounded by the previous prefix. If the result
is the limit, finitely many strictly smaller partials have a common
finite bound.

For A there are two conclusions with different quantifiers.
`natType_aConstructor_iff` specializes the exact selection criterion
to the admissible pairs. Whether a callback can exhibit the obstruction
remains open here. In contrast, `natType_comparison` is unconditional.
For **any** consumer f and bound z, the result satisfies z exactly when
every selection of at most two pairs does. The chosen pairs may depend
on f and z. This follows from `natType_degree` and trace continuity.

## Mixing finite data and Scott naturals

[BoundedShape](../Hstar/BoundedShape.lean) permits a finite shape or
a Scott natural at a leaf. Combine them with products, sums, optional
values or arrows from finite shapes. A natural costs two, just like
a Boolean. For an arrow from a finite shape a to a bounded shape b,
the cost is R(a) W(b). Use a single `.finite` leaf for a wholly finite
subtree to enable the chain optimizations inside it.

```lean
import Hstar.CastExpr
import Hstar.BoundedSelection
open Hstar.TypeConstruction

#eval BoundedShape.width (.prod (.finite .bool) .nat)              -- 4
#eval BoundedShape.width (.arrow .bool .nat)                       -- 8
#eval CastExpr.degree (.call (.sum .nat (.finite .bool)) .input .input) -- 3
#eval BoundedShape.containsNat (.arrow .bool .nat)                 -- true
```

[BoundedSelection](../Hstar/BoundedSelection.lean) proves two decisions.

* `BoundedShape.finite_iff` gives the optimal budget on finite joins
  for all arrow-free shapes. Zero and one supply the two incomparable
  closed values for the natural case.
* `BoundedShape.selection_iff` says that a uniform budget on arbitrary
  families exists exactly when `containsNat` returns false, including
  for the allowed arrows. [CastEmbedding](../Hstar/CastEmbedding.lean)
  transports the obstruction by tagging, pairing with TOP or forming
  constant functions.

Both results concern selection of entire inputs. For comparisons after
A, `BoundedShape.comparison` works throughout this grammar, including
when `containsNat` returns true. Internally [SelectionAt](../Hstar/SelectionBound.lean)
keeps the index type fixed across constructor rules.
[FiniteSelection](../Hstar/FiniteSelection.lean) only requires those
rules at finite index types. This distinction lets `CastExpr.call` use
Scott naturals without assuming a uniform selection on infinite families.

See [Test degrees](test-degrees.md) for the natural-domain arrow
obstruction and exact costs of checking finite prefixes.

## Review

```sh
lake build
lake test
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.BoundedSelection
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.CastExpr
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.BoolArrowDegree
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.BoolArrowSelection
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.ListSelection
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.ListDegree
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.NatDegree
```
