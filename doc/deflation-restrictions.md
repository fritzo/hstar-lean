# A restriction test below identity

A single comparison with `B K` characterizes pointwise restrictions
below identity. One finite program builds the least such restriction
above any program below identity. Both claims hold in the completion,
including programs without finite representatives.
The [input and output laws](deflation-axes.md) show how this construction
interacts with joins, composition and Boolean tests.

Write `I x = x`, `B f g x = f (g x)`, `K x y = x`, `C f x y = f y x`
and `W f x = f x x`. Juxtaposition is application, `∘` is composition,
and `≤` is observation order. Let `V f x` be the least `y` above
`x` with `f y ≤ y`. Here are three candidate Horn rules for the
[shared export](pointwise-restrictions.md), where `Scope P` means
that comparing projected functions is exactly comparing their values
on the points where `P` preserves evaluation.

```text
P ≤ I,  P ∘ (B K) ≤ (B K) ∘ P    => Scope P
P ≤ I,  Scope P                  => P ∘ (B K) = (B K) ∘ P
P ≤ I                            => Scope (V R P)

R = B W ∘ (C B (B K))
```

No new predicate is required if the first comparison replaces the
scope premise directly. The second rule can rewrite other expressions.
The third constructs a restriction without requiring the comparison.

## Where the test comes from

At a known input, `B K` adds one ignored argument to a function's
result. Thus `R P = W ∘ P ∘ (B K)` adds an argument and then removes
it. The comparison above implies `R P ≤ P`. Why is that enough?

Every program `P ≤ I` is a join of finite eta projections below it.
This follows by taking a finite Böhm approximant for each observed
trace, then using the [classification below identity](../Hstar/Eta/Projections.lean).
The projections are built from the least behavior `BOT`, identity,
binary join and the arrow operation

```text
(a → b) f x = b (f (a x)).
```

Consider one arrow below `P`. If its output projection is itself an
arrow, one application of `R` removes the outer layer, since

```text
R (a → (b → c)) = a → c.
```

By monotonicity the result is still below `P`. Split joins into
their branches. Every nonzero output projection eventually exposes
identity, so `a → I` is below `P`. Conversely that is an upper bound
for every arrow with input projection `a`. Consequently `P` is
exactly the join of all these precomposition operators `a → I`.
Each finite `a` is idempotent. At `a x` the bounds `a → I ≤ P ≤ I`
force equality of projected and ordinary evaluation. Those points
therefore suffice for comparison.

In the other direction a restriction respects postcomposition.
Taking postcomposition by `K` and using `P ≤ I` gives back the
original comparison. This proves that postcomposition alone, the
[full substitution law](substitution-guards.md) and the single
comparison are equivalent below identity. No point selectors enter.
The unrestricted question remains open.

## Building the least restriction

The closure `V R` preserves the interval below identity because
`R I = I`. Its fixed elements there are exactly the restrictions.
The [order theorem](../Hstar/Oracle/SamplingHull.lean) describes the
constructed domain even when the original `P` failed the test.
To compare `V R P f` with `V R P g`, compare `f ∘ a` with `g ∘ a`
for every finite arrow `a → b ≤ P` with nonzero `b`.

The main results in `Hstar.Observation.Completion.Samples.Deflation`
are [restriction_iff, post_iff, spanned_iff](../Hstar/Oracle/SamplingPeel.lean)
and [least, fixed, order, hull_exact, program](../Hstar/Oracle/SamplingHull.lean).
The leastness claim compares restrictions below identity.

```sh
lake build Hstar.Oracle.SamplingHull
lake env leanchecker Hstar.Oracle.SamplingDeflation Hstar.Oracle.SamplingPeel Hstar.Oracle.SamplingHull
```
