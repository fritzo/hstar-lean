# A guard equation for inductive data

One equation on the inputs to the constructors suffices for point
separation and unique decomposition. The constructors may branch.
The decoder need only work on generated inputs, and no equality test
on the final carrier is assumed.

## What gets compared

Let `F D` be the set of possible constructor arguments with recursive
fields drawn from a set `D` of completed programs. A program `f`
builds a value from such an argument. Take `D` to be the **least**
set closed under this operation. A candidate decoder is a program
`k`. Write `I x = x`, `S p q x = p x (q x)`, and `∘` for composition.

Let `E` enumerate `F D`, so that `E p` is the join of `p x` over
those arguments. Put `G q p = E (S p q)`. The test is

```text
G (k ∘ f) = G I
```

For the [regular families](../Hstar/Oracle/GuardedLayers.lean)
below, this holds exactly when `k (f x) = x` for every `x` in `F D`.
It implies that `f` is injective there. On every datum `y`, the
decoded argument `k y` belongs to `F D` and `f (k y) = y`.

## Why the equation works

The proof uses a weaker intermediate form of separation.
A [partial selector](../Hstar/Oracle/ExposedPoints.lean) for `x` returns
identity at `x` and bottom on points outside the principal lower set
of `x`. It can respond on smaller points. Monotonicity bounds their
contribution to a join by the contribution of `x` itself.

Call the subset admitting partial selectors `exposed D`.
A regular family is monotone and satisfies
`F (exposed D) ⊆ exposed (F D)`. This property passes through
[sums, products, composition](../Hstar/Oracle/LayerPolynomial.lean),
the identity family and any fixed selectable set.
The guard equation transports partial selectors forward along `f`.
Consequently `exposed D` is closed under construction. Leastness
makes it the whole carrier. The existing selector theorem then gives
selectors returning bottom at **every** other point, hence exact
order comparison under the guard, and completed zero sets for every
subset. The proof uses neither decidable membership nor uniform
computation of arbitrary subsets.

## Computing the enumeration

A [single fixed point](../Hstar/Oracle/LayerEnumeration.lean) suffices.
Suppose a program `u` takes an enumerator of `X` to one of `F X`.
Write `shift f p = p ∘ f`. The least fixed point of
`e ↦ (u e) ∘ shift f` enumerates the whole carrier. Applying `u`
once more yields the argument enumerator used in the test.

The proof of `enumerate_eq` establishes equality with the specified
join of boxes. The upper bound is by fixed-point leastness. For the
other bound, take all values whose boxes lie below the fixed point
and show that they are closed under construction. No arbitrary callback
is moved through a join in argument position. The [finite programs for
sums and products](../Hstar/Oracle/LayerTerms.lean) provide concrete
transformers.
