# Numbers as complemented singletons

The [two equations for sets](boolean-center.md) also recognize numbers.
Use the same program for a number and its singleton. Membership and
inclusion then have the same spelling. The [callback translation](loop-arithmetic.md)
uses this order test directly. The earlier translation below names
sets by zero tests on the same data range.

## One test for both sorts

A set differs from precisely its complement if and only if it is a
singleton. Here we say that an index differs from a set if it differs
from **some** index in the set. Thus every index differs from a set of
size at least two, and none differs from the empty set.

Let `E` and `U` be the lower and upper endpoints from the
[Boolean center](boolean-center.md). Write `⊔` for join, `∘` for
composition, `≤` for observation order and juxtaposition for application.
Write `V f x` for the least `y` above `x` with `f y ≤ y`.
The [stream operations](mask-streams.md) `R` and `t` shift the visible
slots one step forward and backward. The latter discards slot zero.

```text
different x = E ⊔ V R (R x) ⊔ V t (t x)
pair x y    means   x ⊔ y = U  and  x ∘ y = E
```

Use `pair x y` for a set and its complement, and
`pair x (different x)` for a number. The
[domain theorem](../Hstar/Oracle/MaskSingleton.lean) checks the latter
on every program. For a number `n` and a set `x`, membership is
`n ≤ x`. Write `z` for the selector of the initial slot.
The initial number is `E ⊔ z`, successor is `λx. E ⊔ R x`, and
predecessor is `λx. E ⊔ t x`. Predecessor at zero gives the empty set.
Here `λ` denotes function abstraction.

## An iterator on singletons

One [finite program](../Hstar/Oracle/MaskFold.lean) iterates **any**
step `g` with initial value `b`. Let `h` read the first slot, `prev`
be predecessor and `more = h ∘ V t ∘ t`. On the singletons
`h` gives identity at zero and the least behavior otherwise.
`more` exchanges these two outcomes.

```text
fold g b = V (λr x. more x (g (r (prev x)))) (λx. h x b)
add m    = fold successor m
mul m    = fold (add m) zero
```

The [decoder](../Hstar/Oracle/MaskOrbit.lean) uses the same two tests
to select the initial case or return a predecessor. The
[proof theorem](../Hstar/Oracle/MaskArithmetic.lean) instantiates the
[unary library](iterator-clauses.md) on this certified orbit. Its
general version adds one equation for decoding the seed. Thus it uses
thirteen closed equations, two computation laws and thirteen Horn
clauses on a single predicate. It inherits the library's arithmetic
abbreviations by recursion and its zero-set semantics for arbitrary
set programs. The iterator equations above are proved separately.

## Checking the results

See `number_exact`, `number_mem`, `fold_apply`, `add_at`, `mul_at`,
`orbit_point` and `valid` in `Hstar.Observation.Completion.MaskStream`,
and `RankFold.Clauses.singletons` under
`Hstar.Observation.Completion.Reflection`.

```sh
lake build Hstar.Oracle.MaskFold Hstar.Oracle.MaskArithmetic
lake env leanchecker Hstar.Oracle.MaskSingleton Hstar.Oracle.MaskFold Hstar.Oracle.MaskArithmetic
```
