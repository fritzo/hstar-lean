# Dependent functions from one sparse lookup

An [observer type](observer-types.md) `R` and a program `T` returning
observer types on members of `R` determine a dependent function type.
Its members are precisely the programs `f` satisfying both conditions

* `R f = f` chooses the greatest representative of the function.
* For every member `x` of `R`, the result `f x` belongs to `T x`.

Any section satisfying the second condition has canonical representative
`R f`, with the same values on all members. Hence ordinary program
equality and information order on canonical representatives are exactly
their pointwise versions. This is extensionality by normalization.

## Two comparisons without a name

Let `C` exchange arguments, `B` compose, `I` be identity and `S`
substitute, so `S f g x = f x (g x)`. Write `BOT` and `TOP` for least
and greatest information. For arbitrary raw programs the second
condition alone is equivalent to the following two comparisons.

```
S (C T BOT) f ≤ R BOT
S (C T I) f   ≤ R f
```

[ObserverSection](../Hstar/Oracle/ObserverSection.lean) also proves that
`M = R ∘ S (C T I)` is a Scott closure. This uses only the code laws for
fibers at admitted inputs. In particular the family may be undefined as
a type elsewhere. Information order matters for this account of
dependency. If `x ≤ y` are both admitted, then `T x ≤ T y` and every
member at `y` is a member at `x`. Families that violate this restriction
need a different representation.

## One first-class code

To reuse the product itself as an input type, supply the
[principal test criterion](sparse-duality.md) `Names (R BOT) q`. Thus `q` is the
annihilator of the failure detector of the domain. For every observer
`g`, the equation `q g = BOT` says `g` vanishes on every member of
`R`. This follows directly from the observer comparison law.

```
F = q ∘ S (C T BOT)
product R q T = J F ∘ C B M
```

Here `J` computes join. `F f` detects a failure anywhere in the
domain. The product tests that this vanishes and that `M f = f`.
[ObserverQuantifier](../Hstar/Oracle/ObserverQuantifier.lean) proves
formation, the precise membership equivalence, abstraction, application
and agreement with the bounded construction below. This works also for
the empty input type and for the [two-selector
example](../Hstar/Oracle/ObserverBranch.lean) with no greatest member.
The extra name exists for every code in the completion. We do not have
finite names for all finite codes.

## Reversing the lookup for nested products

If `Names u (R BOT)`, then `u` is the greatest member. Failure anywhere
is equivalent to failure there by monotonicity. Replace `F` by
`T u BOT ∘ C I u` and call the result `pi R u T`. In this version
there is an especially simple way to get the next bound.

```
Names u (R BOT)     Names v (T u BOT)
-------------------------------------
Names (R (K v)) ((pi R u T) BOT)
```

Here `K v` returns `v` on every input. In particular an upper bound
for the final fiber suffices. The product code can be formed even if the
final fiber is empty. See [ObserverProduct](../Hstar/Oracle/ObserverProduct.lean)
and the finite witnesses in [ObserverTerms](../Hstar/Oracle/ObserverTerms.lean).

## Why the lookup matters

[ObserverVariance](../Hstar/Oracle/ObserverVariance.lean) rules out a
uniform program taking the input code alone to the product code even for
the constant result type containing only `BOT`. For inputs restricted
to `BOT`, the nonzero detector `DIV` is a canonical section. For all
inputs, it fails at identity. The required direction of inclusion
violates monotonicity. This obstruction depends on the representation.

Run `lake build Hstar.Oracle.ObserverTerms Hstar.Oracle.ObserverVariance Hstar.Oracle.ObserverBranch`.
