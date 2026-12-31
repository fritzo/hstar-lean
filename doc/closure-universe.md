# What Scott closures alone can interpret

Dependent functions into ordinary Scott types have an especially simple
closure. They require **no negative parameter**, even over arbitrary
[observer domains](observer-types.md). The tradeoff is that a function
always exists.

## A short dependent product

Write `c` for a Scott closure, so `V c = c`. It represents its fixed
points. Precomposition `C B c` turns it into an observer type, where
`B` composes and `C` exchanges arguments. This lift preserves and
reflects order and preserves type intersection. See
[ObserverLift](../Hstar/Oracle/ObserverLift.lean).

Let `R` be a domain of inputs. Require only that `d x` is a Scott
closure whenever `x` belongs to `R`. The type of canonical sections
is itself a Scott closure.

```
F = R ∘ S d
F f = f    iff    R f = f  and  ∀ x in R, d x (f x) = f x
```

Here `S d f x = d x (f x)`. The least section is `R (S d BOT)`, where
`BOT` is least information. The full [product construction](observer-products.md)
reduces to `C B F`. [ObserverSectionClosure](../Hstar/Oracle/ObserverSectionClosure.lean)
proves these statements for all completed programs.

## Two dependent types for the fixed point combinator

Choose `d x = V (b x)`. Each result `z` must satisfy `b x z ≤ z`.
The least canonical section is `R (Y ∘ b)`, where `Y` takes least
fixed points. Taking both `R` and `b` to be identity gives
`Y` as the least program `f` satisfying `x (f x) ≤ f x` everywhere.
See [ObserverLeast](../Hstar/Oracle/ObserverLeast.lean).

There is a second, polymorphic reading. `V V = V`, so the observer
type `C B V` of Scott types contains `V` itself. The dependent product
of the identity family over this domain requires both

```
f ∘ V = f
∀ c, V c = c  implies  c (f c) = f c.
```

[ClosureUniverse](../Hstar/Oracle/ClosureUniverse.lean) proves `Y` is
again the least inhabitant. The greatest program `TOP` is a different
inhabitant. More generally every Scott closure fixes `TOP`. Thus we can
quantify over the same universe that contains the resulting dependent
function type, but this semantics cannot use lack of inhabitants of an
ordinary Scott type to express falsity. The argument concerns this
universe of programs only. No Lean universe rule follows.

Run `lake build Hstar.Oracle.ClosureUniverse`.
