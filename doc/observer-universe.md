# A finite universe of observer types

There is a closed program `U` whose fixed points are **exactly** the
[observer type codes](observer-types.md). The code for a transformer
`f` has an unusually short membership law.

```
x belongs to U f    iff    ∀ g, f g x ≤ g x
```

In words, the transformer can never improve an observation at that
input. The map `U` is a Scott closure. Its value is the least code above
the argument, so `U R = R` can replace the three defining equations when
recording a type. This is a semantic result on completed programs,
including an explicit finite term. It does not by itself give an
interpretation of Lean.

## The construction

Write `I` for identity, `K` for constant functions, `B` for composition,
`C` for argument exchange, `S` for substitution and `J` for join.
Write `⊔` for join and `∘` for composition. The existing pair binder
`A`, closure `V`, least fixed point `Y` and three-valued test closure
`SEMI` suffice.

```
M       = A ∘ C B
need f  = M ∘ C f
fail f  = (Y ∘ SEMI) ∘ C (f ∘ K)
U f     = V (J (fail f) ∘ C B (I ⊔ need f))
```

[ObserverHull](../Hstar/Oracle/ObserverHull.lean) gives the proof.
Fix an input `x` and consider the callback `h g = f g x`.
The [evaluation adjoint](evaluation-adjoint.md) turns
`∀ g, h g ≤ g x` into two requirements. The first is
`h ∘ K ≤ I`, detected by `fail f x = BOT` because
`Y ∘ SEMI` annihilates identity. The second is `need f x ≤ x`.
These are exactly a guard and a closure. By the observer comparison
law, any code above `f` admits only such inputs. Conversely the code
admitting exactly these inputs lies above `f`.

[ObserverUniverse](../Hstar/Oracle/ObserverUniverse.lean) uses the
iteration law to avoid spelling the closure twice. The term
`Domain.Spell.classifier` is checked by `classifier_value`.

## Algebraic special cases

Let `DIV` test nonzero inputs and let `P` be intersection of Scott
types. [ObserverAlgebra](../Hstar/Oracle/ObserverAlgebra.lean) proves
the following identities without hypotheses.

```
U BOT       = I
U (f ⊔ g)   = P (U f) (U g)
U (C B f)   = C B (V f)
U (K f)     = J (DIV ∘ f)
U (S d)     = J ((Y ∘ SEMI) ∘ d)
```

In particular `U (S d)` admits precisely those `x` with `d x ≤ I`.
The second law gives a way to combine constraints without constructing
logical conjunctions.

## Where self-containment stops

The observer code `C B U` has all and only observer codes as members,
including itself and the empty code `TOP`. The dependent product of the
identity family over it is empty. This contrasts with the
[universe of Scott closures](closure-universe.md), where `Y` selects
a member of every type.

[ObserverSelf](../Hstar/Oracle/ObserverSelf.lean) pinpoints why this is
consistent with an unstratified universe. The identity map on each type
`R` has canonical representative `R I`. Yet no program taking bare
codes to codes gives the corresponding family of endofunction types,
even on types with a greatest member. The detector `DIV` is a canonical
endomorphism of the singleton bottom domain but fails to preserve the
larger domain below identity. This contradicts the inclusion that
monotonicity of such a family would require. The
[product rules](observer-products.md) use additional information
about the input type. They do not supply unrestricted universe-level
dependent function formation.

Run `lake build Hstar.Oracle.ObserverAlgebra Hstar.Oracle.ObserverSelf`.
