# Callback programs for inductive datatypes

A finite program can recognize exactly the values of any locally
decoded recursive polynomial datatype, compare arbitrary functions on
them and support membership by order. The same construction handles
branching and repeated recursive fields. It needs one decoder equation.
The result concerns the completed observation model. The separate
[arithmetic proof translation](loop-arithmetic.md) currently runs on
an orbit.

## The construction

Build a shape from singleton labels, a recursive slot, sums and products.
Replacing the slot by a set `X` gives the constructor arguments `F X`.
Write `f` for a program constructing a value from its arguments.
The datatype `D` is the least set closed under `f` on `F D`.
For example a tree has a choice between a leaf label and a pair
of independently chosen subtrees.

The [finite compiler](../Hstar/Oracle/LayerScanTerms.lean)
assigns to each shape a program `U` transforming a callback restriction
`r`. Here juxtaposition is application, `∘` is composition,
`λ` denotes abstraction and `pair x y h = h x y`. The two injections
`L x p q = p x` and `R y p q = q y` choose their respective handlers.
Write `a,b` for the programs obtained on the subshapes, already
applied to `r`. Then `U r g` is given by

| Shape | Result on callback `g` |
| --- | --- |
| Singleton `z` | `λx. g z` |
| Slot | `r g` |
| Sum | `pair (a (g ∘ L)) (b (g ∘ R))` |
| Product | `λp. p (a (λx. b (λy. g (pair x y))))` |

The product first binds one child and then the other. A callback
can use either child repeatedly. There is no distribution of a
function across a join of arguments.

Write `I x = x` and `Y` for the least fixed point operator. Given
a proposed decoder `k`, form the [restriction](../Hstar/Oracle/LayerScan.lean)
`s` by least recursion. The one check is on the argument program `t`.

```text
s = Y (λr g. U r (g ∘ f) ∘ k)
t = U s

t (k ∘ f) = t I
```

This last equation is equivalent to `k (f x) = x` for all `x` in
`F D`. It permits a decoder that loses information elsewhere.
When `f = k = I` it is automatic.

## The consequences

Write `≤` for observation order, `C r x g = r g x` and `Scope` for
the [pointwise restriction property](pointwise-restrictions.md).
For every recursive shape the check gives all of the following.

```text
Scope s
s g ≤ s h     iff   g x ≤ h x for every x in D
C s x = C I x iff   x belongs to D
C t y = C I y iff   y belongs to F D
```

One order comparison also serves as membership. For **every** subset
of the data there is a completed `p` such that `k x ≤ p` holds exactly
on that subset for `x` in `D`. A finite name for every such `p` is
not required. The [precise condition](../Hstar/Oracle/LayerScanPower.lean)
even for nonrecursive shapes is that the least behavior is absent from
`F D`. A bottom argument would pass every comparison. To prove
sufficiency, [make the outermost case split additive](../Hstar/Oracle/LayerScanCases.lean).
On sums, replace a point selector by the two handlers that run it
on reconstructed tags. On products run it on the reconstructed pair.
The resulting test uses its input once in function position, so it
separates a point from the join of all other points.

## Why the check works

[Two independent implications](../Hstar/Oracle/LayerScanDomain.lean)
are enough. If `r` uses only a set `X`, then `U r` uses only `F X`.
If `r` preserves evaluation on `X`, then `U r` preserves evaluation
on `F X`. The first implication bounds every finite approximation
to `s` by the intended data in the sense of dependence. The second
allows us to read the check at every argument whose children already
preserve evaluation. Thus preservation is closed under construction.
The two properties meet at the least datatype. Exact recognition uses
[forced evaluations on selectable sets](positive-restrictions.md).

These implications imply `Positive U` in the sense of
[induction by absorption](positive-restrictions.md). Even without
specifying a datatype, `Positive U` together with the check implies
`Scope s`. A global decoder equation `k ∘ f = I` gives positivity of
the entire step. Positivity of subprograms suffices for positivity of
the sum and product combinators. These are candidate unary rules.

## Review

Names are relative to `Hstar.Observation.Completion.Generation.Layer`.
See `scan_restriction`, `Traverses.decoded_iff`, `Traverses.operator`,
`Shape.traverses`, `Shape.power` and `Shape.exact`.

```sh
lake build Hstar.Oracle.LayerScanPower
lake env leanchecker Hstar.Oracle.LayerScanTerms Hstar.Oracle.LayerScanDomain Hstar.Oracle.LayerScanPower
```
