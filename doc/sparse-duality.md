# Functional dualities for program types

Use the defining comparisons directly. Both graphs have at most one
positive entry per row and column after equal partners merge. Such a
graph specifies a partial function. Low density alone gives no reason
to store a binary relation. The principal test operation reverses
order and would require a separate unary function if materialized.

## Two mathematical criteria

Write `f x` for application, `I` for identity, `K x` for the constant
function returning `x`, `B` for composition, `C` for argument exchange
and `J` for join. Write `∘` and `⊔` for composition and join in infix
form. `≤` is information order. `BOT` and `TOP` are its extremes.
`DIV` sends every value other than `BOT` to `TOP` and fixes `BOT`.

* `Adj f g` means `f x ≤ y` exactly when `x ≤ g y` for all `x,y`.
  The programs form a Galois connection. Equivalently
  `I ≤ g ∘ f` and `f ∘ g ≤ I`.
* `Names u p` means `p` is `N u`, the [annihilator](bounds-and-closures.md)
  returning `BOT` on inputs below `u` and `TOP` everywhere else.
  Equivalently `p u = BOT`, `I ≤ K u ⊔ p` and `DIV ∘ p = p`.

The criteria are exact in the completion. Either pair of arguments
determines the other argument uniquely. A finite database need not
contain a partner or the intermediate terms of a criterion. The
criteria apply whenever their constituent terms are available.

[SparseDensity](../Hstar/Oracle/SparseDensity.lean) proves the counting
bound. With `n > 50` distinct identifiers the positive density is strictly
below two percent once functionality holds. This is a cardinality bound.
It says nothing about join cost, temporary duplicates, actual match
counts or the occupancy of a separately inferred negative relation.

## Moving information

[SparseAdjoint](../Hstar/Oracle/SparseAdjoint.lean) gives the general
rules. If `Adj f g`, both ways of moving a factor are exact.

```
f ∘ x ≤ y    iff   x ≤ g ∘ y
x ∘ g ≤ y    iff   x ≤ y ∘ f
```

So `Adj (B f) (B g)` and `Adj (C B g) (C B f)`. The composite
`g ∘ f` is a Scott closure. If also `Adj h k`, then
`Adj (f ∘ h) (k ∘ g)` and `f ≤ h` iff `k ≤ g`. Seeds include
`Adj BOT TOP`, `Adj I I`, `Adj K (C I BOT)`, `Adj (C I TOP) K`
and [the left adjoint of composition](composition-test.md).

[SparseBound](../Hstar/Oracle/SparseBound.lean) identifies the special
case and the converse characterization.

```
Names u p    iff   Adj (C I u) (J p ∘ K)
Adj f g      iff   for all u p, Names u p implies Names (g u) (p ∘ f)
```

The second equivalence quantifies over the whole completion. Its forward
direction gives a short transport rule given witnesses.
The first suggests specializing the general criterion to save four
intermediate applications when working with bounds.

## A dependent type in one comparison

Given `Names u p`, the judgment that `f` meets the varying specification
`v` at every input below `u` becomes a single comparison.

```
(∀ x ≤ u, f x ≤ v x)     iff     f ≤ p ⊔ v
```

For constant `v = K w` this recovers the [principal
arrow](../Hstar/Oracle/PrincipalTypes.lean). If `Names w q`,
the arrow itself has name `q ∘ C I u`. Downward-closed bounds always
contain `BOT`. They express partial correctness and alone cannot
represent falsity by an empty type.

[SparseSeeds](../Hstar/Oracle/SparseSeeds.lean) also gives
`Names BOT DIV`, `Names TOP BOT` and `Names I (Y ∘ SEMI)`, where
`Y` is the least fixed point combinator and `SEMI` the three-valued
test closure. Thus each adjunction supplies both negative names, using
the two ways to move a factor across a comparison with identity.

Run `lake build Hstar.Oracle.SparseSeeds Hstar.Oracle.SparseDensity`.
These are candidate semantic laws, with no claim of installed relation
support or end-to-end performance measurements.
