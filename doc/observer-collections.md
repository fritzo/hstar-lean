# What survives generation of an observer type?

Every collection determines a smallest [observer type](observer-types.md)
containing it. This operation preserves exactly the information used by
the annihilator comprehension formula in the second-order calculus.
It can lose comparisons between programs.

## The singleton and the meet

Write `N x` for the [principal name](sparse-duality.md), returning
bottom (`BOT`) on inputs below `x` and top (`TOP`) elsewhere. Write
`K` for the constant function constructor, `I` for identity, `⊔` for join,
and `≤` for information order. Given a predicate `X` on completed programs,
define

```
single x f   = N x ⊔ K (f x)
generated X  = infimum of single x over x satisfying X
```

For an observer code `r`, membership of `x` is simply `r ≤ single x`.
Thus `generated` reverses inclusion and recovers every code from its
members. Distinct singletons are incomparable. Even in the completion no
program sends every `x` to `single x`. Existence of the meet is external.

## The exact preservation law

Generation preserves the universal inequality defining the
[observer universe](observer-universe.md). Given a transformer `F`,

```
F ≤ generated X   iff   for every x satisfying X and every g, F g x ≤ g x.
```

Replacing `X` on the right with all members of `generated X` leaves it
unchanged. Specialize to `F = K f`. Taking `g = BOT` suffices, giving

```
f ≤ generated X BOT   iff   f vanishes on X.
```

In particular the collection has a greatest vanishing test. The zero
set of that test is its polar closure. This explains exactly how the old
comprehension formula fits. Write `DIV` for the test detecting nonbottom,
`∘` for composition and `X` for the inputs satisfying a well-formed
formula in a fixed environment. A witness `p` satisfies the original
annihilator formula **if and only if**

```
DIV ∘ p = N (generated X BOT).
```

This is an intended-model theorem. Passing to the generated type requires
no continuity hypothesis on the predicate. The formula still asks for
existence of a witness.

## A sharp limitation

Every code containing both Church booleans `K` and `K I` contains
`BOT`. Its least member lies below both, so vanishes at both crossed
extreme inputs and hence is bottom. The constant function `K I` lies
below `x ↦ x I I` at both booleans but fails the comparison at bottom.
Thus a general pointwise inequality on a collection cannot simply be
checked on its generated type.

## Lean entry points

In `Hstar.Observation.Completion.Dependent.Domain`, see
`single_at`, `Code.single_le`, `Code.recover`, `invariant`, `zero_bound`,
`polar`, `comprehension`, `canonical`, `Code.cross` and `lost`.
Run `lake build Hstar.Oracle.ObserverAnnihilator Hstar.Oracle.ObserverCollectionLimit`.
