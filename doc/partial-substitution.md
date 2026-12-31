# Observer types preserve application

An [observer type](observer-types.md) is **exactly a Scott closure
preserving pointwise application**. It suffices to check one inequality
involving only composition and argument exchange beyond the closure
test. This gives an alternative to mentioning the
[universe program](observer-universe.md) in type formation rules.

## The equations

Write `I` for identity, `K` for constant functions, `B` for composition
`∘`, `C` for exchanging arguments and `S g h x = g x (h x)`.
Programs `g,h` play the role of open terms in a shared environment `x`.
`V` is Scott's closure constructor. The following are equivalent on all
completed programs `r`.

```
U r = r
V r = r    and    (C B r) ∘ B ≤ B r ∘ B
V r = r    and    r (S g h) = S (r g) (r h)    for every g,h
```

The order is information order. In the last line, a useful equivalent
with one fewer variable is `r ∘ S g = S (r g) ∘ r`. The middle inequality
says precisely that `g ∘ (r h) ≤ r (g ∘ h)` for all `g,h`. Call this
property laxity with respect to postcomposition.

## Why this forces partial substitution

Even without idempotence or extensivity, laxity forces a simple form.
At every environment `x`, either all results are top (`TOP`), or
`r g x = g (r I x)` for every open term `g`. Equivalently,

```
r g x = r BOT x ⊔ g (r I x)    with r BOT x in {BOT, TOP}.
```

Here `BOT` is bottom and `⊔` is join. Applying the nonbottom detector
after `r BOT` proves the dichotomy. If `r BOT x = BOT`, the callback
`h g = r g x` is bounded on constants. Indeed for a value `y`, applying
its principal failure test after `r (K y)` gives bottom at `x`.
Laxity also gives `a (h b) ≤ r I x` whenever `a ∘ b ≤ I`. Thus the
[argument extraction theorem](evaluation-adjoint.md) bounds `h g`
by `g (r I x)`. Laxity supplies the reverse inequality directly.

Both cases preserve pointwise application. Conversely preservation
and `K x ≤ r (K x)` imply laxity by taking the constant left operand.
Laxity is closed under composition. A strict lax transformer is ordinary
precomposition by `r I`.

## A second finite closure

Write `W` here for `Domain.substitutions`. It maps any transformer to
the least lax one above it. It uses the two quantities `fail` and
`need` of the universe construction without iteration.

```
W f g x = fail f x ⊔ g (need f x)
V W = W
W r = r    iff    (C B r) ∘ B ≤ B r ∘ B
U = V ∘ W ∘ V
```

For the last equation it matters that `W (V f)` is extensive.
Iterating an extensive partial substitution gives an observer type.
Minimality gives the equation. No step presumes that an arbitrary
program preserves joins in its input.

## Lean entry points

In `Hstar.Observation.Completion.Dependent.Domain`, see `nature`,
`Lax.shape`, `preserves_iff`, `substitution_iff`, `Lax.iterate`,
`sub_least`, `sandwich` and `Spell.substitutions_value`.
Run `lake build Hstar.Oracle.SubstitutionClosure`.
