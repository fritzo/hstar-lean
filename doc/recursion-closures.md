# Two closures of recursion bodies

A body `f` can grow as far as `f ∘ V f` without changing its fixed
points. There is a smaller natural stopping point `V f ∘ f`. It is
the least transitive extension of `f`. These two operations are
themselves closures, represented by short finite programs. All the rules
on this page run on ordinary program facts.

## Definitions and order

Use `I` for identity, `B` for composition, `S` for the combinator
sending `a,b,x` to `a x (b x)`, `V f x` for the least value above
`x` that `f` maps below itself and `Y f` for the least fixed point.
Write `≤` for program order, `⊔` for join and `∘` for composition.
Define the two optional constants by

    L = S (B B V) I           L f = V f ∘ f
    R = S B V                 R f = f ∘ V f

These are local letters, unrelated to the rejection and callback
programs in the logic. [WorkTransitiveTerms](../Hstar/Oracle/WorkTransitiveTerms.lean)
proves both application equations for every completed argument.
Here are the four independently certified bundles in
[WorkTransitiveRules](../Hstar/Oracle/WorkTransitiveRules.lean).
The namespace is `Work.Saturate`. A double arrow represents two clauses.

```text
constants
  Closure L, Closure R, L ≤ R, R ≤ V
  Y ∘ L = Y, Y ∘ R = Y
  R ∘ L = R, L ∘ R = R
  V ∘ R = V, R ∘ V = V, V ∘ L = V, L ∘ V = V

localLaws
  L f = V f ∘ f, R f = f ∘ V f
  V f = I ⊔ R f
  L (f ∘ g) ∘ f ≤ f ∘ L (g ∘ f)
  R (f ∘ g) ∘ f ≤ f ∘ R (g ∘ f)

tests
  L f = f  ↔  f ∘ f ≤ f
  R f = f  ↔  f ∘ (I ⊔ f) ≤ f

sandwich
  f ≤ g, g ≤ R f  ⇒  Y g = Y f
  f ≤ g, g ≤ R f  ⇒  g ∘ V f = R f
  f ≤ g, g ≤ R f  ⇒  V g = V f
```

The last two unconditional inequalities specialize the simulation
theorem `slide` and can be abstracted. The test rows give leastness
by closure. For example if `f ≤ g` and `g ∘ g ≤ g`, then
`L f ≤ L g = g`. They require no assumption of distribution over join.

## Why the larger endpoint works

For a prefixed point `x`, meaning `f x ≤ x`, the closure satisfies
`V f x = x`. Any intermediate `g` agrees with `f` there.
Every prefixed point of `g` is also prefixed for `f`, so the two
maps have identical prefixed points and identical fixed points.
Conversely any map agreeing on all prefixed points of `f` lies below
`R f`, by testing it at `V f x`. See `greatest`, `interval` and
`same`. This maximality is for agreement on prefixed points.

## Negative control

The two operations really differ. Use the program taking the projections
`u,v` of its argument to the pair `(u v,u)`. On the seed `(I,BOT)`,
where `BOT` is least, it produces `(BOT,I)`, already prefixed. But
closing the seed first gives an input with both projections above `I`.
The first output is now at least `I`. Theorem `distinguish` proves
failure of the reverse comparison on explicit finite terms.

```sh
lake build Hstar.Oracle.WorkTransitiveRules
lake env leanchecker Hstar.Oracle.WorkTransitiveTerms Hstar.Oracle.WorkTransitiveLaws
```
