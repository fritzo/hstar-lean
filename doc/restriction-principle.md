# Four program laws for restricted reasoning

The [observer universe](observer-universe.md) has a quantified rule of
use. Four unconditional program comparisons suffice to **prove** it in
the unary Horn calculus. Eight further native rules, including
[application preservation](partial-substitution.md), can be eliminated
from all future extensions containing this base.

## The rule of use

Write `≤` for information order, `⊔` for join, `∘` for composition,
`BOT` for the least program, `I` for identity, `K` for the constant
function constructor, `B` for composition as a program, `J` for join
as a program, `E x g = g x` for evaluation, `S` for pointwise application
and `D` for the nonbottom detector. The code `U f` is a closure on
observers. Define a local condition `At` on environments by

```
At f x       iff   for every g, f g x ≤ g x.
h ≤ U f k    iff   for every x, At f x implies h x ≤ k x.
```

The second line is the theorem `Restriction.theorem_of_four`. For
example, equality of two restricted programs is exactly their pointwise
agreement on all admissible environments.

## Four laws

Write `r = U f` and abbreviate `T x p = J p ∘ K ∘ E x`. Each law uses
at most two independent arguments.

```
I ⊔ f ≤ r
r ∘ r = r
r g = (D ∘ r BOT) ⊔ (g ∘ r I)
E x ∘ U (T x p) ≤ E x ⊔ K (D (p x))
```

The inequalities become equations by joining with the upper bound.
`Four.equations` closes each with projections, so the actual additions
are four ground equalities. `Four.certified` checks all four for the
specific finite term `Domain.Spell.classifier` in the completion.
The background is [the internal collection theory](internal-collection.md)
and the signed native bridges for program facts.

The last law is the key. For a test `p` vanishing at `x`, the transformer
`T x p` changes no observer at `x`. Otherwise the right side is top.
Internally choose the principal test of `x`, whose existence is a
theorem of the background. If `At f x`, then `f ≤ T x p` by monotonicity
of application below `x` and failure of the test elsewhere. The last law
now gives `r g x = g x`. In the other direction suppose `r BOT x = BOT`.
Idempotence and the third equation give `r g (r I x) = g (r I x)`,
so `At f (r I x)`. Also `x ≤ r I x`, which lets us bound any
`h x` from the hypothesis at `r I x`. If the test fails, `r g x` is
already top.

## Eliminating accelerators

`Restriction.conservative` covers all eight rules in `shortcuts` and
the signed orientations of their premises and conclusions.

```
U BOT = I
U (U f) = U f
U (K f) = J (D ∘ f)
f ≤ U g              implies   U f ≤ U g
U (U f ∘ U g) = U (f ⊔ g)
B g ∘ U f ≤ U f ∘ B g
U f ∘ S g = S (U f g) ∘ U f
E x ∘ f ≤ E x        implies   E x ∘ U f = E x
```

This separates the assumptions from proof optimization. The four laws
themselves remain additions to the background, justified in the
completed model. Conservativity concerns unbounded deduction. Neither
the statement nor its proof supplies a bound on the number of
intermediate expressions in a finite saturation run.

## Review

All names in this note use
`Hstar.Observation.Completion.Reflection.FirstOrder.Restriction` except
`Domain`, under `Hstar.Observation.Completion.Dependent`.
Run `lake build Hstar.Oracle.RestrictionShortcuts` and
`lake env leanchecker Hstar.Oracle.RestrictionShortcuts`.
