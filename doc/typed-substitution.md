# Recovering typed substitutions from actions on tests

Three equations suffice to certify a substitution **from** a domain
with an observer **into** a domain specified by one equation. Applying
the action to identity reveals the underlying function. A domain with
only an observer can have extra points invisible to this method.

## The translation

Use `X` for the input domain and `r` for its observer. Application is
juxtaposition, `∘` is composition and `≤` is information order.
The observer specification says `r f ≤ r g` exactly when
`f x ≤ g x` at every `x` in `X`. Take the target to be the
equalizer of two programs `a,b`, the points where `a y = b y`.
Use `I` for identity, `B p f = p ∘ f`, `C f x y = f y x`
and `L = C B`. For an action `u` on tests check

```text
r ∘ u ∘ B p = r ∘ (B p) ∘ u        for each of push, dispatch
r (u a) = r (u b)
```

[The two probes](two-probes.md) test whether changing output labels
commutes with substitution. At each input `x`, the consumer
`λf. u f x` must evaluate at a point, necessarily `u I x`.
Thus the first two equations are equivalent to
`r ∘ u = r ∘ L (u I)`. The last then checks target membership.
Conversely, any program `t` mapping `X` into the equalizer passes
these three equations with `u = L t`.

[RelabelRestriction](../Hstar/Oracle/RelabelRestriction.lean) proves
that order between two such actions, observed through `r`, reduces
exactly to comparing their effects on identity. It also shows how any
order valid on the equalizer transfers through `u` to an ordinary
order between `r (u f)` and `r (u g)`. These are semantic statements.

## A shorter deduction in the Horn theory

Constants and pointwise application suffice for a separate syntactic
replay. Write `K x y = x` and `S f g x = f x (g x)`. Use one
variable `u`.

```text
u ∘ K = K       (B u) ∘ S = (L u) ∘ S ∘ u
-----------------------------------------
             u = L (u I)
```

The second premise expresses preservation of pointwise application.
Instantiate the first argument by a constant and the second by
identity. [SubstitutionRules](../Hstar/Oracle/SubstitutionRules.lean)
checks the conversions. [SubstitutionBundle](../Hstar/Oracle/SubstitutionBundle.lean)
proves signed conservativity over `Direct.equations` and includes the
unconditional application law for `u = L f`. The constant law already
belongs to [the fold equations](fold-arguments.md).

## Exactly which points are visible

For an arbitrary target `Z`, preservation of every valid comparison
forces the underlying map into the **observable closure** of `Z`.
This closure consists of all points satisfying every program inequality
valid throughout `Z`. Equations give the same closure. In
[ForcedPoints](../Hstar/Oracle/ForcedPoints.lean) we prove that a point
`x` belongs just when every program giving a nonempty observation at
`x` also does so at some point of `Z` below `x`.

[ForcedObserver](../Hstar/Oracle/ForcedObserver.lean) expresses this
using the annihilator `N x`, the greatest test vanishing at `x`.
It returns the least program `BOT` on values below `x`, and the
greatest program `TOP` elsewhere. For an observer `s` of `Z`,
membership in the closure is equivalent to

```text
N (N x) ≤ N (s (N x)) ∘ s
```

The order reversing operation `N` is a mathematical tool here.
We do not add it as a program. Equalizers are already closed.

The [tape counterexample](../Hstar/Oracle/ForcedTape.lean) is concrete.
Represent the empty list by `BOT` and insertion by Church pairing.
Every finite approximation to the infinite tape of `TOP` belongs to
the finite lists. Continuity forces every valid comparison at their
limit. The infinite tape differs from each finite one at the first
position beyond its end. No collection of positive program equations
and inequalities on the input can capture exactly this encoding of
finite lists. Changing the empty constructor can change the answer.

## Review

The semantic results use `Hstar.Observation.Completion.Relabel`.
The Horn proof uses `Hstar.Observation.Completion.Reflection.Work.Reindex`.

```sh
lake build Hstar.Oracle.ForcedTape Hstar.Oracle.SubstitutionBundle
```
