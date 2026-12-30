# Ground equations for guarded arithmetic

Six fixed closed equations, application congruence and computation with
`S` and `K` suffice for all program conversions in the
[guarded arithmetic](guarded-arithmetic.md) of perfect binary trees.
For the power set presentation the same method needs exactly one more
equation, decoding the seed. The proofs
[`trees_strength` and `hierarchy_strength`](../Hstar/Oracle/AuditLocalArithmetic.lean)
each give exact program conversion, translation of every derivation of
`Power.Deriv .full`, and truth of every provable closed target.
Names below are relative to `Hstar.Observation.Completion.Reflection.Audit`.

## Eliminating fresh probes

[`Basis.exact_iff`](../Hstar/Oracle/AuditLocalExact.lean) works on
**all** closed programs, independently of arithmetic. A ground proof
uses closed programs throughout. Its rules are equivalence, application
congruence, the computations `S f g x = f x (g x)` and `K x y = x`,
and the six fixed pairs in [`Basis.law`](../Hstar/Oracle/AuditLocalBasis.lean).
The result is exactly `Closed`, the closed conclusions of the
[fresh-variable audit](conversion-audit.md).

Write `I x = x`, `B f g x = f (g x)`, `C f x y = f y x`, and
`f ∘ g = B f g`. Application associates to the left and composition
to the right. `BOT` and `TOP` are the finite programs for the least
and greatest behaviors. These are the six closed equations.

```
(B S) ∘ S ∘ (S (K S)) = C (B ∘ S ∘ (B S) ∘ S) S
S ∘ (S (K K))         = K
C (B ∘ S ∘ K) K       = B K
C (S ∘ K) I           = I
TOP                   = K TOP
BOT                   = K BOT
```

The [proof](../Hstar/Oracle/AuditLocalLift.lean) models an additional
variable by switching to the algebra of unary programs. Application in
this algebra sends `f` and `g` to `S f g`. The first two equations give
the substitution and constant laws there, with `K S` and `K K` as the
new combinators. The third gives `S (K f) (K x) = K (f x)`. Thus replacing
each value `x` by `K x` preserves application. In particular all six
**closed** equations still hold, allowing nested probes. The last two
supply absorption in every such algebra.

Assign the fresh variable the identity program and old variables
constant programs. Probing an old expression with value `f` now gives
`S (K f) I`, equal to `f` by the fourth equation. This interprets
the fresh rule in every algebra satisfying the six equations. Taking
the quotient by ground derivability gives a ground proof. Conversely
all six equations have fresh proofs. No minimality claim is made for
the list of six.

## What depends on the data

[`tags_iff`](../Hstar/Oracle/AuditLocal.lean) isolates the only
data-dependent obligation. Write `z` for the seed and `k` for the decoder.
The four guarded schemes and eighteen inherited schemes all have fresh
proofs exactly when `k z = K` and every user-supplied background equation
have such proofs. The inherited schemes decode the two case tags with
identity. The data successor needs no global decoding equation.

For [canonical polynomial shapes](../Hstar/Oracle/AuditLocalShape.lean)
with a base case, `shape_seed_reduce` proves `k z = K` by directed
computation. A recursive field then suffices for `shape_strength`.
The tree example copies the same recursive argument into both fields.

For any semantically valid orbit, [`Basis.relative_iff`](../Hstar/Oracle/AuditLocalRelative.lean)
allows replacing the background equations with ground derivations
using the additional pair `k z = K`. In the power set example the orbit
proof justifies adding it. [`hierarchy_gap`](../Hstar/Oracle/AuditLocalPower.lean)
shows why it cannot simply be dropped. The decoder begins with the
join symbol `J`. The audit assumes no join laws beyond the equations
on the two bounds. Reinterpreting `J` as the greatest behavior preserves
those equations and makes the decoder always return the greatest
behavior, distinct from `K`.

## Why computation alone falls short

[`seed_gap`](../Hstar/Oracle/AuditLocalGround.lean) separates the
weaker ground calculus with just substitution, constants and both
absorptions from the fresh calculus. Suppose the weaker calculus
proves `k z = K`. It then proves that `k ∘ (K z)` and `K K` agree on
every closed argument. It still cannot prove equality of the two
functions. In a graph model of these rules, a constant function records
outputs only for empty input support. A composition recording an output
there also records it at larger supports. This distinction disappears
under application.

These are results about unbounded derivations. They give no estimate
of the intermediate applications needed in a fixed finite search.

```sh
lake build Hstar.Oracle.AuditLocalArithmetic Hstar.Oracle.AuditLocalPower Hstar.Oracle.AuditLocalGround
lake env leanchecker Hstar.Oracle.AuditLocalExact Hstar.Oracle.AuditLocalLift Hstar.Oracle.AuditLocalGround
```
