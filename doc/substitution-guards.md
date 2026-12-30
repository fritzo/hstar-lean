# Certifying restrictions by substitution

Two equations recognize exactly the [pointwise restrictions](pointwise-restrictions.md)
that depend only on a given selectable datatype. The
[finite program test](../Hstar/Oracle/SamplingCertificate.lean)
applies to any [data programs](data-projections.md), including
products, sums and trees. No decoding of logical formulas is needed.

## The equations

Let `U` be the projection of functions onto the datatype, implemented
by the enumerator and equality test. Write `B f g x = f (g x)`,
`C f g x = f x g`, `S f g x = f x (g x)` and `f ∘ g = B f g`.
For a candidate program `P` abbreviate `(B P) ∘ S` by `W`. The test is

```text
P ∘ U       = P
C B P ∘ W   = W
```

The first says that if `f x ≤ g x` on the datatype then `P f ≤ P g`
in program order. The second says that `P` absorbs its insertion into
every pointwise context `h`.

```text
P (S h (P f)) = P (S h f)
```

Together they justify the export rule for `P`. Its domain may be
strictly smaller than that of `U`. For example, a program may ignore
one branch of a sum. The equations can serve as premises of one positive
rule for the unary property `Scope P`. The separate certificates
for identity and zero masks in the [shared export](pointwise-restrictions.md)
do not need a selectable ambient datatype.

## Why this is enough

A function that is invisible after projection can change arbitrarily many
irrelevant coordinates at once. We work in the completion. Names below
are relative to `Hstar.Observation.Completion.Samples`.

1. Substitution implies idempotence and compatibility with join. Each
   fiber of `P`, the functions with a given projected value, has a
   greatest element by [Substitution.residual](../Hstar/Oracle/SamplingSubstitution.lean).
   Finite joins of functions in the fiber stay in it. To take the
   possibly infinite join, use directed continuity on the concrete
   approximations from below.
2. Let `m` be this greatest element for the fiber of the least behavior
   `BOT`. Then `P (g ⊔ m) = P g`, where `⊔` denotes join. At any datum
   `x` where some `P f x` differs from `f x`, pick a test sending one
   value to `BOT` and the other to the greatest behavior `TOP`. Use
   the selector for `x` to run this test at `x` alone. Substitution
   identifies the two projected results. Thus a function attaining
   `TOP` at `x` is in the fiber of `BOT`, so `m x = TOP`.
3. If `f ≤ g` on all fixed evaluations, then `f ≤ g ⊔ m` on the
   entire datatype. The first equation gives `P f ≤ P g`.
   The reverse implication follows by evaluating the comparison.
   [substitution_iff](../Hstar/Oracle/SamplingSeparation.lean)
   combines these steps. It assumes no initial idempotence.

The argument needs a selector returning identity at a chosen point
and bottom at all other data. [Below identity](deflation-restrictions.md)
no such assumption is needed, and one comparison with `B K` suffices.
The unrestricted problem remains open.

## An equivalent pair of laws

Substitution can be split into independent operations without any
hypothesis on the input domain. [post_join](../Hstar/Oracle/SamplingPacking.lean)
proves equivalence with the conjunction

```text
P (h ∘ P f)     = P (h ∘ f)
P (g ⊔ P f)     = P (g ⊔ f)
```

For the less immediate direction, write `pair x y k = k x y`.
Encode two values by `pair x BOT ⊔ pair BOT y`. The two projections
recover the two values, since join distributes over application in
function position. Postcomposition and join can therefore form and
consume a pair pointwise. In particular they implement application.
This argument uses no general distributivity in argument position.

```sh
lake build Hstar.Oracle.SamplingCertificate Hstar.Oracle.SamplingPacking
lake env leanchecker Hstar.Oracle.SamplingSeparation Hstar.Oracle.SamplingPacking
```
