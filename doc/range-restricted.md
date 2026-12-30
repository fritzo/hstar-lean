# Binding the substitution variable

The [fourteen unranked clauses](flat-clauses.md) admit a range-restricted
variant with exactly the same finite ground theorems. Every conclusion
variable occurs in a unary premise. The price is two additional premises
in one rule and one fixed closed term inside its conclusion.

## The new substitution rule

Write `U` for the true hypothesis obtained by rejecting the false body,
`I` for identity and `p[t]` for composition. As before `eq(x,y)`
asserts equality of outputs, and `p ⊢ q` is a unary fact on the pair.
Set `known x = (U ⊢ eq(x,x))`. The identity seed is `known I`.
Write `x * y = x y G`, with application left associative and `G`
a single fixed program given below.

```text
p ⊢ q, known x, known y   ⇒   p[x * y] ⊢ q[x * y]
```

Apply this to the identity seed itself. Since `U[t] = U` and
`I[t] = t`, it generates `known (x * y)`. No separate certificate
generation clause is required. Thus it suffices to generate every
program by this one operation starting at identity.

## One binary operation

The [generation proof](../Hstar/Oracle/PointBasis.lean) uses just
the computation laws for substitution `S f g x = f x (g x)` and
constants `K x y = x`. Write `J` for join and `[x,y]` for the
Church pair sending `f` to `f x y`. These definitions specify
closed combinators. Variables `a,b` in the first line are ignored.

```text
P f a x b = f x
A         = K (K (K K))
G x       = x A (K P) [S,J]
```

Then `I * I = G`, `G * I = K`, `G * K = K K` and
`G * (K K) = P`. This gives ordinary application by
`(P * x) * y = x y`. With application available,
`G (K (K K)) I = [S,J]`, so the projections recover the two remaining
generators. In particular the proof is independent of all equations
about join.

## Scope

[Flat.Range.bounds](../Hstar/Oracle/RangeRules.lean) checks every
clause for range restriction, at most four program variables,
no equation premises and at most three unary premises.
[Flat.Range.all_keys](../Hstar/Oracle/RangeGround.lean) proves
equivalence on all finite programs under the same decoder certificate.
`standard_iff` is the unconditional Scott instance.

The generation proof may go through classes outside any given finite
database. It does not imply equal discovery yield at a fixed size.
The costs include the two certificate lookups and availability of
the term `x y G`. The original presentation with ordinary substitution
remains a candidate.

```sh
lake build Hstar.Oracle.RangeGround
lake env leanchecker Hstar.Oracle.PointBasis Hstar.Oracle.RangeRules Hstar.Oracle.RangeGround
```
