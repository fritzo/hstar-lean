# A direct alternative for forward chaining

Sixteen logical clauses suffice for full second-order arithmetic with
ordinary substitution, separate equality substitution and a unary
formation table. This is a **replacement** for the twelve reference
clauses. It can be tested independently. The two systems share the
same [arithmetic translation](source-arithmetic.md), program equations
and, by default, reflection of unconditional equality.

## Specification

Use the [working notation](working-logic.md). Application associates
left, `x[y]` means composition and `x & y` pairs their outputs at
each input. The unary relation `Proof` consumes the entire program
key, `p ⊢ q` means `Proof(p & q)` and `Form` records that a
proposition is well formed. Let `h,t` be the two projections,
`L = h[h]`, `D = t[h]`, `keep x = x & t`, and `pack = h & t`.
The equality atom is `eq(x,y) = K[x & y]`, where `K x` is constant.
Let `F = eq(K BOT,K TOP)` for the two extremes `BOT,TOP`.
Use `R` for rejection of every witness, `N p = R (p[t])` for
negation, `I` for identity and `Y` for least fixed point.

```text
 1   Proof z                       ⇒ Proof(z[x])
 2                                 ⇒ Form eq(x,y)
 3   Form p                        ⇒ p ⊢ p
 4   p ⊢ p                         ⇒ Form p

 5   Proof z, t[z] ⊢ u             ⇒ h[z] ⊢ u
 6   Proof z, h[z] ⊢ u             ⇒ h[z] ⊢ t[z] & u
 7   Form p, Form q                ⇒ p & q ⊢ p
 8   Form p, Form q                ⇒ p & q ⊢ q
 9   p[t] & q[pack] ⊢ F            ⇒ p ⊢ R q
10   Form q                        ⇒ (R q)[t] & q[pack] ⊢ F
11   Form p                        ⇒ N (N p) ⊢ p
12                                 ⇒ R F ⊢ eq(I,I)
13   Form p                        ⇒ eq(L,D) & p[keep D] ⊢ p[keep L]
14   A ⊢ A[b]                      ⇒ p ⊢ eq((Y b)[L], (Y b)[D])
15   Form q                        ⇒ request q ⊢ F
16                                 ⇒ separation
```

In row 14, use pointwise application `x·y` and define
`A = R (p[h] & N eq(t·L[h],t·D[h]))`. The exact fixed point
pattern is in [TripleClauses](../Hstar/Oracle/TripleClauses.lean).
Row 15 uses [annihilator comprehension](annihilators.md), with the
exact [request](../Hstar/Oracle/AnnihilatorClauses.lean). Row 16
is the [closed separation sequent](orthogonality.md). The common
equality reflection row takes `eq(K BOT,K BOT) ⊢ eq(x,y)` to
the ordinary equation `x = y`. It is counted with the background.

The table uses the direct projection convention, parameter `false`.
With `true`, replace only the first premise of rows 5 and 6 by
`h[z] ⊢ t[z]`. Rows 1 and 2 rely on ranging over existing expressions
with a variable missing from the premises. The compact reference
retains a range-restricted option.

## Changing the two longest variable patterns

`Direct.plain` uses the table literally. `Direct.small false`
replaces rows 14 and 15 with the following [named keys](named-keys.md).

    Proof(Invariant p b)  ⇒ Proof(Conclusion p b)
    Form q                ⇒ Proof(Request q)

`Direct.small true` uses the reverse argument order for both induction
keys. Theorems `Direct.namedRequest` and `Direct.namedStep` check the
actual emitted keys. Retain the closed constant definitions in either
case. Do not also enable the expanded versions in the first comparison.

## Proof and scope

[WorkDirectRead](../Hstar/Oracle/WorkDirectRead.lean) recovers ordinary
formation pairs on demand. [WorkDirectTransfer](../Hstar/Oracle/WorkDirectTransfer.lean)
recovers transitivity and conjunction by choosing an actual pair for
the first proof key. Rule 1 subsumes every instance of the earlier
generated action. The two clauses that relied on a single generator
disappear entirely. All inputs of the previous fourteen-rule arithmetic
proof are now available.

`Direct.arithmetic` gives translation and intended-model soundness
in every certified extension. For the lower bound alone, even
equality reflection can be left out. `Direct.positiveSource`
uses the sixteen clauses with just the background equations.
[WorkAlgebra](../Hstar/Oracle/WorkAlgebra.lean) transfers this result
to **any** combinatory algebra passing the [background audit](background-laws.md)
for computation. `Realize.direct` assumes the endpoint, exchange,
rearrangement and left identity laws there, and the sixteen clauses
under the chosen readings of the unary predicates. It does not assume
an observation order, the meaning of a formula, or that proving an
equation forces equality in the algebra. Keep the equality export
when looking for new program equations.

`Realize.replay` separately checks signed deduction under arbitrary
interpretations satisfying all selected rules. The proof uses an unbounded finite
deduction for each source theorem. Materializing all nodes of such a
deduction in a particular finite database is a separate issue.

```sh
lake build Hstar.Oracle.WorkAlgebra Hstar.Oracle.WorkDirectTransfer Hstar.Oracle.WorkDirectPlans
lake env leanchecker Hstar.Oracle.WorkDirectRead Hstar.Oracle.WorkDirectTransfer
```
