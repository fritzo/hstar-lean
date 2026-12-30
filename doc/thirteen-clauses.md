# Thirteen unary clauses for full second-order arithmetic

[Flat.Rejection.source_of_algebra](../Hstar/Oracle/CounitBasis.lean)
translates [full second-order arithmetic](source-arithmetic.md) over
the [background laws](background-laws.md). There is one unary predicate.
Each clause uses at most three variables, all present in premises,
and at most two unary inputs. The rules contain no rank or datatype
parameters. The [finite ground version with equality feedback](../Hstar/Oracle/CounitFeedback.lean)
also proves truth of every translated formula derived.

## The complete list

Write `Proof(z)` for the predicate. It says `z` is the pointwise pair
of two formed propositions and the first implies the second at every
environment. A formed proposition has a meaning on every input.
The following definitions use application associated to the left.

* `p & q` pairs the two outputs at a common input. Write `p ⊢ q`
  for `Proof(p & q)` and `ok p` for `p ⊢ p`.
* `p[x]` is composition. `I` is identity, `K x` a constant, `h,t`
  the two projections, `pack = h & t`, `L = h[h]`, `D = t[h]`
  and `keep x = x & t`.
* `eq(x,y) = K[x & y]` means equality of outputs. Let `BOT,TOP`
  be the least and greatest programs and `F = eq(K BOT,K TOP)`.
* `R q` rejects the body `q` on every extended environment. At `e`
  it returns `K (K (λx. q (pair x e)))`. Set `N q = R (q[t])`
  and `T = R F`. The [decoding rules](flat-logic.md) explain why these
  three shapes are unambiguous.

```text
                                      ⇒ ok eq(h,t)
p ⊢ q, q ⊢ u                          ⇒ p ⊢ u
Proof(z), T ⊢ eq(x,x) & eq(y,y)       ⇒ Proof(z[x y G])
ok p, ok q                            ⇒ p & q ⊢ p
ok p, ok q                            ⇒ p & q ⊢ q
p ⊢ q, p ⊢ u                          ⇒ p ⊢ q & u
p[t] & q[pack] ⊢ F                    ⇒ p ⊢ R q
ok q                                  ⇒ (R q)[t] & q[pack] ⊢ F
ok q                                  ⇒ N (N q) ⊢ q
                                      ⇒ T ⊢ eq(I,I)
ok p                                  ⇒ eq(L,D) & p[keep D] ⊢ p[keep L]
ok q                                  ⇒ request q ⊢ F
A ⊢ A[b]                              ⇒ p ⊢ eq((Y b)[L], (Y b)[D])
```

The [literal list](../Hstar/Oracle/CounitClauses.lean) uses only
finite programs. The generator `G` and the last two rows stand for
the following operations.

* The [substitution rule](three-variables.md) uses the closed
  [generator](../Hstar/Oracle/PointBasis.lean) `G`. Every program
  is built up to provable equality from identity by `x y G`.
* The [request](parametric-comprehension.md) denies that some
  program names exactly the elements satisfying `q` on the carrier
  specified by the first two entries of the environment.
  [Two equations](carrier-equations.md) define the carrier.
  Membership in the named set is ordinary order.
* `A` depends on `p`. Applied to `f` it asserts that for every `x`
  satisfying `p`, `f (L x) = f (D x)`. The
  [induction rule](three-variables.md) passes this property to
  the least fixed point `Y b` when `b` preserves it.

## Where the saving comes from

The eighth row states that a rejection contradicts a witness. Apply
the seventh row immediately to obtain `R q ⊢ R q`. This recovers
formation. Given formed `p,q` and `p ⊢ R q`, substitute `t`, carry the
witness along and use the same contradiction. This recovers elimination.
[Rejection.adjunction](../Hstar/Oracle/RejectionAdjunction.lean)
checks the argument. The [compiler](../Hstar/Oracle/FlatRules.lean)
only invokes this law for formed formulas. The earlier
[fourteen clauses](three-variables.md) permit elimination on arbitrary
sequent inputs and may still be useful in search.

## Proof boundary

The [literal replay](../Hstar/Oracle/CounitReplay.lean) and
[ground proof translation](../Hstar/Oracle/CounitGround.lean) have no
size bound. For a standalone list add ordinary congruence, two
computation rules and [six closed equations](short-basis.md).
One [optional clause](mixed-equality.md) exports unconditional equalities,
bringing the total to twenty-two. `Rejection.Feedback.short_arithmetic`
checks the lower bound and truth under every assignment even with this
feedback. The [model](../Hstar/Oracle/CounitModel.lean) checks all
thirteen clauses on programs in the completion. No finite saturation
cost or minimality result is claimed.

```sh
lake build Hstar.Oracle.CounitBasis Hstar.Oracle.CounitFeedback
lake env leanchecker Hstar.Oracle.CounitBasis Hstar.Oracle.CounitFeedback
```
