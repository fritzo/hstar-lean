# Fourteen unary clauses with no chosen datatype

The [literal library](../Hstar/Oracle/UniversalGround.lean) translates
every proof of [full source arithmetic](source-arithmetic.md). It fixes
neither a numeral system nor a hierarchy of logical ranks. A proof can
use comprehension on any carrier for which it proves three equations.
Even the carrier predicate may contain quantifiers.

## The list

One unary predicate on programs suffices. Write `p ⊢ q` for this
predicate applied to the pointwise pair `p & q`, and `ok p` for
`p ⊢ p`. A sequent certifies formation of both programs as propositions
at every environment, and implication there.

Use `p[x]` for composition with `x`, `I` for identity, `h,t` for
the head and tail projections and `K a` for a constant program.
Write `eq(x,y) = K[x & y]` for equality of outputs,
`F = eq(K BOT,K TOP)` for false, where `BOT,TOP` are the least and
greatest programs. At environment `e`, rejection `R q` emits
`K (K (λx. q (pair x e)))`, denying any witness `x`.
Set `N q = R (q[t])`, `L = h[h]`, `D = t[h]` and `pack = h & t`.
The two directions of the reversible row count separately.

```text
                                ⇒ ok eq(h,t)
p ⊢ q, q ⊢ u                    ⇒ p ⊢ u
p ⊢ q                           ⇒ p[x] ⊢ q[x]
ok p, ok q                      ⇒ p & q ⊢ p
ok p, ok q                      ⇒ p & q ⊢ q
p ⊢ q, p ⊢ u                    ⇒ p ⊢ q & u
p ⊢ R q                         ⇔ p[t] & q[pack] ⊢ F
ok q                            ⇒ ok (R q)
ok q                            ⇒ N (N q) ⊢ q
                                ⇒ R F ⊢ eq(I,I)
ok p                            ⇒ eq(L,D) & p[D & t] ⊢ p[L & t]
certificate(d,c), ok q          ⇒ R (agreement(d,q)) ⊢ F
A ⊢ A[b]                        ⇒ p ⊢ eq((Y b)[u],(Y b)[v])
```

The last two rows are program abbreviations. The following spells out
their meaning. The [comprehension](../Hstar/Oracle/UniversalClauses.lean)
and [induction](../Hstar/Oracle/FlatClauses.lean) definitions give the
exact terms, including the nesting order of the pairs.

* `certificate(d,c)` is one sequent. Under `d x` and `d y` require
  `c x x = I`, `c x y BOT = BOT` and
  `(c x y)[C x] = (c x y)[C y]`, where `C x f = f x`.
  The [diagonal argument](diagonal-equations.md) isolates every point.
* At `pair w e`, `agreement(d,q)` states that for every `x` satisfying
  `d`, the comparison `C x ≤ w` agrees with `q (pair x e)`. The order
  test is equality after joining the left operand into the right.
  The conclusion asserts existence of such a name `w` for each `e`.
* At input `f`, `A` asserts `f (u x) = f (v x)` for all `x` satisfying
  `p`. The last row passes this property to the least fixed point
  `Y b` of any program `b` preserving it.
  See [fixed point induction](fixed-point-induction.md).

## What the proof buys

[Flat.Universal.closed_iff](../Hstar/Oracle/UniversalRead.lean)
checks these rules on the finite program quotient.
[Flat.Universal.recover](../Hstar/Oracle/UniversalPack.lean) derives
the Scott instance, including its certificate before using comprehension.
This is where the datatype enters. The [model](../Hstar/Oracle/UniversalModel.lean)
works for arbitrary formed guards and completed names.

`Flat.Universal.arithmetic` proves both proof translation and truth
under all assignments for every derivable translated formula. The
eight background equations comprise the computation rules for
substitution and constants plus [six closed equations](loop-arithmetic.md),
with equality congruence. Their availability from a particular
external theory is a separate question.

There are at most four variables and two unary inputs per clause.
Only substitution adds a variable absent from the premises.
Whether a finite saturated database contains the intermediate
programs remains open.

```sh
lake build Hstar.Oracle.UniversalGround
lake env leanchecker Hstar.Oracle.UniversalRead Hstar.Oracle.UniversalGround
```

## A range-restricted alternative

[Flat.Universal.Bound.all_keys](../Hstar/Oracle/BoundUniversalGround.lean)
preserves derivability of every finite ground key. Use the
[generator](range-restricted.md) `x * y = x y G`, with the same fixed
program `G`. Replace the substitution row by

```text
p ⊢ q, R F ⊢ eq(x,x) & eq(y,y)   ⇒   p[x * y] ⊢ q[x * y]
```

Pairing produces the second premise from the two separate certificates.
Starting at identity, this again generates all programs. The
[syntactic check](../Hstar/Oracle/BoundUniversal.lean) gives a maximum of
two unary inputs, no equations in the premises and no fresh variable
in any conclusion. Packing may increase the cost of finding the premise.
In particular range restriction does not make the two lookups dependent.
