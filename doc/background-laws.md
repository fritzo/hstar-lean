# Background laws for arithmetic over a program algebra

The same checklist works with [eleven unary clauses](two-variables.md).
[FoldPair.local_of_algebra and FoldPair.vanish_of_algebra](../Hstar/Oracle/FoldPairTransfer.lean)
give the lower bounds for the local join and annihilator theories,
using eleven and twelve added clauses respectively.

## Earlier version

[Audit.Calculation.source](../Hstar/Oracle/PositiveBounds.lean) gives
a sufficient test for a background algebra. On passing the test,
closing one unary predicate under the [fourteen clauses](three-variables.md)
already includes the translations of all theorems of
[full second-order arithmetic](source-arithmetic.md).
The test is independent of how the background equations were obtained.

## A checklist

Work in any combinatory algebra with application written by juxtaposition,
`S f g x = f x (g x)` and `K x y = x`. Use `J` for the join program.
In the following list `x,y,z` range over programs. Define the abbreviations

```text
I       = S K K
B       = S (K S) K
C       = S (B B S) (K K)
W       = C S I
d       = W I
Y       = d ∘ (C B d)
x ∘ y   = B x y
```

Composition associates to the right. Check the two ordinary calculation
rules and the four closed equations below.

```text
I ∘ x               = x
(C x y) ∘ z         = C (x ∘ z) y

B S ∘ S ∘ B S       = C B S ∘ S ∘ B S ∘ S
S ∘ B K             = K
C B K ∘ B           = B K
C B I               = I
```

[Calculation.four](../Hstar/Oracle/CompositionLaws.lean) rewrites the
last four into exactly the equations needed for
[fresh probes](short-basis.md). Finally, for two named elements
`BOT` and `TOP` check these positive conditions.

```text
Y I = BOT
J x BOT = x
J x TOP = TOP
BOT = K BOT
TOP = K TOP
x BOT = x, x TOP = TOP  ⇒  x = TOP
```

No new order predicates are required. Here are two ways of justifying
these checks in an ordered setting.

* Least fixed point induction applied to identity gives `Y I ≤ BOT`.
  Leastness of `BOT` supplies the reverse. The
  [order version](../Hstar/Oracle/AbsorptionLaws.lean) also works if
  every `x ≤ x BOT BOT` implies that `x` is one of the two bounds.
* For a deduction system with negative order information, `x TOP = TOP`
  and `BOT TOP = BOT` reflect the fact that `TOP` is not below `BOT`
  back to the fact that `x` is not below `BOT`. Now `x BOT = x`
  gives `x BOT BOT = x`. The conditional form of the two-bound rule
  suffices. [collapse_of_apart](../Hstar/Oracle/PositiveBounds.lean)
  checks the inference.

## Why named bounds suffice

The actual translation uses the finite program `(S I I) (S I I)` for
the least element. [curry_id](../Hstar/Oracle/AbsorptionLaws.lean)
identifies it with `Y I`. For the greatest element the translation
uses the Turing fixed point of `J`. Call this term `a`. Computation
alone gives `a = J a`, so `a BOT = a` and `a TOP = TOP`. The conditional
identifies it with `TOP`. This avoids assuming that every spelling of
a fixed point combinator is interchangeable.

[Algebraic.replay](../Hstar/Oracle/AlgebraicReplay.lean) interprets
finite derivations in the algebra. This applies in particular to a
quotient by proved program equations if the listed conditions hold
there. It concerns all closed substitutions, with no finite size bound.
[BackgroundModel](../Hstar/Oracle/BackgroundModel.lean) verifies the
positive hypotheses in the completion. A separate
[model of the clauses](../Hstar/Oracle/TripleModel.lean) interprets
the predicate there. The lower bound alone would also hold for a
predicate accepting every program.

```sh
lake build Hstar.Oracle.BackgroundModel
lake env leanchecker Hstar.Oracle.PositiveBounds Hstar.Oracle.BackgroundModel
```
