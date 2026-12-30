# Recognizing data by three program equations

A certificate for an arbitrary carrier gives full comprehension. For the
Scott carrier the certificate itself has a proof from logic and fixed
point induction on the program quotient. Thus this argument can start
without a datatype-specific existence assumption.

## The test

The certificate compares two inputs by how programs observe them.
Let `D` be any carrier of completed values, `I` identity, `BOT` the
least program, and `C x f = f x` the operation of boxing an input.
Write `∘` for composition. For all `x,y` in `D`, require three
equations of a single program `t`.

```text
t x x              = I
t x y BOT          = BOT
(t x y) ∘ (C x)    = (t x y) ∘ (C y)
```

[Diagonal.Certified.off](../Hstar/Oracle/DiagonalTest.lean) proves
`t x y = BOT` whenever the inputs differ. Some observation then returns
the greatest value on one input and the least on the other. The third
equation forces `t x y` to identify these extremes. Strictness and
monotonicity finish the proof.

Each point is thus isolated from all the others.
[Boxed membership](../Hstar/Oracle/UpperBoxes.lean) is the comparison
`C x ≤ p`. For any subset, take `p` to be the supremum of its boxes.
To exclude a point outside the subset, apply both sides to its
isolating observation. This uses preservation of joins in the function
position of application.

## The bootstrap problem

One must prove the equations before using comprehension.
[Callback.square](../Hstar/Oracle/DiagonalGrid.lean) gives a rule
for simultaneous induction on two inputs. Suppose `z` is the seed,
`s` the step, and programs `f,g` agree on the corner `(z,z)` and
the two axes `(z,s y)` and `(s x,z)`. Suppose also that

```text
f (s x) (s y) = k (f x y)
g (s x) (s y) = k (g x y)
```

for a common postprocessor `k`. Then they agree on every pair of
data. To use just equational induction, encode the whole row at
`x` by the [callback stream](loop-streams.md) applied to
`f x` or `g x`. Equality of two streams yields equality at any
datum. Conversely a seed and row step give equality of the streams.
Inducting on equality of these two programs proves the result.

## The Scott instance

A [recursive comparator](../Hstar/Oracle/DiagonalTerms.lean)
returns identity at two seeds, the least value at unlike constructors,
and compares the predecessors in the remaining case. The diagonal
equation takes unary induction. Strictness uses simultaneous induction
with identity as postprocessor. The observation equation uses
[postcomposition](../Hstar/Oracle/DiagonalStep.lean) by the operation
sending a test `p` to `p ∘ s`. The proof makes no case split on
an arbitrary completed value being a constructor.

[Flat.General.checks](../Hstar/Oracle/DiagonalPrinciple.lean) combines
the three [syntactic proofs](../Hstar/Oracle/DiagonalProof.lean).
Its hypotheses are just the twelve logical clauses and the unranked
[fixed point rule](fixed-point-induction.md) on the Scott program
quotient. The theorem `instanceOf` specializes the carrier-independent
rule to give the [full source compiler](flat-clauses.md) with boxed
membership.

```sh
lake build Hstar.Oracle.DiagonalTest Hstar.Oracle.DiagonalPrinciple
lake env leanchecker Hstar.Oracle.DiagonalGrid Hstar.Oracle.DiagonalPrinciple
```
