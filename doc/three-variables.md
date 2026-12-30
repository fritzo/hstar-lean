# Fourteen clauses with at most three variables

[Flat.Pairs.Feedback.short_arithmetic](../Hstar/Oracle/TripleFeedback.lean)
translates [full second-order arithmetic](source-arithmetic.md) to a
finite Horn theory on ordinary programs. A proof of a translated
statement implies truth under every assignment. The
[fourteen unary clauses](../Hstar/Oracle/TripleClauses.lean) have at most
three variables, all in premises, and at most two inputs. There are no
ranks, datatype constants or arithmetic operations in the rules.

## Two changes

Take the [one-variable comprehension presentation](uniform-rules.md)
with its background equations and optional equality export. Keep
comprehension exactly as it is. Two other rules previously took four
variables each.

**Substitution** works on a single program. Write `Proof(z)` here for the
one unary predicate. The abbreviation `p ⊢ q` means `Proof(p & q)`, where
`&` pairs outputs at the same input. Let `T` be rejection of false,
`eq(x,y)` equality of outputs, `G` the [generator](../Hstar/Oracle/PointBasis.lean)
and `z[w]` composition of `z` with `w`.

```text
Proof(z),  T ⊢ eq(x,x) & eq(y,y)   ⇒   Proof(z[x y G])
```

The conclusion still describes a sequent since composition distributes
over pairing of outputs. [Pairs.seeds](../Hstar/Oracle/TripleReplay.lean)
recovers unrestricted substitution. [Pairs.pull_sound](../Hstar/Oracle/TripleModel.lean)
checks it for every true unary fact in the completion.

**Induction** uses just two variables. Write `L,D` for the two
projections of the first component of the input and `Y b` for the
least fixed point of `b`. Form the program `A` expressing

```text
A(t) = for every x, p(x) implies t (L x) = t (D x).
```

Then use this instance of [fixed point induction](fixed-point-induction.md).

```text
A ⊢ A[b]   ⇒   p ⊢ eq((Y b)[L], (Y b)[D])
```

The predicate `p` can still restrict attention to any family of pairs
with additional parameters. In the arithmetic proof the paired inputs
are two callbacks. [FixRespect.compare_pair](../Hstar/Oracle/FixRespectCompare.lean)
compares them by following the recursive call. This suffices both
for [certifying the carrier](../Hstar/Oracle/PairInduction.lean)
and for ordinary induction. We have no general equivalence with the
four-variable induction rule.

## Scope of the count

Two computation rules, [six closed equations](short-basis.md) and
[one export rule](mixed-equality.md) bring the total to twenty-three.
There is also ordinary equality congruence. The bound on variables is
a syntactic fact. A rule on a single variable can still require large
intermediate programs. Each sequent uses one program as its key.

```sh
lake build Hstar.Oracle.TripleFeedback
lake env leanchecker Hstar.Oracle.TripleReplay Hstar.Oracle.TripleFeedback
```
