# Comprehension from a local property of joins

Every predicate on completed programs has an upper bound which
agrees with it at every point exposed by a simple test. The join
of the satisfying programs works. The [arithmetic compiler](../Hstar/Oracle/EnvelopePrinciple.lean)
can use just this property of the bound in place of comprehension.
The [two-variable presentation](two-variables.md) uses eleven
unary clauses in total.

## The property

Let `Q` be any predicate on programs. We say two arguments `a,b`
expose a point `x` relative to `Q` when

```text
x a b = K
for every y satisfying Q and every f,   y a b (f y) (f x) = f x.
```

Here `K u v = u`. If `x` is in the set, both choices at that point
are the same. Away from `x`, the test has to pass the observation
of `x` even though the other branch offers the observation of `y`.

Write `≤` for observation order. Ask for a single program `p` with
these two properties, for all `x`.

```text
Q x                                      ⇒ x ≤ p
x ≤ p,  a and b expose x relative to Q   ⇒ Q x
```

There is no carrier, enumerator, global comparison program or data
certificate in the principle. It does not require `p` to be least.
It says nothing about how to compute `p` from `Q`.

## Why a join works

[Envelope.names](../Hstar/Oracle/Envelope.lean) uses the join of
the programs satisfying `Q`. Suppose `x` fails `Q` and `a,b` expose
`x`. Let `y` satisfy `Q`.

* If `y ≤ x`, strict inequality gives an observation `f` returning
  `BOT` on `y` and `TOP` on `x`, the least and greatest programs.
  Then `y a b BOT TOP = TOP`. But `y a b ≤ K`, a contradiction.
* Hence `y` is not below `x`. An observation in the opposite
  direction forces `y a b TOP BOT = BOT`.

Application preserves arbitrary joins in function position, so
`p a b TOP BOT = BOT`. Yet `x a b TOP BOT = TOP`. This witnesses
the desired failure of `x ≤ p`, including for the empty join.

## How a proof uses the principle

Given data condition `D` and a query `q`, apply the principle to
`Q x = D x ∧ q x`. The forward implication gives an upper bound.
For the converse at any datum `x`, choose the two arguments of
the [Scott switch](switch-equation.md) at `x`. Its diagonal law gives
`x a b = K`. Simultaneous induction on the two data gives the
observation equation against every `y` in `Q`.
[Hull.selector and Hull.agreement](../Hstar/Oracle/EnvelopeScott.lean)
check these proofs using just sequent logic, ordinary conversions
and comparison of the two recursive callbacks.
[Hull.collect](../Hstar/Oracle/EnvelopeLogic.lean) obtains the same
name on all data, keeping all free parameters in scope.

This shifts the choice of domain to the query. A single instance
can describe a set with isolated and nonisolated points together.
On nonisolated points it may give only an upper bound. The tradeoff
is a nested quantifier in the proof key.

```sh
lake build Hstar.Oracle.Envelope Hstar.Oracle.EnvelopePrinciple
lake env leanchecker Hstar.Oracle.Envelope Hstar.Oracle.EnvelopePrinciple
```

## The literal variant

[LocalJoin.source_of_algebra](../Hstar/Oracle/LocalJoinBasis.lean)
gives the [full arithmetic lower bound](source-arithmetic.md).
In the [thirteen-clause presentation](thirteen-clauses.md), change
only the existence rule. Its single input is still `ok q`.
Let `N(q,p)` say that `p` has the two properties above for the
predicate represented by `q`. The output sequent says that rejection
of all names `p` satisfying `N(q,p)` implies false.

The [literal program](../Hstar/Oracle/LocalJoinClauses.lean) combines
the arguments `a,b` into one universally quantified probe. Its two
projections are available on every input, and a pair supplies any
desired `a,b`. The equation involving all observations `f` is one
equality between functions.
[LocalJoin.row_at](../Hstar/Oracle/LocalJoinMeaning.lean) checks the
exact reading. [LocalJoin.Feedback.short_arithmetic](../Hstar/Oracle/LocalJoinFeedback.lean)
proves translation and truth for ground deductions, including
feedback to the equality theory.

```sh
lake build Hstar.Oracle.LocalJoinBasis Hstar.Oracle.LocalJoinFeedback
lake env leanchecker Hstar.Oracle.LocalJoinModel Hstar.Oracle.LocalJoinFeedback
```
