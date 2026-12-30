# Computing ranks with the data guard

Thirteen Horn clauses on **one unary predicate** suffice for the
[ground arithmetic translation](ground-arithmetic.md). The program
equations and target keys stay the same. The rank table disappears.
A program computes the conjunction for the two requested ranks, and
the existing data guard validates the ranks.

The [two literal lists](iterator-clauses.md) include the equations and
the clauses. Their derivability relation is defined directly on terms.

[RankFold.polynomial](../Hstar/Oracle/RankFoldPresentation.lean) checks
the twelve-equation presentation for every based, recursive finite
polynomial shape with its canonical constructors. `RankFold.general`
uses thirteen equations for general certified orbits. Both include
translation from the [arithmetic source](source-arithmetic.md) and
truth at every assignment for every derived target. Names here are
relative to `Hstar.Observation.Completion.Reflection`.

## The clause list

The [thirteen constructors](../Hstar/Oracle/RankFoldProof.lean) of
`RankFold.Proof` use the [twelve common rules](guarded-arithmetic.md)
and the [combined closure rule](seeded-closure.md). Each predicate
argument is the same program key as before. Only the premises for
rank checking and conjunction change.

Write `[x,y]` for the pointwise pair, juxtaposition for application,
`I` for identity, `K x y = x` for constant functions and
`S f g x = f x (g x)` for substitution. Write `B f g x = f (g x)`
for composition, also denoted `f ∘ g`. A Church numeral `n` applies
its first argument `n` times to its second. Its original rank label is
`index n = n K I`. In particular `index 0 = I` and
`index (n + 1) = K (index n)`.

The following [premises](../Hstar/Oracle/RankFoldProduct.lean) use
program variables throughout. Let `p = [i,f]`, `q = [j,g]` and
`z = [k,h]` be entries with a rank label and a body. Write
`bin u f g` for the program taking an environment `e` to
`u (f e) (g e)`. The auxiliary variables `m,n` are local to each
premise.

```text
Marked i       means  Accept m  and  i = index m

Product p q z  means  Accept m  and  Accept n
                 and  i = index m  and  j = index n
                 and  k = index (higher m n)
                 and  h = bin (conjunction m n) f g
```

Comprehension uses four products through the same implication and
quantification operations as before. All these premises expand to
positive application and equality tests. In particular `Accept` is
an abbreviation.

## Why the rank premise needs no facts

A rank witness is an ordinary datum. Let `L` be the diagonal test,
`CI x p = p x` the evaluator, and `z` and `s` the seed and successor
of the [chosen orbit](formation-equations.md). For the arithmetic
fold `fold`, set `zero = K I` and `next = S B`. A fresh program
variable `x` witnesses the [two equations](../Hstar/Oracle/RankFoldReader.lean)

```text
reader   = fold (K zero) (K ∘ next) I
Accept n means  L x = CI x  and  n = reader x
```

The seed equation gives `L z = CI z` by application. If `L x = CI x`,
then the restriction of a function `f`, applied to the diagonal
argument for `x`, returns `f x`. Thus the other formation equations
give both `L (s x) = CI (s x)` and decoding of `s x` at this input.
It follows by computation that `reader z = zero` and
`reader (s x) = next (reader x)` on the generated data.
`RankFold.accept_count` gives the finite witness for every rank.

For soundness, a witness satisfying the guard denotes some member of
the orbit. We need no proof that it converts to a canonical name.
[RankFold.image](../Hstar/Oracle/RankFoldSound.lean) transports a
derivation to a model in which programs of equal denotation are
identified. There the reader returns a genuine Church numeral.
`RankFold.sound` then checks each derived sequent in the original
interpretation. Denotational equality occurs only in this model proof.

## What the iterator computes

The [finite programs](../Hstar/Oracle/RankFoldPrograms.lean) use
two-field states. A pair of consecutive numerals computes predecessor,
so iterating predecessor gives truncated subtraction and then maximum.
A pair of adjacent conjunctions advances with the two-rank recurrence
of the [alignment table](twenty-clauses.md). For each input, a pair
stores the next promotion and the accumulated promotions up to the
common rank. [RankFold.conjunction_at](../Hstar/Oracle/RankFoldIndex.lean)
proves equality with the original conjunction program using only
the `S` and `K` laws. `RankFold.numeral_injective` recovers distinct
numerals from distinct rank labels. Pairing is unchanged.

An intermediate **fifteen-clause** version replaces `Accept` by one
unary predicate `Count` with the clauses `Count zero` and
`Count n => Count (next n)`. [RankFold.ground_iff](../Hstar/Oracle/RankFoldGround.lean)
equates its derivable keys with those of the seventeen-clause version
for every valid orbit. `RankFold.replay` carries these proofs into
the thirteen-clause version. The converse in the ground quotient
remains open.

A finite search still needs the applications evaluating the reader,
the iterators and their intermediate pairs. Eliminating stored rank
facts gives no bound on the number of such applications.

```sh
lake build Hstar.Oracle.RankFoldPresentation
lake env leanchecker Hstar.Oracle.RankFoldIndex Hstar.Oracle.RankFoldGround Hstar.Oracle.RankFoldReader
lake env leanchecker Hstar.Oracle.RankFoldSound Hstar.Oracle.RankFoldPresentation
```
