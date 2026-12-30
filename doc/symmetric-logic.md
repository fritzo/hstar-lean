# A limit on symmetric program representations of logic

Ordinary join gives a symmetric conjunction for zero tests. No
commutative binary program can do the same for general equality
tests, even with freedom to choose both the program encoding the
equality and the external interpretation of the answer.

## The obstruction

Write `BOT,TOP` for least and greatest behavior, `⊔` for join.
The [splitting law](../Hstar/TopSplit.lean) for finite programs
also holds [in the completion](../Hstar/Oracle/SymmetricAtoms.lean).

```text
f TOP TOP = f TOP BOT ⊔ f BOT TOP
```

Let `e x y` be any program encoding a comparison of `x` and `y`.
Suppose `m` is commutative on such codes. For any fixed `a` apply
splitting to `f x y = m (e a x) (e a y)`. The two terms on the
right are equal, so `f TOP TOP = f TOP BOT`.

If an external decoder reads the result as a Boolean operation on
the two equalities, take `a = TOP` and `a = BOT`. The first choice
identifies the true-true case with true-false. The second identifies
false-false with false-true. Commutativity identifies the two mixed
cases. Thus the table is constant.
[Symmetric.constant](../Hstar/Oracle/SymmetricAtoms.lean) needs no
definability or continuity hypothesis on the external decoder.

This rules out saving one projection rule by storing general conjunctions
in a commutative program operation on these codes. It leaves room for
different programs representing logically equivalent conjunctions,
and for encodings defined only on discrete data.

## Why zero tests are different

Read each input as true exactly when it is `BOT`. With an arbitrary
external decoder, [Symmetric.zero_exact](../Hstar/Oracle/SymmetricZero.lean)
classifies all tables realizable by a commutative binary program.
The output can depend only on whether **both** inputs are `BOT`.
The four possibilities are conjunction, its negation, and the two
constants. Splitting still applies, but only one of the two polarities
is available. Join realizes the bound with the ordinary zero test.

```sh
lake build Hstar.Oracle.SymmetricZero
lake env leanchecker Hstar.Oracle.SymmetricAtoms Hstar.Oracle.SymmetricZero
```
