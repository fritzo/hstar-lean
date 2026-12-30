# A complete search for single composition premises

Two pairs of finite programs refute every invalid candidate in an
infinite family of induction rules. The valid cases have short
[derivations](../Hstar/Oracle/WordFixSound.lean) in the completed
observation model. All words, including words with repeated variables
and the empty word, are covered.

## The family

The question is when one equality or inequality of compositions
forces a recursive result to lie in the image of a projection.
Let `P` be a strict projection, meaning `P BOT = BOT` and
`P (P x) = P x` for all `x`, where `BOT` is the least behavior.
Let `U` be any program and `Y U` its least fixed point. A word
denotes composition, with the leftmost letter applied last. The empty
word is identity `I`. The target is always

```text
P (Y U) = Y U
```

The [decision procedures](../Hstar/Oracle/WordFixComplete.lean)
`Word.exact` and `Word.exact_le` are relative to
`Hstar.Observation.Completion.WordFix`. They work as follows.

* For an **equation**, exactly one empty word suffices. Two nonempty
  words must start with different letters. Call them `P a` and `U b`.
  The equation suffices exactly when `a` contains no `U`, or every
  `U` in `b` precedes every `P` in `b`.
* For an **inequality** `l ≤ r` in observation order, the left word
  must start with `U` and the right must contain no `U`. These cases
  all force `U BOT = BOT`. Hence every single inequality in the
  family that suffices also trivializes the least fixed point.

This leaves open mixtures of several premises, extra variables,
other operations, special classes of steps and one-sided conclusions.

## A short rule worth trying

The equation `P U P = U P` is particularly convenient. In ordinary
application notation, with `∘` denoting composition, we get two Horn
conclusions from the same premise.

```text
P BOT = BOT, P ∘ U ∘ P = U ∘ P   => P (Y U) = Y U
P BOT = BOT, P ∘ U ∘ P = U ∘ P   => Y (U ∘ P) = Y U
```

Here even idempotence of `P` can be dropped. The first claim follows
by induction on the finite iterates. The second compares fixed points
in both directions. Set `P r = r ∘ s` for any program `s` to
obtain a single equation implying `(Y U) ∘ s = Y U`. Strictness
is then automatic. See [precompose](../Hstar/Oracle/WordFixInsert.lean).
[Induction by absorption](positive-restrictions.md) offers a different
sufficient condition at the cost of a unary premise on `U`.

Longer words can witness periodic invariants. For example,
`P U U P = U U P` only needs the invariant back every second step.
In general for an ordered tail `b`, the word `U b` advances any
`P`-fixed approximation by a positive number of iterations. Its result
is fixed by `P` since it lies in the image of `P`. These arbitrarily
late fixed approximations suffice by directed continuity.
[Word.cofinal](../Hstar/Oracle/WordFix.lean) checks this argument.

## Why two counterexamples suffice

Both counterexamples use precomposition by an idempotent program and
have **the same least fixed point** `I`. Thus even specializing to
precomposition leaves the classification unchanged. In the table
`TOP` is greatest behavior and `⊔` denotes join.

| Model | `P x` | `U x` | `P (Y U)` |
| --- | --- | --- | --- |
| Lower | `x ∘ BOT` | `I ⊔ (x ∘ BOT)` | `BOT` |
| Upper | `x ∘ TOP` | `I ⊔ x` | `TOP` |

In the lower model every nonempty word reduces to its first letter.
In the upper model every word is extensive, and any word containing
a `P` to the left of a `U` returns the greatest behavior everywhere.
These two observations cover all rejected premises. The
[model equations](../Hstar/Oracle/WordFixModels.lean) and
[word evaluation proofs](../Hstar/Oracle/WordFixEvaluate.lean)
hold on every completed input.

```sh
lake build Hstar.Oracle.WordFixComplete Hstar.Oracle.WordFixInsert
lake env leanchecker Hstar.Oracle.WordFixComplete Hstar.Oracle.WordFixInsert
```
