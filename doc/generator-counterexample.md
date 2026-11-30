# An admissible pair outside the generated family

The continuation pair below is a counterexample to **literal completeness**
of the current retraction–section generators. It does **not yet** refute the
conjecture that their Church-pair supremum equals A. That stronger conclusion
requires a separating observation, which we have not found.

## The pair

Use retraction-first order, and put

```text
R q = q I
S x k = k x       (S = C I).
```

Both are finite closed SK terms, and

```text
R (S x) = S x I = I x = x.
```

Thus `(R,S)` is admissible, even with exact equality `R ∘ S = I`.
`Search/StressPairs.lean::typeRaising_exact` checks this equality.

## The invariant it violates

Every retraction and every section in the current generated family preserves
binary joins:

```text
f (x ⊔ y) = f x ⊔ f y.
```

This holds for all seven seeds and is preserved by the three generation
operations: composition, B post-composition, and CB pre-composition.
The checked theorem is `GeneratedPair.preservesJoin` in `Hstar/Semi/Join.lean`.

S does not preserve binary joins. Take

```text
a = K
b = K I
d x = x x        (d = W I).
```

The two sides, applied to d, become

```text
S (a ⊔ b) d       = (a ⊔ b) (a ⊔ b) = K (a ⊔ b) ⊔ I
(S a ⊔ S b) d     = a a ⊔ b b       = K K ⊔ I.
```

They have different observations:

```text
S (a ⊔ b) d BOT BOT TOP = TOP
(S a ⊔ S b) d BOT BOT TOP = BOT.
```

The first expression can choose the cross branch `b a = I`; the second
only contains the two diagonal branches `a a` and `b b`. This is exactly
the interaction lost by assuming argument-position join preservation.

`continuation_not_preservesJoin` verifies the contradiction using this
probe. `typeRaising_not_generated` concludes

```text
¬ GeneratedPair (R,S).
```

These proofs are in `Search/StressPairs.lean` and are checked by
`lake build pairSearch`; they do not depend on bounded search results.

## What this tells us about A

A proof that every admissible pair is literally generated is impossible
with the current grammar. Any future completeness argument must either
use observation-wise coverage or change the generators/definition strategy.

The goal actually requires `⟨R,S⟩ ≤ generatedPairs`, where `generatedPairs`
is the supremum of generated Church pairs. The join-preservation invariant
alone does not refute that inequality: it is not downward closed, and
different generated pairs may cover different finite observations. Even
TOP preserves joins and bounds the non-join-preserving section S, illustrating
why an invariant of individual functions need not exclude such approximation.

The tested continuation observations do have generated witnesses. The scan
of 118,098 restricted callback templates found no bounded gap; see
[the search record](completeness-search.md). This is evidence only.

Adding `(R,S)` itself is sound and would remove this particular obstruction
to literal generation. Whether this pair is necessary for the supremum, or
whether a more systematic continuation move is useful, remains open.
