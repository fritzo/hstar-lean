# Candidate audit

## Copy/join orientation

The candidate in `../hstar-z3/hstar/theory.py::simple_definition` contains

```text
copy = λf x. f x x
joinArgs = λf x y. f (x ⊔ y)
pair(joinArgs, copy)
```

The target requires the first component composed after the second to lie
below identity. However,

```text
(joinArgs ∘ copy) K BOT TOP = TOP
I K BOT TOP = BOT.
```

The correct orientation is `(copy, joinArgs)`:

```text
(copy ∘ joinArgs) f x = f (x ⊔ x) = f x.
```

Both statements are proved in `Hstar/CandidatePairs.lean`, under explicit
ordered extensional combinatory-algebra hypotheses. Nontriviality and bounded
order are needed only to refute the incorrect orientation. The sibling Z3
repository has not been modified.

## Verified elementary operations

Write `Admissible r s` for `r ∘ s ≤ I`. Lean verifies:

- `(I,I)` and `(C,C)` are admissible.
- `(copy,joinArgs)` is admissible.
- From `(r,s)` and `(r',s')`, obtain `(r ∘ r', s' ∘ s)`.
- From `(r,s)`, obtain `(B r, B s)` by postcomposition.
- From `(r,s)`, obtain `(CB s, CB r)` by precomposition.

The safety and strictness pairs require bottom/top and DIV properties that
are not part of the elementary interface. Likewise, recursive unfolding and
completeness need further arguments. No H* model instance is asserted by
these conditional algebraic proofs.
