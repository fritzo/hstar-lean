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

The safety and strictness pairs are now proved admissible in the concrete
observation model, using its BOT/TOP and DIV theorems. The elementary
algebraic lemmas above apply through the concrete `OrderedAlgebra` instance.

## Current finite candidate

`Pair/Enumeration.lean` defines the finite term `Term.generatedPairs`.
It adds the dissertation's `(lower,K)` and `(push,pull)` bases to the corrected
Z3 bases and closes under the three pair operations above. An identity
summand retains earlier stages of the finite enumeration. This summand does
not introduce new pairs.

`GeneratedPairs.lean` proves that the term is exactly the supremum of the
inductively generated family and that every generated pair is admissible.
It therefore lies below every upper bound of all admissible pairs. The
missing completeness statement is that every admissible pair lies below
this candidate. The proof does not assume it, and further sound generators
can be added if the current family proves insufficient.

The SEMI candidate in `Semi/Candidate.lean` closes conjugation over this
generated family. Its proved BOT/I/TOP fixed points, closure properties,
arity checks, and join preservation do not require A's missing completeness
statement. Excluding other fixed points is still open.
