# Implementing the accepted-pair enumeration

A is still open. Commit `04c5f86` proves exact density of finite SKJ pairs
selected by a total Boolean test. The remaining work is to implement a
sound, covering quoted checker in finite SKJ.

## Checked enumeration layer

`QuotedTree.lean` gives Scott encodings of finite binary trees.
`QuotedTreeEnumeration.lean` defines one finite term `Term.quotedTrees`.
For every definable callback f, its application to this term is exactly
the completed supremum of `f (quote t)` over all finite binary trees t:

```text
Completion.embed_quotedTrees_callback
```

The proof computes finite fixed-point stages as finite lists. A callback
receives one complete quote. Joins are outside the quotes, retaining the
identity of all fields of a candidate even when the callback duplicates it.
This supplies the enumeration layer; the family-specific checker remains
unimplemented.

## Chosen next interface

`TreeProgram.lean` now supplies the small first-order tree language:
variables, leaf/node construction, case analysis, recursive calls, and
calls to separately compiled finite helpers. `TreeExpr.realizes` proves
that every finite evaluation derivation is realized by the compiled SKJ
program. An actual checker and its finite executions still need to be
constructed; arbitrary Lean definitions are not assumed to have realizers.

`QuotedTermEvaluation.lean` also supplies a finite SKJ syntax interpreter,
with `quotedEval_correct` for every finite source term. Thus a tree program
returning a checked syntax tree can be composed with that interpreter to
produce the required pair behavior.

The checker can consume quoted *certificates* rather than execute the entire
adaptive rank synthesis. Its proposed input contains:

1. Closed cut programs r,s and a finite projection chain.
2. A finite normalization certificate for the interposed program
   `r (chain (s x))`, in the one-variable context.

Decode and validate the finite certificate indices and syntactic zero tests.
Compute its normal result, mask the free x and output, and run the checked
identity comparison. On acceptance, return the finite SKJ code of the
corresponding masked pair; otherwise return BOT. A final syntax interpreter
turns the returned code into its denotation.

Soundness follows from `CutNormalization.normalize` and identity comparison.
Coverage follows because the adaptive construction supplies one accepted
finite certificate for each term in `A_eq_sSup_adaptivePairs`. Rank metadata
is needed for that coverage proof, but need not be checked at runtime:
admission of each actual masked pair is checked directly.

The remaining checker, its compilation, and both soundness and coverage
proofs must actually be implemented before claiming `ADefinable`. A
computable host function or the generic quoted-tree enumerator alone does
not discharge that obligation.
