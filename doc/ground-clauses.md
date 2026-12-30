# Ground Horn clauses for arithmetic

The [seventeen clauses](../Hstar/Oracle/SeededClauseGrid.lean) give
exactly the grid and fused proof predicates on **every program key**.
The list takes two finite terms, the data observer and the predicate
normalizer. The only symbols in each [clause](../Hstar/Oracle/SeededClauseSyntax.lean)
are program variables, finite term constants, application, equality
and two unary predicates. All variable names are natural numbers.
Every assignment substitutes programs for them.

## What a proof uses

A ground proof fires a clause or changes the name of a proved program
by conversion. Firing supplies one substitution for all occurrences
in the clause. Equality premises require conversions and unary premises
require previous proofs. The conclusion is one unary fact.
`UnaryHorn.proof_iff` identifies this inductive definition with the
least predicates closed under the clauses on the program quotient
whenever conversion presents its equality.

## Reading the list

Four grid clauses supply labels and programs for the
[thirteen logical clauses](../Hstar/Oracle/SeededClauses.lean).
Each conjunction uses six fresh program variables for a grid row.
The condition on its output body disappears by substitution. The
comprehension clause thus has four grid premises and 26 variables,
two for the input and six per row. The combined comparison and
closure clause has a grid premise, a proof premise and the only
explicit equality test. Rank computations and auxiliary relations
used to justify the list do not occur in the clause language.

## Scope

In `Hstar.Observation.Completion.Reflection.Seeded.Clauses`,
`all_keys` identifies the quotient predicates for every alphabet,
without a validity hypothesis. For any [ground presentation](ground-arithmetic.md),
`ground_iff` gives both directions on finite terms using the
presentation's exact congruence. In particular `Seeded.Ground.trees`
supplies the twelve-equation instance. The theorem `source` transfers
source proofs and proves truth of derived translations under every
assignment. These theorems concern unrestricted finite proofs and
give no search bound.

```sh
lake build Hstar.Oracle.SeededClauseGround
lake env leanchecker Hstar.Oracle.SeededClauseExact Hstar.Oracle.SeededClauseGround
```
