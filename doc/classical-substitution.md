# Ten logical clauses by classical substitution

The same ten logical clauses work with four choices of existence law.
[Leibniz.lengths](../Hstar/Oracle/ClassicalLists.lean) checks the standalone
counts and the accompanying theorems check the full arithmetic translation
and truth of translated consequences.

| Existence law | Additional unary clauses including logic and induction | Standalone count with equality export |
| --- | ---: | ---: |
| [Carrier equations](carrier-equations.md) | 12 | 21 |
| [Local joins](local-joins.md) | 12 | 21 |
| [Double orthogonality](orthogonality.md) with separation | 13 | 22 |
| [Annihilators](annihilators.md) with separation | 13 | 22 |

## Change two rows to one

Use the notation of [the thirteen clauses](thirteen-clauses.md).
Delete double negation elimination and ordinary equality substitution.
Use one principle of substitution by contradiction instead.

```text
ok p   ⇒   eq(L,D) & N N (p[keep D]) ⊢ p[keep L]
```

Here `L,D` read the two values being compared, `keep` replaces them
with one value, and `N` negates a query. Take a predicate ignoring
that value and compare two identical arguments. Reflexivity gives
double negation elimination. Conversely, the rejection rules already
give double negation introduction. Apply this to the input predicate
to recover ordinary equality substitution. [ClassicalTransport](../Hstar/Oracle/ClassicalTransport.lean)
checks both deductions.

## What stays fixed

[Leibniz.equivalence](../Hstar/Oracle/ClassicalLogic.lean) shows
the same unary predicates on the program quotient are closed under
the old and new logic. [Mixed.replace_core](../Hstar/Oracle/ClassicalExchange.lean)
transfers such equivalences to finite deductions when the unary rules
have no equation premises and the same background equations are
available. [Leibniz.change_logic](../Hstar/Oracle/ClassicalSwap.lean)
permits arbitrary further equality and unary rules on both sides.
This gives a controlled comparison. The combined rule may require
larger intermediate terms. Only unbounded proof existence is invariant.

```sh
lake build Hstar.Oracle.ClassicalLists
lake env leanchecker Hstar.Oracle.ClassicalLogic Hstar.Oracle.ClassicalLists
```
