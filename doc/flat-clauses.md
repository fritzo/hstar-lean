# Fourteen clauses without ranks or equality premises

The [unranked presentation](../Hstar/Oracle/FlatClauses.lean) gives
a proof translation from the [full source](source-arithmetic.md) using
one unary predicate and fourteen positive Horn clauses. In the Scott
instance six closed conversions supplement the substitution and constant
computation laws and ordinary application congruence. These conversions
are separate from the reflection clauses. Their derivability from a given
external program theory remains to be checked.

## The rules

Use the [twelve logical implications](flat-logic.md) with two changes.
Write `I` for identity. In the notation of that page `h,t` are the
projections, `F` is false, and `R` rejects a body on all extended
environments. The only initial facts are closed.

```text
ok eq(h,t)
R F ⊢ eq(I,I)
```

Substitute the pointwise pair of any two programs in the first
fact to get formation of their equality. Substituting any program
in the second gives reflexivity under the true hypothesis. Every
formed context implies that hypothesis by rejection introduction.
[Replay](../Hstar/Oracle/FlatReplay.lean) checks these deductions.

The remaining clauses give [comprehension](flat-logic.md#the-mathematical-principles)
and [fixed point induction](fixed-point-induction.md).
[Flat.Raw.profiles](../Hstar/Oracle/FlatBounds.lean) counts the
variables in the listed order. Each conclusion and each premise is
one unary fact on a pointwise pair of programs.

| Clause | Variables | Premises |
| --- | ---: | ---: |
| Equality formation | 0 | 0 |
| Transitivity | 3 | 2 |
| Substitution | 3 | 1 |
| Left and right projections, each | 2 | 2 |
| Pairing | 3 | 2 |
| Rejection introduction and elimination, each | 2 | 1 |
| Rejection formation | 1 | 1 |
| Double negation elimination | 1 | 1 |
| Identity | 0 | 0 |
| Equality replacement | 1 | 1 |
| Comprehension | 1 | 1 |
| Fixed point induction | 4 | 1 |

Only substitution has a variable in the conclusion absent from the
premises. The [ranked library](fixed-point-induction.md) saves one
clause and computes ranks instead. A smaller number of variables need
not predict the cost of producing the premises or intermediate keys.

## Exact scope

The [executable target](../Hstar/Oracle/FlatTarget.lean) uses only
finite closed programs. The shape used in the proof of compilation
does not occur in any clause, side condition or target key.
[Flat.Raw.closed_iff](../Hstar/Oracle/FlatExact.lean) identifies
closure under the literal clauses with the fourteen program principles
on the finite conversion quotient. This holds for every unary predicate.

The [ground theorems](../Hstar/Oracle/FlatGround.lean) are relative to
the namespace `Hstar.Observation.Completion.Reflection.Flat.Ground`.
For each source formula with any free variables, `arithmetic` proves
both that every source derivation yields a finite ground derivation
and that every such ground derivation implies truth under every
assignment. The theorems `orbit` and `singletons` change the data
and the membership action, adding two local equations. The result is
about unrestricted finite proofs. What fits into a particular saturated
database is open.

```sh
lake build Hstar.Oracle.FlatGround Hstar.Oracle.FlatBounds
lake env leanchecker Hstar.Oracle.FlatGround Hstar.Oracle.FlatExact Hstar.Oracle.FlatBounds
```
