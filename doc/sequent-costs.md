# Space costs of guard choices

The best guard varies with the surrounding terms. On a tree spine the
direct existential is the smallest by itself. In a context with a data
variable the two equational guards avoid rank alignment with that
existential. The fold version also shares code with arithmetic.
These are costs of finite terms before equational rewriting.

## Four interchangeable guards

[FiniteMeaning](../Hstar/Oracle/FiniteMeaning.lean) checks all four
by `Finite.guardAt_iff`. Each uses the same clauses for full
second-order arithmetic. The alphabet selects the guard at compilation
time. The fold is the default for the reference implementation.

* **Witness** uses negated universal quantification over a negated
  selector equation. The universal binder adds two levels, giving
  rank four.
* **Direct** simply negates exclusion of solutions to that equation,
  giving rank two.
* **Fold** computes the selector itself using the already available
  fold. [DiagonalGuard](../Hstar/Oracle/DiagonalGuard.lean) proves the
  resulting rank-zero equation exact.
* **Fixed** specializes the recursion to building a point probe, using
  the least fixed point combinator directly. It also has rank zero.
  [RecursiveGuard](../Hstar/Oracle/RecursiveGuard.lean) only needs the
  fixed point equation to verify each finite probe.

## Shared application counts

The figures count distinct application subterms shared between both
keys of the target binary fact. The guard row counts just its key.
The test instance is `Finite.spine .identity .k` with identity at
the leaf and the first selector as the fixed side tree.

| Goal | Witness | Direct | Fold | Fixed |
| --- | ---: | ---: | ---: | ---: |
| Guard alone | 121 | 117 | 175 | 136 |
| Reflexivity with one free datum | 227 | 207 | 220 | 181 |
| Universal closure of reflexivity | 231 | 211 | 299 | 260 |
| Addition at zero | 281 | 261 | 228 | 229 |
| Multiplication at zero | 283 | 263 | 230 | 231 |
| Induction with a free set | 411 | 400 | 456 | 417 |
| Comprehension for reflexivity | 479 | 461 | 522 | 483 |
| Comprehension with universal set quantification | 601 | 601 | 656 | 617 |

The last example uses a tautological body that mentions the set and
a datum. It exercises binding without measuring theorem difficulty.
Sharing changes the comparison. For addition at zero, the fixed guard
uses 12,190 expanded applications and the fold uses 14,976. With exact
sharing the fold wins by one application. Neither count predicts how
many distinct equivalence classes survive rewriting.

## Supporting facts

The projection rule needs rank-alignment facts. The experiment takes
two opposite projection equations, applies a chosen number of
negations to each, and projects the left conjunct from their meet.
It counts all endpoints of the [auxiliary rules](binary-reflection.md)
on the construction path. The third column counts the two goal keys.
The last counts what has to be added for those auxiliary endpoints.

| Left rank | Right rank | Goal | Extra |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 84 | 2 |
| 0 | 1 | 194 | 3 |
| 1 | 1 | 162 | 2 |
| 1 | 2 | 140 | 3 |
| 2 | 2 | 106 | 2 |
| 0 | 8 | 200 | 10 |
| 8 | 8 | 160 | 2 |
| 0 | 16 | 280 | 18 |

Rank one uses masks. Rank two can start with the cheaper product
equation instead. This is a reason to investigate rounding ranks up
to even levels in some operations. The counts cover these particular
proofs. They omit rule execution, interpretation of the program
equations, and costs of unrelated enumerated classes.

## Reproduction

The [script](../scripts/sequent_costs.lean) assigns an identifier to
each pair of child identifiers, with separate identifiers for the
three primitive combinators. It uses the verified output functions
for each guard. The support list is a separate accounting calculation.

```sh
lake build Hstar.Oracle.SequentSpelling Hstar.Oracle.GuardComparison
lake env lean --run scripts/sequent_costs.lean
```
