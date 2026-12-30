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

## Totality in two equations

[Compact totality](compact-totality.md) saves more space here than
changing the guard. The two ranks are those of the hypothesis and
conclusion. The last column counts the cost of adding both compact
keys to the keys already in that row.

| Totality fact | Ranks | Expanded applications | Distinct | Extra |
| --- | --- | ---: | ---: | ---: |
| Compact | 0, 0 | 8,467 | 133 | 0 |
| Witness | 7, 7 | 49,421 | 323 | 16 |
| Direct | 6, 5 | 51,581 | 321 | 16 |
| Fold | 6, 4 | 74,905 | 342 | 16 |
| Fixed | 6, 4 | 69,333 | 302 | 16 |

A proof that uses the two conversions to recover the expanded fact
must still pay for those large keys. Savings depend on other proofs
staying in the compact representation.

## One use of comprehension

Much of the agreement condition already occurs inside the translated
comprehension goal. For each row take the body query and the whole
comprehension query as the two variables of the collection rule. Count
the two conclusion keys, then the additional subterms in the two
premise keys, then those in the supporting rank facts. Agreement uses
four conjunctions, one in each direction of implication, one to take
both directions together and one to guard the quantifier. The support
calculation includes all four alignment paths with sharing.

| Body | Guard | Goal | Premise extra | Rank extra | Total |
| --- | --- | ---: | ---: | ---: | ---: |
| Reflexivity | Witness | 479 | 27 | 17 | 523 |
| Reflexivity | Direct | 461 | 27 | 13 | 501 |
| Reflexivity | Fold | 522 | 27 | 14 | 563 |
| Reflexivity | Fixed | 483 | 27 | 14 | 524 |
| Quantified | Witness | 601 | 29 | 40 | 670 |
| Quantified | Direct | 601 | 29 | 42 | 672 |
| Quantified | Fold | 656 | 29 | 34 | 719 |
| Quantified | Fixed | 617 | 29 | 34 | 680 |

The numbers cover one rule instance. They omit the proof of its
premise and any equations used to match these keys to other facts.

## Reducing agreement rank

The [exact test](agreement-rank.md) saves five levels here, with a
smaller saving in space. The bodies are repeated negations of equality
between the two projections. Count the agreement key after substitution
by the program repacking the pair and the rank support of its rule.
The last column includes both forms and both unsubstituted keys needed
for the conversion. The surrounding goal and proof are omitted.

| Body rank | Ordinary rank | Exact test rank | Ordinary | Exact test | With conversion |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 6 | 1 | 383 | 338 | 433 |
| 1 | 7 | 2 | 414 | 365 | 470 |
| 2 | 8 | 3 | 438 | 382 | 494 |
| 4 | 10 | 5 | 476 | 416 | 532 |
| 8 | 14 | 9 | 552 | 484 | 608 |

For the predicate that a parameter applied to a datum is nonzero,
the corresponding counts are 389, 343 and 438. Requiring the
[additional strictness condition](complement-masks.md) instead gives
a rank-zero key of 135 distinct application subterms and 5,577 expanded
applications. No rank alignment is needed to form it. The distinction
between local savings and the cost of converting back to a larger
presentation applies here as it does for totality.

## Reproduction

The [script](../scripts/sequent_costs.lean) assigns an identifier to
each pair of child identifiers, with separate identifiers for the
three primitive combinators. It uses the verified output functions
for each guard. The support list is a separate accounting calculation.

```sh
lake build Hstar.Oracle.BoardZeros Hstar.Oracle.BoardTight Hstar.Oracle.ComplementTerms
lake env lean --run scripts/sequent_costs.lean
```
