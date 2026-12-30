# A calculus for ranked reflection

A proof in either fragment of the repository's second-order arithmetic
calculus now translates directly to a derivation about ranked programs.
The fragments differ in the evidence required by one rule, `collect`.
See [stream reflection](stream-reflection.md) for the meaning of a rank
and [modal induction](modal-induction.md) for small algebraic consequences.
[Witness reflection](witness-reflection.md) gives a countable model of the
rank hierarchy and reduces the rank overhead of collection from seven to three.

## What is proved

The translation works for open derivations, including free set parameters.
The names below are in `Hstar.Observation.Completion.Reflection`.

| Source derivation | Translation | Permission for collection | Soundness |
| --- | --- | --- | --- |
| `Power.Deriv .arithmetic` | `arithmeticProof` | `ByTable` | `Proof.sound` given admission of tables, discharged by `arithmetic_sound` |
| `Power.Deriv .full` | `fullProof` | `Unrestricted` | `full_sound` |

Both conclusions are literally the previous `lower` output, including rank
and program (`translate_eq_lower`). Thus the existing finite presentation
of a translated conclusion still applies. The new induction is over proofs.
It does not invoke the source soundness theorem or translate via another
proof system.

## Rules

The judgment `Proof L r A Γ q` certifies a query `q` in a context `Γ`.
The context is a list of flags distinguishing generated data from
arbitrary arguments. The language `L` supplies program and query operations,
`r` is a fold and `A` specifies acceptable collection certificates.
The source syntax does not occur in the judgment.

* `QueryLanguage` requires five equations for substitution into queries.
  Substitutions compose and commute with equations, implication, conjunction
  and binding. Under a binder the substitution preserves the newest field.
* `QueryCalculus` gives classical Hilbert rules, substitution of equals,
  quantifier rules, disjointness, cancellation, two fold equations,
  induction for a zero set and collection. A zero set of a program consists
  of inputs where it returns the least behavior, written `BOT`.
  Instantiation at a data slot requires a formation derivation.
* `QueryTranslation` proves `Language.compile` abstractly. The source
  operations of addition and multiplication are instances of folds.
  `QueryAction` and `RankedLanguage` implement the equations by equality
  of programs, including on inputs outside the intended environment.
* `RankedSound` proves soundness in the completion given a seed, constructor
  and decoder satisfying the two `Splits` equations, a matching environment
  and admission of the permitted collections. The decoder distinguishes
  the seed and recovers the argument of the constructor.

## The cost of existence

One collection query asserts existence of a single program naming the
whole predicate on the generated carrier. In `collect_at` the witness is
chosen after fixing the environment and before varying the datum.
`collect_rank` gives an overhead of seven levels for this particular
expansion. That count is neither a lower bound nor a measure of the number
of equivalence classes needed for a proof.

A full permission requires no evidence. In the completion `admits_all`
uses the existence of a zero-set name for every subset of the generated
carrier. For arithmetic, `Language.tabulate` constructs finite certificates
using tests, comparison, the empty relation, polarity reversal, conjunction,
refutation of an implication and scanning one generated coordinate.
No scan over all programs is permitted in these certificates.

There is a subtle trap in weakening this assumption. In the whole completion
even existence of complements of principal lower sets restricted to a
carrier forces the carrier to be an antichain with isolated points.
Arbitrary completed joins then give names for every subset
(`Completion.principalComplements_iff`, `Completion.complements_iff`).
Yet no one program computes complements even on a singleton
(`Completion.no_uniform_complement`), by monotonicity in its program input.

## Scope and review

The original target allows arbitrary completed indices. A second
[finite presentation](formal-reflection.md) now uses a generated
congruence on combinator terms with executable conversion certificates.
It transports proofs back to this target. The complete derivation is
checked by Lean. Neither a converse interpretation nor a calibration of
the exact consistency strength of the two permission policies follows
from these translations.

```sh
lake build Hstar.Oracle.ComplementExistence Hstar.Oracle.RankedSound
lake env leanchecker Hstar.Oracle.RankedSound
lake test
```

## Arithmetic needs only unary complementation for its witnesses

`relative_tables_iff` characterizes the table rule in smaller collections.
Fix a collection of completed programs containing the embedded finite
behaviors, closed under application, and containing the seed, constructor
and decoder. Require the two case equations. The following conditions are
equivalent.

1. Every certified table at every matching parameter environment in the
   collection has a zero-set name in the collection.
2. For each program in the collection, another program there complements
   its zero set on the generated data.

The reverse test is the negation of one membership with a free set
parameter. In the forward construction `Table.realize` threads a whole
tuple of varying data through the same table. A fold constructs the
equality selector. Joining two tests intersects their zero sets.
`scan_at` implements universal quantification by a callback on the orbit.
Polarity reversal uses one complement for the entire tuple relation.
Choosing a separate program for each value of an outer variable would
lose that uniformity.

`unary_tables` removes the assumption of complementation at each arity.
Fold into Scott numerals, use the existing finite pairing and projection
programs, and fold back. Only the round trip on valid inputs matters.
This numerical coding belongs to the reduction in the model proof.
It introduces no pairing arithmetic into the target proof rules.
If finite products are cheap to keep directly, `ByTable.witness` avoids
the reduction entirely.

`arithmetic_witness` specializes the result to every translated arithmetic
predicate with parameters. `arithmetic_sound` checks the corresponding
proof system in the full completion. The relative result concerns witnesses
for the indicated inputs. Arbitrary program instantiation in the unmodified
proof system still ranges over the completion.

```sh
lake build Hstar.Oracle.RelativeCollection
lake env leanchecker Hstar.Oracle.RelativeCollection
```
