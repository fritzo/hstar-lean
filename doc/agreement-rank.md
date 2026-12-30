# Exact agreement costs one rank

Exact agreement with an arbitrary query of rank `n` needs rank
`n+1` in the worst case on every nonempty domain recognized by an
equation. The upper bound is a finite program. The lower bound holds
even with arbitrary completed programs. A [28-clause variant](../Hstar/Oracle/BoardTight.lean)
uses the new test as its sole comprehension principle and translates
full second-order arithmetic.

Lean names are relative to `Hstar.Observation.Completion.Reflection`.

## What is being minimized

The problem is checking a proposed name. Let `q` be a query, `x` a
datum, `e` an environment and `w` the proposed name. We require

```
for every datum x, w x = BOT iff q holds at the pair (x,e).
```

Here `BOT` denotes the least program and `TOP` the greatest. A rank-zero
query tests equality of the projections of its result. A rank-`n+1`
query holds when every application of its result fails at rank `n`.
The [original agreement test](binary-reflection.md) uses both directions
of implication, conjunction and guarded universal quantification.

## Two possible failures

[AgreementTests](../Hstar/Oracle/AgreementTests.lean) gives each failure
a body of rank `n`. Write `DIV` for the program fixing `BOT` and
sending all other inputs to `TOP`.

* A false negative is a datum where `DIV (w x) = TOP` and `q` holds.
  Conjoin those tests with the equation for membership in the domain.
* A false positive is a datum where `w x = BOT` and `q` fails.
  Promote `q` by one level without changing its meaning. Its failure
  now has a challenge whose response holds at rank `n`. Bundle the
  datum and this challenge into a single argument. At rank zero the
  challenge provides a separating observer for unequal results.

Exclude each failure separately and conjoin the exclusions. The result
has rank `n+1`. For a guard of arbitrary rank the answer is one above
the larger of the two input ranks. `Agreement.tight_at` proves the exact
equivalence. The same witness must occur in both halves.

## Why the last level is necessary

A query that ignores its datum suffices. Choose the rank-`n` query that
returns the environment and set the proposed witness to `TOP`. On a
nonempty domain agreement is precisely failure of the rank-`n`
judgment on that environment. A checker of rank at most `n` would
therefore negate that judgment by program substitution, contradicting
the [self-application diagonal](../Hstar/Oracle/ReflectionDiagonal.lean).
See [`Agreement.lower_bound`](../Hstar/Oracle/AgreementBounds.lean).

This result concerns a single judgment checking all witnesses. It gives
no lower bound for an inference rule, a restricted query family, a
check admitting fewer witnesses, or the number of subterms. The
[rank-zero complement](complement-masks.md) uses both a special family
and a strictness condition.

## The binary presentation

The 28 clauses use exactly the same relations and program equations as
the [27-clause calculus](binary-reflection.md). Replace its collection
rule by the same rule with the new test. Add one conversion fact from
new agreement to old. The conversion enables the existing compiler to
use a proof expecting ordinary agreement. It has no existence content.

[`Board.Tight`](../Hstar/Oracle/BoardAgreement.lean) needs one `Rise`
fact for promotion and two `Blend` facts. The first blend combines
rank zero and the query rank, shared between the two failure tests.
The second combines two exclusions at the next rank. The fixed
conjunction of equations is inlined. This particular rule uses
the fold guard even when the surrounding language uses another guard.

`Board.direct_full` checks the proof translation. `Board.direct_sound`
checks soundness for every valid split presentation. The proof uses
the semantic equivalence in both directions. Only the forward
conversion is supplied to proof search.

```sh
lake build Hstar.Oracle.BoardTight
lake env leanchecker Hstar.Oracle.BoardTight
lake test
```
