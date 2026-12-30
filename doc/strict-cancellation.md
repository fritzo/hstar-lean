# One nonzero test suffices alongside positive cancellation

Full second-order arithmetic still translates if we replace separation
by two closed proof facts. Of the two, only the nonzero test needs to
distinguish ordinary logic from the [two-input model](native-boundary.md).
The original twelve clauses remain a useful reference. This alternative
isolates a small rule that can do real work in a foundation.

## Statements

All variables below stand for arbitrary completed programs. Let `BOT`
and `TOP` denote the least and greatest programs, `I` the identity,
`K c` the constant returning `c`, and `DIV` the test for nonzero input.
Use the [working notation](working-logic.md) for sequents.
The first fact is a single closed sequent.

    N eq(I,K BOT)  ⊢  eq(DIV,K TOP)

By substitution this works for any input expression. The second fact
uses projections of a nested pair for an observer `t` and values `x,y`.
Write `look(t,x)` for the program sending a callback `f` to `t (f x)`.
In pointwise notation the cancellation law is

    look(t,x) = look(t,y), t BOT = BOT, DIV (t TOP) = TOP  imply  x = y.

The three hypotheses are a conjunction *inside* the sequent. The actual
ground key in [WorkCancelFacts](../Hstar/Oracle/WorkCancelFacts.lean)
works on arbitrary inputs by taking their projections. Distinct values
admit a callback giving opposite extremes. Applying the observer would
then contradict one of its two endpoint conditions.

## Why this works

In the arithmetic proof the observer is already strict. When two
observations agree but the data differ, suppose the observer returns a
nonzero result at the greatest input. Substitute that result into the
first sequent. The resulting third guard permits cancellation, contradicting
the difference. This recovers the vanishing of the observer at the greatest
input. The rest of the argument uses the original annihilator comprehension
and fixed point induction.

`Work.Cancel.translate` proves the source lower bound and target
soundness for either projection convention in every certified extension
containing this alternative. `Work.Cancel.necessary` deletes just the first
fact and adds the eighteen comparison bridges. The translated nonzero-set
theorem then fails. No claim about independence of the second fact or
equivalence on all program goals is needed.

Both new statements are ground. The price of cancellation is a larger
constant expression. The possible gain is reuse of the small first sequent
through substitution. There is no timing claim.

```sh
lake build Hstar.Oracle.WorkCancelTransfer
lake env leanchecker Hstar.Oracle.WorkCancelProof Hstar.Oracle.WorkCancelTransfer
```
