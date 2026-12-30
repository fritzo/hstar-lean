# Full arithmetic with two variables per added rule

One unary relation, eleven clauses and the [background laws](background-laws.md)
suffice to translate proofs of [full second-order arithmetic](source-arithmetic.md).
Each clause uses at most two variables and at most two premises. Every
variable occurs in a premise. No rule requires a new binary relation or
a new function of positive arity. The clauses are ordinary implications
between positive facts on programs.

## The change

Read the two ends of an implication from the proof itself. Start with
[the eleven clauses](eleven-clauses.md). Write `Proof(z)` for the unary fact,
`p ⊢ q` for `Proof(p & q)`, `&` for pairing at a common input, `h,t`
for the two projections and `f[z]` for composition. Change only rows
four and seven, transitivity and conjunction introduction.

```text
Proof(z), t[z] ⊢ u    ⇒    h[z] ⊢ u
Proof(z), h[z] ⊢ u    ⇒    h[z] ⊢ t[z] & u
```

To recover both original rules use `z = p & q`. Then `h[z] = p` and
`t[z] = q`. In the other direction the interpretation of `Proof(z)`
already says that `z` pairs two propositions pointwise. Hence its
projections give an implication. This uses a property of proofs.
An arbitrary program need not pair its projections.

A second version uses `h[z] ⊢ t[z]` as the first premise of both rows.
Now the original rules apply directly. [FoldPair.exact](../Hstar/Oracle/FoldPairTransfer.lean)
proves equivalence of the two logical cores with this change even under
arbitrary additional rules, including rules deriving equations. The
version taking `Proof(z)` directly has the stronger requirement on
the interpretation of newly added facts.

## What Lean checks

The Boolean parameter is false for the direct premise and true for
the reconstructed one. Both versions work with either of two existence
principles. The [literal lists](../Hstar/Oracle/FoldPairRules.lean)
are combined with the principles in [FoldPairTransfer](../Hstar/Oracle/FoldPairTransfer.lean).
Names are relative to `Hstar.Observation.Completion.Reflection.FoldPair`.

| Principle | Unary clauses | Membership of a datum x in a set named p | Translation over a program algebra |
| --- | ---: | --- | --- |
| [Local joins](local-joins.md) | 11 | `x ≤ p` in observation order | `local_of_algebra` |
| [Annihilators](annihilators.md) and separation | 12 | `p x = BOT` for least program `BOT` | `vanish_of_algebra` |

* `shape` checks the bounds on the added clauses. The two-variable
  limit excludes background computation, such as `S f g x = f x (g x)`.
* [localJoin_arithmetic and vanish_arithmetic](../Hstar/Oracle/FoldPairModel.lean)
  translate every source proof into a finite ground deduction and check
  that every translated consequence is true at every assignment. These
  standalone versions include the two computation rules,
  [six equations](short-basis.md), ordinary congruence and
  [one equality export](mixed-equality.md). The resulting lists
  have twenty and twenty-one clauses respectively.
* [deletion](../Hstar/Oracle/FoldPairDeletion.lean) carries the
  [countermodel](separation-deletion.md) to both two-variable variants.
  Removing separation from the annihilator theory loses the translated
  assertion that the set of nonzero numbers exists.

## What needs measurement

The first version can start with a single stored theorem and look up
the projections. The three-variable version can start with an existing
decomposition of that theorem. Which way is cheaper depends on which
compositions and pairings are present. Having at most two variables
bounds the number of assignments of classes to a row by the square of
the class count. This gives no such bound on saturation time or on the
number of useful deductions. The second version provides a control
whose unbounded consequences are known to agree with the original.

```sh
lake build Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
lake env leanchecker Hstar.Oracle.FoldPairTransfer Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
```
