# Finite elimination and shared empirical inputs

[Query](../../Hstar/Inference/PPL/Elimination.lean) represents one real
output using constants, input coordinates, ratios and factored finite
marginals. A marginal enumerates two finite indices. Its first factor
is independent of the second index by construction. The compiler uses
\[
  \sum_i\sum_j a_i b_{ij} = \sum_i a_i \left(\sum_j b_{ij}\right).
\]
Singleton axes give multiplication, and a constant unit factor gives
summation. A posterior entry can divide a weight by the sum of weights.
The result may appear in another marginal or denominator.

`Query.compile_eq` proves equality to exhaustive evaluation at all inputs,
including Lean's convention of zero for division by zero. This proves
one elimination strategy for explicitly factored scalar expressions.
It leaves tensor layout, automatic scope discovery and floating point
evaluation outside the model.

## Consistency

`Query.consistent` requires every denominator to be nonzero at the limit.
This matters even for the expression \(x/x\) as positive \(x\) tends to
zero. Approximations can have zero denominators at early sample sizes.

[Sample.consistent](../../Hstar/Inference/Empirical.lean) applies the
strong law separately to each integrable coordinate with pairwise
independent, identically distributed draws over time. Different coordinates
can be computed from the same draws. For a countable input table the
intersection of the coordinate events still has full measure.

[Sample.queries](../../Hstar/Inference/SharedSupport.lean) gives one
event on which *every* regular finite query converges to its exhaustive
value at the mean table. This is pointwise convergence for each fixed
query. A sequence of increasingly deep queries needs a further argument.

[Sample.listener](../../Hstar/Inference/SharedSupport.lean) supplies that
argument for [positive RSA at rationality one](rsa.md). On a single
event of full measure the log odds converge for every diverging choice
of the world sample count, utterance sample count and reasoning depth.
The two sets of draws may be dependent. The expected weights must be
positive, and the likelihood matrix is fixed and positive.

## Review

```sh
lake build Hstar.Inference.SharedSupport
lake env leanchecker --fresh Hstar.Inference.SharedSupport
```
