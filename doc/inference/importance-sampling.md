# Importance sampling by class

Let \(x\) be a representative, \(q(x)>0\) its proposal probability,
\(p(x)\) its target mass, and \(b(x)\) its equivalence class. For a
class test \(f\), one proposal draw contributes \(p(x)f(b(x))/q(x)\).
Its expectation is the unnormalized target integral of \(f\).
Summing realized weights in each class preserves this integral estimator
for every sample and every class test, so the estimator has the same
variance before and after merging.

Replacing the weight by its mean under the proposal conditional on the
class yields the ratio of target class mass to proposal class mass.
The variance reduction is the mean squared residual from this conditional
mean. It is strict when the original tested statistic differs on two
representatives of one class with positive proposal probability. For a
single-class mass estimate, it is enough that the two importance ratios
differ in the class being estimated.
[Checked mean and variance identities](../../Hstar/Inference/QuotientImportance.lean)

For pinned materialization let \(m\) be the number of random draws and
\(P\) a set of distinct deterministically included representatives. Every
occurrence of \(x\), random or pinned, uses the weight
\(p(x)/(m q(x)+1[x \in P])\), where the indicator is one for a pin and zero
otherwise. The expected number of occurrences equals the denominator.
The balance identity applies when that denominator is nonzero wherever
the target mass is nonzero. It applies before normalization and remains
valid when deterministic and random entries collide after projection.
[Checked pinned materialization](../../Hstar/Inference/QuotientImportance.lean)

## Review

```sh
lake build Hstar.Inference.QuotientImportance
lake env leanchecker --fresh Hstar.Inference.QuotientImportance
```
