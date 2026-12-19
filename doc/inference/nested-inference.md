# Shared and independent draws

[Finite ratio identities](../../Hstar/Inference/Nested/Sharing.lean)
compare two estimators built from a finite probability law. Write
\(X,Y\) for independent draws and \(F=f(X), G=g(X)\).
Assume the denominator and its mean are nonzero.

* `ratio_bias` gives
  \(E[F/G]-E[F]/E[G]=-\mathrm{Cov}(F/G,G)/E[G]\).
* `ratio_moment_gap` gives
  \(E[(F/G)^k]-E[(F/g(Y))^k]=\mathrm{Cov}(F^k,G^{-k})\).
  Taking the first two moments determines the change in variance.

## A counterexample to uniform variance reduction

Let each of two weights be uniform on 1 and 2. Report the first weight
divided by their sum. The three couplings have mean one half.

| Coupling | Possible normalized weights | Variance |
| --- | --- | --- |
| Identical | 1/2 | 0 |
| Independent | 1/3, 1/2, 2/3 | 1/72 |
| Opposite | 1/3, 2/3 | 1/36 |

`sharing_both_directions` checks the four variance calculations for
identical and opposite functions of a shared draw and their independent
baselines. The marginal weight laws alone cannot predict the benefit
of sharing. [Consistency](exact-inference.md) is a separate question.

## Review

```sh
lake build Hstar.Inference.Nested.Sharing
lake env leanchecker --fresh Hstar.Inference.Nested.Sharing
```
