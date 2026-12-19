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

## Choosing inner and outer sample counts

[Budget.lean](../../Hstar/Inference/Nested/Budget.lean) studies two
levels with \(n\) outer responses and inner budget \(m\). Write \(Z\)
for the exact response to one outer draw and \(X\) for its estimate.
The target is \(E[Z]\). The following bounds should hold over the
budgets being compared.

1. All approximate responses have the same mean, variance at most \(V\)
   and pairwise covariance at most \(H/m\), where \(H\ge0\).
2. For a centered linear term \(L\), the remainder satisfies
   \(|X-Z-L|\le C E^2\) with \(E\) an inner error whose second moment is
   at most \(U/m\). The linear term may depend on the outer draw.
3. The displayed expectations and cross moments exist.

`smooth_bias` bounds absolute bias by \(B/m\) with \(B=CU\).
`outer_mse` retains the exact coefficient \((n-1)/n\) on the
covariance bound. `nested_mse` combines them, giving

\[
 \mathrm{MSE}\le V/n + H/m + B^2/m^2.
\]

Pairwise independence permits \(H=0\). With shared inner draws one
must justify a covariance estimate. Increasing only the number of
outer replicates does not reduce the \(H/m\) term.

For a ratio estimate \(u/v\) of \(x/y\), let \(r=u-(x/y)v\).
When \(v\ge a>0\) and \(y>0\), `ratio_remainder` bounds the error
after subtracting \(r/y\) by \((r^2+(v-y)^2)/(2ay)\). Conditional
unbiasedness of both estimates given the outer draw centers the linear
term under integrability. Check the evidence floor separately. Clipping
the denominator can change that centering.

### Work model and scaling

Suppose the work is \(W=nm\), as when every outer and inner pair must
be scored. `optimal_inner` proves that any positive solution \(t\) of
\[
 Vt^3=W(Ht+2B^2)
\]
globally minimizes the continuous error bound as a function of inner
budget. Check nearby feasible integer allocations with their actual
costs. A different cost model needs its own optimization.

| Regime | Inner budget | Outer budget | MSE guarantee |
| --- | --- | --- | --- |
| Zero covariance bound, positive bias and variance bounds | order \(W^{1/3}\) | order \(W^{2/3}\) | \(O(W^{-2/3})\) |
| Positive covariance and variance bounds | order \(W^{1/2}\) | order \(W^{1/2}\) | \(O(W^{-1/2})\) |

These scalings follow by substitution into the bound with fixed
constants. For example, \(V=B=1,H=0,W=500000\) gives \(m=100\)
and \(n=5000\). They are upper bounds, with no matching lower bound
asserted. They do not cover growing nesting depth or unbounded
normalization errors.

```sh
lake build Hstar.Inference.Nested.Budget
lake env leanchecker --fresh Hstar.Inference.Nested.Budget
```
