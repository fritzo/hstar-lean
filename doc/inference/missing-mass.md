# Stopping support exploration

Let \(w\) be a nonnegative summable unnormalized target on a discrete
space, \(S\) a finite cache with retained weight \(Z_S>0\), and \(R\) the
weight outside the cache. Compare the full distribution with the
distribution obtained by normalizing the retained weights.

[truncation_sharp](../../Hstar/Inference/MissingMass.lean) identifies
the largest absolute expectation error over all tests valued in
\([0,1]\) as \(R/(Z_S+R)\). This is the total variation distance.
The indicator of the omitted points attains it.

## A computable certificate

If exploration supplies an upper bound \(B\ge R\), then
`posterior_certificate` bounds the error by \(B/(Z_S+B)\).
For tolerance \(0<\epsilon<1\), `posterior_stop` justifies stopping when

\[
 (1-\epsilon)B \le \epsilon Z_S.
\]

For example, with retained evidence 0.09, a tail bound of 0.001
certifies error at most 1/91. A one percent tolerance would require
reducing the tail bound to at most 0.09/99 at that retained evidence.

For likelihoods bounded by one, the unvisited prior mass is a valid
bound by `missing_mono`. A tighter envelope on the remaining likelihoods
can save work. The certificate holds for adaptively chosen caches and
queries because it is deterministic. It assumes exact retained weights.
If the cache contains only some spellings of each class, account for
omitted spellings even when their class is already present.

## Review

```sh
lake build Hstar.Inference.MissingMass
lake env leanchecker --fresh Hstar.Inference.MissingMass
```
