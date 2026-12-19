# Growing supports for recursive discrete inference

[Discrete.listener_limit](../../Hstar/Inference/Discrete.lean) proves
pointwise convergence of speaker and listener inference at any fixed
finite reasoning depth and positive rationality. Both world and utterance
spaces can be countably infinite. `Discrete.step_finite` identifies the
update with the finite RSA definition when both types are finite.

## Hypotheses

* Both sequences of nonnegative summable priors converge coordinatewise
  and in total mass to summable, strictly positive weights.
* Literal scores belong to the unit interval and converge pointwise to
  strictly positive values. They may depend on the approximating priors.
* The world and utterance sets are fixed ambient types. A missing point
  has zero weight. A zero denominator in an early approximation produces
  zero by Lean's division convention.

No uniform positive lower bound on scores is required. The proof gives
convergence at each world and utterance. It supplies neither a rate nor a
bound uniform over reasoning depth.

## Why total mass matters

`Discrete.escaping_mass` moves a unit point mass along the natural numbers.
Every coordinate converges to zero while the integral of the constant
function one remains one.

For varying masses \(p_n\) and scores \(f_n\), `Approx.evidence` proves
\[
 \sum_i p_n(i) f_n(i) \longrightarrow \sum_i p(i) f(i).
\]
The common part \(m_n(i)=\min(p_n(i),p(i))\) is dominated by the summable
limit. Its mass converges to the full limiting mass. The omitted
contribution lies between zero and the mass of \(p_n-m_n\), which vanishes.
This argument works even if the approximations have no common summable
upper bound.

`Scores.conditioned` then divides by the evidence and recovers scores
in the unit interval. `Scores.powered` transposes and raises scores to
a positive real power. Alternating these operations proves the result.

## Two sources of approximations

* `Discrete.truncation` restricts a prior to any sequence of finite sets
  eventually containing each point. The sets need not be nested.
* `Discrete.empirical` uses the [coordinate strong law](exact-inference.md)
  for nonnegative histograms of unit mass whose coordinate means sum to
  one. Sample counts start at one. Intersecting the world and utterance
  events gives the hypotheses for the recursion almost surely.

## Review

```sh
lake build Hstar.Inference.Discrete
lake env leanchecker --fresh Hstar.Inference.Discrete
```
