# Probabilistic inference

[Hstar.Inference](../../Hstar/Inference) uses Mathlib and
[finite Markov chains](../markov-quotients.md). Its statements are independent
of the term calculus. [Active probing](../active-agent.md) and
[angelic search](../angelic-search.md) supply applications.

## Checked results

* [Missing mass](missing-mass.md) gives a sharp truncation bound and a
  posterior stopping rule for adaptive support exploration.
* [Discovery rates](discovery.md) relate independent sampling and adaptive
  exploration to expected missing mass and anytime coverage.
* [Graph search](graph-search.md) covers global and local mixtures, route
  lengths and the effect of delayed class merges.
* [Importance sampling](importance-sampling.md) covers class aggregation,
  conditional variance reduction and deterministic pins. The expectation
  identities concern unnormalized integrals.
* [Rational Speech Acts](rsa.md) covers iteration on fixed finite supports.
  At rationality one, log odds are stable uniformly in depth under
  changes of weights and [truncation of countable tables](rsa.md#against-a-countably-infinite-reference)
  with a uniform positive likelihood floor. Above one, the starting table and depth limits
  can fail to commute.
* [Finite elimination and empirical inputs](exact-inference.md) covers
  nested ratios, shared samples and almost sure convergence.
* [Shared draws](nested-inference.md) can increase or decrease the variance
  of a normalized weight. The [budget rule](nested-inference.md#choosing-inner-and-outer-sample-counts)
  balances outer variance, covariance and inner bias.
* [Sequential inference](sequential-monte-carlo.md) composes nested
  queries, adaptive systematic resampling and posterior-preserving moves.
  [Growing caches](sequential-monte-carlo.md#growth-on-a-fixed-discrete-space)
  admit a pathwise error recurrence and a mass-sensitive rounding bound.
  A [rejuvenation criterion](sequential-monte-carlo.md#tuning-rejuvenation-for-a-fixed-tolerance)
  gives a sufficient condition for uniform accuracy over time.
* [Growing discrete supports](discrete-approximation.md) gives fixed-depth
  convergence at every positive rationality on countable spaces.

## Research questions

1. Can the finite query compiler discover factor scopes automatically?
2. Which other nested queries admit uniform bounds over reasoning depth?
3. When does sharing reduce variance for a given recursive model?
4. Can a measurable stationarity defect replace exact posterior invariance
   in the uniform sequential bound?
5. Can independent random moves on growing supports match the systematic
   rounding guarantee at equal cost?

## Review

Run `lake test` to check the pinned statements and axiom lists, build
with style warnings as errors, and check imports and the module index.
Each guide gives a smaller build and fresh kernel replay command.
