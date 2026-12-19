# Probabilistic inference

[Hstar.Inference](../../Hstar/Inference) uses Mathlib and
[finite Markov chains](../markov-quotients.md). Its statements are independent
of the term calculus. [Active probing](../active-agent.md) and
[angelic search](../angelic-search.md) supply applications.

## Checked results

* [Importance sampling](importance-sampling.md) covers class aggregation,
  conditional variance reduction and deterministic pins. The expectation
  identities concern unnormalized integrals.
* [Rational Speech Acts](rsa.md) covers iteration on fixed finite supports.
  Log odds are stable uniformly in depth at rationality one.
* [Finite elimination and empirical inputs](exact-inference.md) covers
  nested ratios, shared samples and almost sure convergence.
* [Shared draws](nested-inference.md) can increase or decrease the variance
  of a normalized weight.
* [Sequential inference](sequential-monte-carlo.md) composes nested
  queries, adaptive systematic resampling and posterior-preserving moves.

## Research questions

1. Can the finite query compiler discover factor scopes automatically?
2. Which other nested queries admit uniform bounds over reasoning depth?
3. When does sharing reduce variance for a given recursive model?
4. Can sequential error be controlled uniformly over observation count?

Countable domains require control of omitted mass. A finite calculation on
the realized support alone cannot supply this control.
