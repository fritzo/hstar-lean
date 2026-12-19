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
  Reasoning depth counts speaker and listener updates.

## Research questions

1. When does eliminating a variable in a finite factorization preserve
   the denotation of a nested probabilistic program?
2. As empirical weights converge, do normalized nested queries converge?
   Can the error be bounded uniformly over reasoning depth?
3. How does sharing samples between queries affect bias and variance?
4. Which guarantees survive resampling and posterior rejuvenation when
   the likelihood itself depends on the particle population?

Countable domains require control of omitted mass. A finite calculation on
the realized support alone cannot supply this control.
