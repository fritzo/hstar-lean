# Sequential inference with population-dependent likelihoods

[SMC.sequential_limit](../../Hstar/Inference/SMC/Sequential.lean) compares
two recursions on a fixed finite ordered state space. The exact recursion is
\[
 x_{k+1}(i)=\frac{x_k(i)q_{k,i}(x_k)}{\sum_j x_k(j)q_{k,j}(x_k)}.
\]
Each likelihood is a [finite nested query](exact-inference.md) of the
current population. This defines the target even when the likelihood
changes as a result of inference.

At grid size \(n\), the approximate recursion performs these operations.

1. Compile and evaluate the likelihoods against the current approximate
   masses. Multiply by those masses and normalize.
2. Optionally resample using differences of floors of shifted cumulative
   counts. `systematic_error` bounds the absolute error per state by
   \(1/n\) for every shift and positive \(n\).
3. Propagate the resulting masses through a transition matrix. Each
   source row may be propagated exactly or allocated to destinations
   by another shifted grid with the same spacing. For a particle
   interpretation of rounded moves, start with integer multiples of
   \(1/n\) in each source and use stochastic rows.

The theorem proves convergence at each fixed observation count. The
initial populations must converge, the exact queries must have nonzero
denominators at each step and each exact evidence must be nonzero.
For probability semantics use nonnegative weights and stochastic matrices.
The algebraic proof only uses the absolute entry bound of one and either
of the following invariance conditions at each step.

* The matrices asymptotically preserve the exact next posterior.
* Each matrix preserves the corresponding reweighted empirical posterior
  before resampling.

The shifts, decisions to skip resampling and matrices may depend on
the history. The proof is pathwise, so it also applies on an event of
almost sure initial convergence. It does not assume independent moves.
Independent per-particle transition draws, support growth and error
uniform over observation count need separate arguments.

## Review

```sh
lake build Hstar.Inference.SMC.Sequential
lake env leanchecker --fresh Hstar.Inference.SMC.Sequential
```
