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

## Growth on a fixed discrete space

[Growing.Track.bound](../../Hstar/Inference/SMC/Growing.lean) gives a
pathwise error budget. Use a single ambient space and zero-extend the
approximate populations. Let \(e_k\) bound all expectation errors for
tests in \([0,1]\). For probability laws this bounds total variation.
At one observation let

* \(p,q\) be the reference and approximate populations before conditioning,
* \(l,g\) be their respective likelihoods in \([0,1]\),
* \(Z_k=\sum_i p_i l_i>0\) with positive approximate evidence too,
* \(\eta_k\ge\sum_i q_i|l_i-g_i|\) bound the score error,
* \(r_k\) bound integration error introduced by rounding or sampling
  the transition output.

Then
\[
 e_{k+1}=(e_k+\eta_k)/Z_k+r_k
\]
is a valid next budget. `bayes_error` compares both a numerator and its
complement so normalization costs one inverse evidence factor. The score
error is weighted by the *approximate* population. Missing points need
no estimated likelihood there. Their mass enters through \(e_k\).
`cache_initial` initializes this bound with the prior mass omitted from
an exactly reweighted cache.

The transition acts on tests and must map unit interval tests into
unit interval tests. It may preserve either posterior. The matrix and
population layout can change at every step. Identity is allowed.
`growing_limit` proves convergence for any changing sequence of bounded
tests at each fixed observation count if the initial error, score error
and transition integration error vanish at each stage. The component
bounds are hypotheses to check for the chosen algorithm.

## Choosing a resampling budget

For a nonnegative normalized finite table \(x\), any ordering and any
grid shift, [systematic_tail](../../Hstar/Inference/SMC/Rounding.lean)
bounds uniform test error after systematic resampling to \(n>0\)
particles by
\[
 R_n(x)=\sum_i\min(x_i,1/n).
\]
`systematic_sum` and `systematic_nonneg` verify exact normalization and
nonnegativity. `rounded_move` allows exact transport after resampling
by pulling tests back to the source table. Additional random transitions
would need their own error analysis.

* Compute \(R_n\) before resampling. If the budget is too large, increase
  \(n\) or skip rounding when weighted inference is affordable.
* `core_bound` gives \(R_n\le |C|/n+x(C^c)\) for any core. A cache need
  not be smaller than the particle count. For example, 200 states holding
  99 percent of the mass guarantee at most 0.02 error at 20,000 particles,
  regardless of the number of remaining states.
* `rounding_rate` gives \(R_n\le n^{-b}\sum_i x_i^{1-b}\) for
  \(0<b\le1\). A uniform moment bound across expanding tables suffices.
  This is the same moment as in the [discovery rate](discovery.md).
* `flat_obstruction` shows why some control is needed. On a uniform table
  of \(2n\) states, any output supported on at most \(n\) points has
  error at least one half for some unit interval test. This example
  changes the target with \(n\). It concerns uniform accuracy over tests.

```sh
lake build Hstar.Inference.SMC.Rounding
lake env leanchecker --fresh Hstar.Inference.SMC.Rounding
```

## Tuning rejuvenation for a fixed tolerance

[Track.uniform](../../Hstar/Inference/SMC/Stability.lean) gives a
sufficient condition for keeping the same tolerance \(e\) at **all**
observation counts. It needs stronger kernel assumptions than the
fixed-horizon theorem.

Suppose the current error is at most \(e\). Let the computed approximate
evidence be \(\widehat Z=\sum_i q_i g_i>0\). The reference evidence
must be positive too. Let \(\eta\) bound the population-weighted
likelihood error and \(r\) bound integration error for the entire move.
Require that the transition preserve the **reference posterior** and
send every unit interval test into an interval of length at most \(c\).
Then the next error is at most
\[
 c(e+\eta)/\widehat Z+r.
\]
Check the inequality
\[
 c(e+\eta)\le(e-r)\widehat Z
\]
at every observation. A low evidence observation can require additional
mixing. If rounding already uses the whole tolerance, improve the
population representation before spending more on mixing.

For example, suppose \(e=0.02, r=0.005, \eta=0.01\) and
\(\widehat Z=0.25\). The required coefficient is at most 0.125.
For a kernel with coefficient 0.8, nine moves give approximately
0.134 and ten give approximately 0.107. Ten suffice if the same
integration error budget holds for the ten-move implementation.

`refresh_contracts` gives coefficient \(1-a\) for a mixture containing
a state-independent refresh of probability \(a\). `Contracts.iterate`
raises a coefficient to the power of the move count for a kernel
acting affinely on tests. Verify stationarity separately. A global
proposal that discovers useful states can still bias the posterior.
A kernel confined to an empirical cache need not mix the reference
posterior at all. If only empirical invariance is known, use the
fixed-horizon recurrence above.

```sh
lake build Hstar.Inference.SMC.Stability
lake env leanchecker --fresh Hstar.Inference.SMC.Stability
```
