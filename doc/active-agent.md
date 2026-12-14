# Active inference on a finite hypothesis space

The main theorem is
[`Hstar.Diffusion.ActiveAgent.activeAgent`](../Hstar/Diffusion/ActiveAgent.lean).
It supplies a decision tree and checks the inference step along **every**
answer history. Each question joins closed tests with the join combinator
J, so its acceptance set is the union of the individual acceptance sets.

## What one observation changes

Let $H$ be a finite nonempty set of hypotheses with positive prior
probabilities $π_i$ for $i$ in $H$. A test sees the behavior assigned
to the true hypothesis. Its answer flips independently with probability
$ε$, where $0 < ε < 1/2$. For observed bit $y$, write $L_i(y)$ for the
probability of this answer under hypothesis $i$. The new probability is

$$
π'_i = \frac{π_i L_i(y)}{\sum_{j \in H} π_j L_j(y)}.
$$

* `experiment` proves the expected entropy reduction is the mutual
  information of this channel. `listener` identifies the updated
  probabilities with the scaled listener column for this likelihood
  matrix and log prior multipliers.
* `Runs` passes the new probabilities and learned memory to the corresponding
  subtree. Memory contains a set of bottom heads and a relation implying
  contextual equality. The controller must preserve both and supply
  soundness for any additions. The same question, oracle, probe stack and
  fuel have weakly higher search success after learning. A noisy negative
  answer alone supplies no proof of bottom.
* `Rejuvenates` specifies the tempered Markov transition for that history.
  It preserves the joint law including the exchange phase. Its cold
  marginal (inverse temperature one) equals the updated probabilities.
  Invariance alone gives no claim of exact sampling from an arbitrary
  initial state in one step.

The sampler starts with a finite collection of distinct terms mapping
onto $H$. In the semantic interpretation each term denotes the behavior
of its assigned hypothesis. The algebraic invariance proof allows any
surjection. For a representative $x$, let $v_x$ be the probability of
successfully testing it by the deadline with the updated cache. We use
jump proposals proportional to $1 + v_x$. For $A$ representatives, every
proposal probability is at least $1/(2A)$, so the target mass is at most
$2A$ times the proposal probability. With jump weight $w > 0$, the
cold update **before exchange** assigns at least $wπ'_i/(2A)$ to class
$i$ from every incoming edge. This bound is uniform over answers and
cache contents for fixed $w$. The refresh rate comes from a positive
measured ratio. Schedules may depend on the history and must stay fixed
within the transition. Cache monotonicity concerns rollout success.
Normalization can decrease individual proposal probabilities.

## How many questions suffice?

Write $N$ for the number of hypotheses, $δ$ for the desired worst-case
error probability with $0 < δ < 1/2$, and $\log$ for the natural logarithm.
Assume a selective test per hypothesis, accepting just that hypothesis.
[`NoisyProbeDesign.selective`](../Hstar/Diffusion/NoisyRounds.lean)
gives explicit examples for every finite size. A right-nested list of
Church pairs has a single marked first field. The test at index $i$
projects the second field $i$ times, then the first field.

Given a subset of prior mass one half, the first question pools its
tests and attains the channel capacity by
[`bsc_optimal_split_half`](../Hstar/Diffusion/NoisyProbeDesign.lean).
Define $ρ = 1/2 + \sqrt{ε(1-ε)}$, strictly between zero and one by
`rate_mem`. The theorem guarantees error at most $δ$ for every true
hypothesis in one initial round plus any integer $k$ of further rounds with

$$
k \ge \frac{2\log N + \log(2/δ)}{-\log ρ}.
$$

The proof avoids assuming further exact half splits. For nonnegative
weights $a_i$, `overlap` sums $\sqrt{a_i a_j}$ over ordered pairs of
distinct hypotheses $i,j$. A random subset separates each pair half the
time. If separated, summing the new overlap across both answers multiplies
that pair's contribution by $2\sqrt{ε(1-ε)}$. Otherwise the factor is one.
Averaging supplies a deterministic pool for which the new total overlap
is at most $ρ$ times the old sum. At a leaf, guessing a maximum-weight hypothesis bounds
weighted error by the remaining overlap. `pooled_risk` iterates the
argument. The two continuations start with the respective likelihood
weights and each contributes at most $δ/2$ to error for each hypothesis.
Without a half-mass subset, `pooled_rounds` still gives a logarithmic
bound without the prescribed first question.

For comparison, `passive_rounds` requires at least $N-1$ rounds for
a fixed schedule of individual selective tests with error below one half
on every hypothesis. Two never-tested hypotheses have identical response
laws, so their error probabilities sum to at least one. This comparison
restricts the passive question family. It leaves open fixed schedules of
pooled tests. The bounds count questions and impose no bound on pool
construction time, term size or sampler mixing time.

## Review

```sh
lake build Hstar.Diffusion.ActiveAgent
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.Diffusion.ActiveAgent
lake test
```

The statements and axiom lists are pinned in
[`Test/Headlines.lean`](../Test/Headlines.lean). See also
[search and behavioral geometry](angelic-search.md#sharing-certified-bottom-classes).
