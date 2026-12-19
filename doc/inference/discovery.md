# Budgeting support discovery

Let \(S_n\) be the finite set of distinct points retained after \(n\)
rounds. Fix a nonnegative summable weight \(w\) on a countable space.
The expectation below is over the entire search history. It measures
uncovered weight, independently of the accuracy of any estimated weights.

## Compare proposals

[expected_missing](../../Hstar/Inference/Discovery/Coverage.lean) gives
\[
 E[R_n]=\sum_i w_i\Pr(i\notin S_n).
\]
For independent draws from \(q\), `iid_missing` gives the exact curve
\(\sum_i w_i(1-q_i)^n\). A simulation can compare that prediction with
actual coverage on a benchmark with known weights. A point already
in the cache makes no further contribution to discovery.

An adaptive search can use the same expression as an upper bound.
`Hazard.bound` requires that each round reduce the probability of
still missing point \(i\) by a factor at most \(1-q_i\). For a growing
cache this follows from discovery probability at least \(q_i\)
conditional on absence. The premise applies to a whole block of moves
if one step cannot reach all points.

## Reserve exploration budget

[hazard_of_refresh](../../Hstar/Inference/Discovery/Rates.lean) lets a
global branch with probability \(a\) and proposal \(g\) supply the floor
\(q_i=a g_i\). The branch must actually add the proposed point, or
supply the same success probability after rejection. Merely proposing
a move with that probability is insufficient if the cache only retains
accepted moves.

For a floor \(q_i\ge\delta w_i\) with \(\delta>0\), `Hazard.power_rate`
proves for \(0<b\le 1\) and \(n>0\)
\[
 E[R_n]\le \frac{\sum_i w_i^{1-b}}{(n\delta)^b}
\]
whenever the numerator is finite. If \(g_i\ge c w_i\) one can take
\(\delta=ac\). Halving the guaranteed global fraction then doubles
the round count needed for this bound. The bound ignores successes
of local search and gives no optimum for the mixture.

At \(b=1\) the numerator counts the finite ambient states, including
zero weights under Lean's power convention. For an infinite power-law
tail \(w_i\propto i^{-s}\), the moment test suggests any
\(b<1-1/s\) for \(s>1\). That example is an application of the
summability criterion, not a sharp asymptotic claim.

## Stop adaptively

Choose a fixed finite core \(C\) with acceptable missing weight.
`Hazard.anytime` proves for growing caches
\[
 \Pr(\exists m\ge n,\ R_m>R(C))\le\sum_{i\in C}(1-q_i)^n.
\]
Choose the first budget making the right side smaller than the failure
probability. The same bound then applies to any later stopping decision.
The core must be fixed independently of this calculation. For example,
100 core points with per-round floors of 0.01 need 917 rounds for a
one percent failure guarantee by the union bound. Reusing this guarantee
after eviction requires a separate argument.

Apply the [posterior certificate](missing-mass.md) with a valid tail
bound and the actual retained evidence. Expected missing prior mass alone
does not certify a particular posterior.

## Review

```sh
lake build Hstar.Inference.Discovery.Rates
lake env leanchecker --fresh Hstar.Inference.Discovery.Rates
```
