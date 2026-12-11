# Locally normalized twists and decision-only search

## Stationary quotients and chosen representatives

Let $K$ be a finite reversible Markov transition kernel, $p$ its
positive stationary mass, and $c(x,y)=p(x)K(x,y)$ its stationary flow.
For a positive potential $h$, define $Z_h(x)=\sum_y K(x,y)h(y)$.
The twisted transition $K_h(x,y)=K(x,y)h(y)/Z_h(x)$ is reversible.
Its mass is proportional to $p(x)h(x)Z_h(x)$, and its flow is proportional
to $c(x,y)h(x)h(y)$, with the same normalization for both. Harmonic rows
give the exact Doob transition, including its diagonal.

If $q$ maps raw states to classes and $h=H\circ q$, stationary-flow
quotienting commutes with twisting. Each class-pair flow has a single factor
$H(a)H(b)$, and the class normalizer is the old stationary conditional
mean of the raw normalizer. For the transient law from a representative
$x$ with $a=q(x)$, write
$P_x(b)=\sum_{q(y)=b}K(x,y)$ and let $P_a$ be the stationary quotient row.
Write $Z_x=Z_h(x)$ and $Z_a=\sum_b P_a(b)H(b)$. The transient defect at
destination class $b$ is exactly

$$
  \frac{H(b)}{Z_x}\left[P_x(b)-P_a(b)
       +P_a(b)\frac{Z_a-Z_x}{Z_a}\right].
$$

Two raw representatives have equal class rows after a positive class twist
if and only if they had equal class rows before it. This is the precise
criterion for strong lumpability, meaning a common projected transition
law from every member of a class. Constancy of $Z_h$ on a class can
remove the second term in the defect, while the class-row difference can
remain. A three-state reversible example gives probabilities $2/3$ and
$0$ from two representatives of the same class.
[`quotient_twist` and `sumFiber_twist_kernel_sub_quotient`](../Hstar/Markov/Twist.lean),
[`exists_twist_representative_defect`](../Hstar/Markov/TwistBoundary.lean).

## Path weights, stability, and pruning

Conditional on its initial state $x_0$, the weight of a length-$T$
path is the product of its $T$ transition probabilities. The original
path weight divided by the twisted one, where that ratio is defined, is

$$
 \frac{h(x_0)}{h(x_T)}\prod_{i<T}\frac{Z_h(x_i)}{h(x_i)}.
$$

The factors in the product are the local multiplicative Bellman
residuals. Harmonicity makes them one, leaving the endpoint correction.
For the exact committor conditioned on success, all successful first-hit
paths from a fixed start have importance weight $h(x_0)$, since the
committor is one at the terminal state. This is the constant-weight
case of sequential Monte Carlo. With approximate residuals bounded between
$e^{-\delta}$ and $e^\delta$, the product lies between $e^{-T\delta}$
and $e^{T\delta}$. The endpoints still matter.
[`pathWeight_twist_identity` and `pathWeight_committor_firstHit`](../Hstar/Markov/TwistPath.lean).

For a positive relative value $r$ between $e^{-\varepsilon}$ and
$e^{\varepsilon}$, twisting a reference chain by $r$ compares the
spectral gap, the log-Sobolev and modified log-Sobolev constants, and the
capacity of any fixed pair of disjoint sets in both directions with
factor $e^{-4\varepsilon}$. Twists compose by multiplying their
potentials. On the exact committor's positive support, take $r=\hat h/h$.
Twisting the exact supported chain by $r$ matches the locally normalized
learned row before the target. The reference convention at the target
assigns unused mass to holding. Replacing it with local normalization can
change the target row even at zero value error. In the star example with
base success probability $d\in(0,1)$, the reference returns from the
target to the center with probability $d$, and direct normalization
returns with probability one. The comparison for hitting by time $T$
ignores target rows and loses at most a factor $e^{-2\varepsilon T}$ in
either direction.
[`twist_log_band` and `committorDoob_twist_kernel`](../Hstar/Markov/TwistComparison.lean),
[`hitBy_twist_log_band`](../Hstar/Markov/TwistPath.lean),
[`star_target_holding_disagrees`](../Hstar/Markov/TwistBoundary.lean).

Three finite examples give quantitative failure bounds.

- A state with base mass $M^{-4}$ has learned value $M$ when the exact
  harmonic value is one. The mean squared error under the base policy is
  at most $M^{-2}$. From that state the base policy escapes in one step
  with probability at least $1/4$, while the learned policy hits the other
  state by step $T$ with probability at most $T/M$.
- On a connected two-state chain, both residuals can lie in
  $[1-\delta,1+\delta]$ for arbitrarily small $\delta>0$ while the
  potential ratio is arbitrarily large. Small motion between states can
  make the Bellman residual small regardless of the value contrast.
- For a two-boundary first-hit experiment, assign the failure boundary
  a leakage value $\eta>0$ and keep the exact values everywhere on
  the positive support. When the base success probability is
  $\eta^2/(1+\eta^2)$, the learned policy succeeds before failure with
  probability $\eta/(1+\eta)$. Pruning the zero-valued boundary gives
  success probability one. The underlying star is reversible, and the
  experiment stops upon reaching either boundary.

[`exists_rareState_trap` and `exists_small_residual_large_contrast`](../Hstar/Markov/TwistFailure.lean),
[`exists_small_leakage`](../Hstar/Markov/TwistBoundary.lean).

## How many decisions incur value error?

For a fixed path, suppose a query perturbs any relevant transition
probability by a factor in $[e^{-2\varepsilon},e^{2\varepsilon}]$ and
the other rows agree with the reference. With $D$ such positions, the
path distortion is at most $e^{2D\varepsilon}$ in either direction.
For a fixed multiplicative distortion budget $e^b$, it suffices to have
$2D\varepsilon\le b$. A raw model with up to $L$ uncertain scheduling
choices per logical decision can require a budget for $DL$ positions.
A truly forced transition keeps probability one even under a positive
twist. Erasing these certified rows preserves the full path product.
[`pathWeight_query_band` and `pathWeight_eq_prod_of_forced`](../Hstar/Markov/TwistPath.lean).

The finite SKJ example uses the $S,K,J$ combinators, with $J$ expressing
join. Each branch can carry any number of designated $K$ contractions
whose endpoints are equal in the contextual observation quotient $H^*$.
In a raw scheduling variant the choice is to contract or hold. Opposite
log-value errors of magnitude $\varepsilon$ make the probability
of completing $L$ contractions in exactly $L$ steps at most
$e^{-L\varepsilon}$ times its value under the unbiased policy. This gives
a worst-case deadline witness for the linear dependence on the number of
perturbed choices. Certified propagation uses the contraction directly.

The three-branch example targets the identity combinator. Its other
branches reduce to $K$ and the least behavior, BOT. Deleting BOT keeps
the contextual meaning of the join. For target proposal weight $a>0$
and unit proposal weights on the other alternatives, using the deductive
mask alone succeeds with probability $a/(a+1)\le a$. Guidance alone,
with learned values $1,a,1$ on the three alternatives, succeeds with
probability $a/(2a+1)\le a$. Together they give probability $1/2$,
independent of the number of certified contractions in this finite search
graph. [`pruning_guidance_synergy` and `padding_deadline_loss`](../Hstar/Diffusion/DecisionGuidance.lean).

## Composing class twists with conditional refresh

Interleaving a positive class twist \(T = C.\mathrm{twist}(H \circ q)\) with
class-conditional refresh at rate \(r \in (0, 1)\) distinguishes two refresh
laws:

- **Twisted conditional refresh** (\(T.\mathrm{withRefresh}\)) redraws within a
  fiber from \(\propto p(y)\, Z_{H \circ q}(y)\) (`twist_refreshKernel_eq_of_eq`).
  It is reversible with stationary law \(T.\mathrm{mass}\), satisfies the JSTV
  raw spectral-gap lower bound with projection gap from the twisted quotient
  \((C/q).\mathrm{twist}\,H\) (`twist_withRefresh_spectralGap_ge`), and recovers
  at least \(r(1-r)\) times the twisted quotient transition probability in two
  steps from any raw representative (`twist_withRefresh_twoStep_class_ge`),
  mitigating `exists_twist_representative_defect`
  (`exists_twist_refresh_mitigates_defect`).
- **Base conditional refresh** (\((1-r)K_{H\circ q} + r\,\mathrm{Refresh}_q\))
  redraws from the untwisted fiber law \(p(\cdot \mid q(x))\). For \(r > 0\),
  \(T.\mathrm{mass}\) is stationary (and in detailed balance) if and only if
  \(Z_{H \circ q}\) is constant on every fiber
  (`twistBaseRefreshKernel_detailedBalance_iff`,
  `twistBaseRefreshKernel_stationary_iff`).
  [TwistRefresh.lean](../Hstar/Markov/TwistRefresh.lean)

When \(K_{H \circ q}\) is instead used as a Metropolis–Hastings proposal
against a lifted class-weighted target with conditional fiber law
\(p(\cdot \mid q(x))\) (as in [Tilt.lean](../Hstar/Markov/Tilt.lean) and
[Compression.lean](../Hstar/Markov/Compression.lean)), the acceptance ratio
absorbs \(Z_{H \circ q}\) and base conditional refresh remains exact.

## Replay

```sh
lake build Hstar.Markov.TwistPath Hstar.Markov.TwistBoundary \
  Hstar.Markov.TwistFailure Hstar.Markov.TwistRefresh \
  Hstar.Diffusion.DecisionGuidance
lake test
lake env leanchecker --fresh Hstar.Diffusion.DecisionGuidance
lake env leanchecker --fresh Hstar.Markov.TwistBoundary
lake env leanchecker --fresh Hstar.Markov.TwistFailure
lake env leanchecker --fresh Hstar.Markov.TwistRefresh
```
