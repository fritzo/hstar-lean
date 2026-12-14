# Stochastic angelic head search

The model uses the untyped lambda-join calculus, presented with the
substitution combinator `S`, constant combinator `K`, and binary join
combinator `J` (together called SKJ). The operational code also has abbreviations
for identity, composition, and copying, plus two observation constants.
`TOP` is the greatest behavior and is the accepting observation. `BOT` is
the least behavior and a head occurrence rejects that observation. The
contextual quotient of the code by observational equivalence is the concrete
model of \(H^*\) used here.

| Question | Lean theorem in `Hstar.Angelic` |
| --- | --- |
| Is positive success equivalent to contextual solvability from the empty stack? | `probe_nonbottom_iff` |
| Can exact conditioning ensure acceptance? | `scheduledSuccess_doob`, `committor_doob_eq_one` |
| How does decision guidance determine attempt count? | `pathMass_eq_exp`, `surprise_attempts_le`, `logarithmic_surprises_polynomial`, `attempts_ge_of_mandatory_path` |
| When are cutoffs needed, and what do they cost? | `divergence_cliff`, `doubling_diverges`, `Winning.actualRestartWork_le` |
| Can one learned rejection remove exponentially many attempts? | `shared_tree_attempts`, `shared_memo_two_trials` |
| What can oracle updates guarantee? | `pathWork_after_gain`, `adaptiveAttempts_le_of_gain` |
| When are self-normalized IS weights unbiased vs. biased? | `selfNormalizedIS_unbiased`, `selfNormalizedIS_canonical_unbiased`, `adaptive_trialLocal_IS_unbiased`, `luby_schedule_naive_IS_biased`, `online_cache_stale_IS_biased` |
| How should probability floors scale with depth `D`? | `constantFloor_mandatory_overhead`, `scaledFloor_overhead_le`, `adaptiveAttempts_clamped_le` |
| Does angelic adequacy lift to lambda-kappa and affine normalization? | `lkProbe_nonbottom_iff`, `lkProbe_affineNorm_iff`, `lkProbe_kon_app_iff`, `affineNorm_no_false_bot` |

## Observation and conditioning

A state consists of closed head code and a stack of unevaluated arguments.
Application pushes an argument, the combinator rules contract
deterministically, and a saturated head join takes the left child with
probability \(q\) and the right child with probability \(1-q\). The oracle may
assign a different \(q\) to each state. An inspection costs one unit,
including a terminal inspection. A zero fuel budget times out. There is a
fixed-stack machine for testing a supplied argument stack and an on-demand
machine that supplies a `TOP` argument whenever a combinator head needs one.

For an oracle with full support, meaning \(0<q<1\) at every choice, positive
success for a fixed stack is equivalent to a finite successful head trace
within the deadline. Starting the on-demand machine with the empty stack
instead gives positive eventual success exactly when the code is contextually
nonbottom. The proof relates on-demand probes to arbitrary finite extensions
of the starting stack by `TOP` in the existing solvability relation.

The committor is the original probability of accepting, either by a given
deadline or eventually. Conditioning on acceptance replaces each branch
weight by the weight times its successor's committor divided by the current
committor. For a deadline, the successor uses the remaining fuel. From a
positive committor, the deadline-conditioned oracle accepts by the deadline
with probability one, and the eventual-success oracle accepts eventually
with probability one. The committor is a mathematical oracle in this model.

## Guidance and number of attempts

For a particular winning path with \(D\) branch decisions, let \(p_i\) be the
oracle's probability of the chosen edge at decision \(i\), conditional on
reaching it. The path has mass
\[
  p_{\mathrm{path}} = \prod_{i=1}^D p_i = \exp(-H),
  \qquad H = \sum_{i=1}^D \log(1/p_i).
\]
Here \(H\) is the path cross-entropy and \(\log\) is the natural logarithm.
Forced inspections contribute a factor of one. For independent attempts
with the same sufficient cutoff and success probability \(p\), the mean
number of attempts through success is \(1/p\), which is at most
\(1/p_{\mathrm{path}}\).

If \(k\) surprise decisions each have probability at least \(p_0>0\), and the
other \(D-k\) decisions each have error at most \(\delta\le 1/2\), then
\[
  \frac1p \le \frac{\exp(2\delta(D-k))}{p_0^k}.
\]
Thus a bounded \(\delta D\) and \(k\le A\log D\), where \(A\) is a fixed
constant, give a polynomial attempt bound for fixed \(p_0\). If success
requires a single path and each of its \(D\) choices has probability at most
\(1-\delta\) for fixed \(0<\delta<1\), the mean attempt count is at least
\((1-\delta)^{-D}\). With several winning paths, total success mass governs
the lower bound. Polynomial inspection work also requires a polynomial
winning-path cost.

The same forced-row rule appears in the finite-state path-weight result
`pathWeight_eq_prod_of_forced`. The head machine starts from code and a
stack and obtains its forced rows from the operational semantics.
[Finite path weights](../Hstar/Markov/TwistPath.lean) ·
[Decision-only guidance](../Hstar/Diffusion/DecisionGuidance.lean)

## Divergence and restarts

Let \(W\) be the copy combinator with rule \(W f x=f x x\). The closed term
\(W W W\) is a deterministic head loop and has bottom behavior. Joining it
with `TOP` gives a term whose rollout accepts in four inspections with
probability \(1-\eta\), where \(\eta>0\) is the probability of choosing the
loop. The tail of the unbounded inspection count stays at least \(\eta\), so
its expectation is infinite even when \(\eta=0.001\). With a fair choice on
this same term, pure doubling (one attempt each at cutoffs 1, 2, 4, 8, and
so on) has infinite expected actual inspection work.

The universal schedule uses phases numbered \(j=0,1,\ldots\). Phase \(j\)
tries each cutoff \(2^i\), for \(0\le i\le j\), exactly \(2^{j-i}\) times,
using fresh randomness and stopping at the first success. This reserves
\((j+1)2^j\) inspections, with unused work skipped. If a winning path has
inspection cost \(T\) and mass \(p>0\), the formal bound on expected actual
work is
\[
  3B(1+\log_2 B),\qquad B=32T/p.
\]
Here \(\log_2\) is the base-two logarithm. The schedule takes neither \(T\)
nor \(p\) as an input. The proof uses a phased variant of the universal
restart construction of Michael Luby, Alistair Sinclair, and David Zuckerman.
Their black-box result also gives a worst-case logarithmic overhead lower
bound for universal schedules. [Optimal Speedup of Las Vegas Algorithms](https://www.cs.utexas.edu/~diz/pubs/speedup.pdf)

## Shared rejections and oracle updates

At depth \(d\), the example has one accepting leaf and \(d\) join nodes.
Every left edge points to the same reducible bottom term \(I\,\mathrm{BOT}\),
where \(I\) is identity. Each right edge continues to the preceding depth.
The graph is directed and acyclic, and the finite SKJ code is its unfolding.
The right-only path costs \(3d+1\) inspections. With fair memoryless choices
and any sufficient cutoff, the expected attempt count is exactly \(2^d\).
With a persistent cache, a failed first attempt at cutoff \(3d+3\) has enough
fuel to observe and certify the shared rejection. The second attempt skips
every cached left edge and succeeds with probability one at cutoff
\(3d+1\). The two cutoffs reserve at most \(6d+4\) inspections. This counts
head inspections, with cache operations and oracle queries taken as
primitives.

The generic cache theorem uses rejection certificates for configurations,
including their stacks. A deterministic trace to rejection certifies the
configuration at its entry, and in this example the underlying closed term
also has bottom behavior in every context. A timeout supplies no rejection
certificate. Memoization masks only head-join successors. Other join
positions require a separate additivity argument.

If a fixed path's cross-entropy falls by \(g\), the mean charge of repeatedly
attempting that path under the updated frozen oracle is multiplied by
\(\exp(-g)\), for the same charge per attempt. For a sequence of adaptive
attempts, the product of conditional failure probabilities gives the chance
of reaching each attempt, even when the oracle changes after conflicts.
A larger gain guarantee on the fixed path improves the resulting upper
bound on actual remaining attempts. Monotonicity of the actual expectation
follows if conditional total success also improves. For example, raising
one winning path's mass from 0.4 to 0.5 while lowering another's from 0.5
to 0.1 improves the first path and reduces total success from 0.9 to 0.6.

## Importance sampling, probability floors, and lambda-kappa adequacy

For a fixed fuel cutoff \(C\) and frozen step relation (including a frozen `BOT`
cache) and oracle, repeating independent trials until the first witness draws
each winning trace \(\pi\) from \(q(\pi \mid \mathrm{success}) = \exp(-H(\pi)) / Z_{\mathrm{succ}}\).
Self-normalized importance weighting with \(w(\pi)/\exp(-H(\pi))\) cancels
\(Z_{\mathrm{succ}}\) identically, and canonical deduplication preserves
unbiasedness when each deduplicated witness is weighted by its aggregated
proposal mass across its trace fiber (`selfNormalizedIS_unbiased`,
`selfNormalizedIS_canonical_unbiased`). Across adaptive retries at a fixed
sufficient cutoff where every witness keeps positive mass on every reached
trial, trial-local \(\exp(-H_k)\) still cancels \(\sum S_k\)
(`adaptive_trialLocal_IS_unbiased`). Under a varying Luby cutoff schedule
(`phaseCutoffs 0 ++ phaseCutoffs 1 ++ phaseCutoffs 2`), however, slow witnesses
have zero mass on short-cutoff trials, biasing naive \(\exp(-H)\) weights
`15:1` toward fast witnesses (`luby_schedule_naive_IS_biased`); weighting
online-cached retries by a stale pre-cache \(\exp(-H_0)\) likewise introduces
bias (`online_cache_stale_IS_biased`).
[Importance.lean](../Hstar/Angelic/Importance.lean)

Clamping every binary decision to \([p_0, 1-p_0]\) exhibits a sharp phase
transition in decision depth \(D\): a constant floor \(p_0>0\) forces routine
error at least \(p_0\) and exponential overhead \(\exp(p_0 D) \le (1-p_0)^{-D}\)
on any mandatory path (`constantFloor_mandatory_overhead`), whereas scaling
\(p_0 = c/D\) keeps routine overhead \(O(1)\) while bounding surprise and
over-concentration overhead polynomially (`scaledFloor_overhead_le`,
`adaptiveAttempts_clamped_le`). Gating the floor (`gatedClampOracle`) removes
routine overhead entirely on ungated states.
[Floor.lean](../Hstar/Angelic/Floor.lean)

For scoped `LambdaKappa` terms (`ABS`/`KON`/`VAR`/`APP`/`JOIN`), the on-demand
head machine `lkProbeStep` is operationally adequate: positive eventual success
under any full-support oracle is equivalent to contextual nonbottomness in
\(H^*\) (`lkProbe_nonbottom_iff`). Eager affine normalization (`affineNorm`)
and the unused-variable binder `KON` preserve angelic may-convergence and never
certify false `BOT` rejections (`lkProbe_affineNorm_iff`, `lkProbe_kon_app_iff`,
`affineNorm_no_false_bot`).
[LambdaKappa.lean](../Hstar/Angelic/LambdaKappa.lean)

## Reproduce the checks

```sh
lake test
lake env leanchecker --fresh Hstar.Angelic.Probe
lake env leanchecker --fresh Hstar.Angelic.Runtime
lake env leanchecker --fresh Hstar.Angelic.Memo
lake env leanchecker --fresh Hstar.Angelic.Adaptation
lake env leanchecker --fresh Hstar.Angelic.Importance
lake env leanchecker --fresh Hstar.Angelic.Floor
lake env leanchecker --fresh Hstar.Angelic.LambdaKappa
```

`Test/Headlines.lean` records the theorem statements and axiom dependencies.

## Sharing certified bottom classes

[Angelic search modulo certified equalities](../Hstar/Angelic/EGraphQuotient.lean)
uses the namespace `Hstar.Angelic`. A table entry certifies that a head has
bottom behavior (no argument stack can succeed). A rejection on a particular
stack does not certify this. `classCache_growth` allows both the table and
the recognized equality relation to grow. With full support (positive
probability for each branch), success at each deadline can only increase.
The relation need only imply contextual equality.

`mayWin_iff` identifies nonbottom behavior with positive eventual success
on some finite stack of greatest-element probes. The numerical eventual
probability can drop when joining the greatest element with bottom
(`join_committor`). Even deterministic identity wrappers change the first
successful fuel from one to twice the number of wrappers plus one
(`delay_deadline`).

`Spine.separation` takes a term with **m** asymmetric joins (the two
children denote different behaviors). Independent swaps give **2^m**
distinct payloads, each discarded by the constant combinator K above
bottom. The query tries these dead alternatives before one success.
`Spine.unbounded_bits` allows arbitrarily large m. Under left-first
decisions, any cache with fewer than 2^m payloads still produces a fresh
four-inspection rejection. Starting empty and adding only the rejected
key each time therefore costs at least 2^m failures. Recognizing all these
wrappers as one class after the first failure gives probability one on
the retry under any oracle. This counts trials. The explicit query and
the successful traversal both have size at least 2^m.

For fair choices, `Spine.fair_trial` charges a factor of one half per
uncached alternative. Suppose that after **j** failures the table has
at most **j** entries, starting empty. By `Spine.fair_survival`, the
first 2^m − 1 trials all fail with probability at least one half.
`Spine.fair_attempts` therefore bounds the expected number of trials from
below by 2^m / 2. This applies to the stated table schedules and fuel
deadline. An oracle that always chooses right can win immediately.

Review with `lake build Hstar.Angelic.EGraphQuotient` and
`lake env leanchecker --fresh Hstar.Angelic.EGraphQuotient`.

## Which guidance targets are continuous?

[Angelic geometry](../Hstar/Diffusion/AngelicGeometry.lean) uses the
namespace `Hstar.Diffusion.GrammarWeights`. Assume the grammar has finite
total weight, including the critical case. Behavioral distance is the
probability that a closed probe distinguishes its two arguments.

* `acceptance_lipschitz` bounds the absolute difference of average
  acceptance probabilities by that distance.
* `mayWin_margin` gives a positive lower bound whenever may-convergence
  differs, namely the probability of the identity probe. Thus bottom is
  isolated. The binary indicator is Lipschitz with constant the reciprocal
  of that probability. Scott openness alone would not imply this conclusion.
* `guidance_patches` constructs increasing finite additions from any lower
  behavior to a target in the metric limit. Average acceptance converges,
  and each fixed probe eventually gives the target answer.
* `deadline_gap` exhibits distance zero and success probabilities one and
  zero at any prescribed positive deadline. A predictor using only the
  equivalence class cannot recover that probability.

Review with `lake build Hstar.Diffusion.AngelicGeometry` and
`lake env leanchecker --fresh Hstar.Diffusion.AngelicGeometry`.
