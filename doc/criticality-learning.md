# Why criticality matters for learning

This note documents checked Lean 4 results characterizing **why** pushing a
probabilistic context-free grammar (PCFG) toward its semantic critical boundary
matters for learning, coding redundancy, information capacity, and discovery
work, and where near-critical margins or margin mixtures resolve the tradeoffs
of exact criticality.

All Lean names below are in `Hstar.Diffusion.Quadratic`.

## Overview of checked modules

| Module | What Lean checks |
| --- | --- |
| [ShellRedundancy](../Hstar/Diffusion/Quadratic/ShellRedundancy.lean) | Exact `scale + shape` shell redundancy decomposition (`shell_redundancy_eq`, `shellShapeKL_nonneg`), free-algebra log-ratio (`freeWeight_log_ratio`), exact Catalan shell redundancy (`free_unit_shell_redundancy`), and Chi--Geman MLE length generalization (`chiGeman_length_generalization`). |
| [MeanSizeEntropy](../Hstar/Diffusion/Quadratic/MeanSizeEntropy.lean) | Finite mean minimal complexity implies finite Shannon entropy on any finite-signature generated algebra (`finiteEntropy_of_finite_meanSize`, `finiteEntropy_of_finite_meanSize_algebra`), infinite mean complexity at criticality (`Presentation.critical_meanSize_infinite`), and finite-entropy obstruction to universal priors (`finiteEntropy_not_dominate_universal`). |
| [ExpMoment](../Hstar/Diffusion/Quadratic/ExpMoment.lean) | Uniform exponential moments `sup_n E[s ^ minSize x] < ∞` (`s > 1`) from both `HornTable` (`HornTable.expMoment`) and predicate-erasure (`PredicateTable.Erasers.expMoment`) subcritical certificates, plus exponential tail bounds (`prob_minSize_ge_le_of_expMoment`). |
| [InformationCapacity](../Hstar/Diffusion/Quadratic/InformationCapacity.lean) | Exact free-algebra entropy recurrence `H_{n+1} = C + 2p H_n` and closed form (`free_entropy_step_eq`, `free_entropy_evolve_eq`, `free_entropy_tendsto_of_lt`), plus data-processing capacity cap `I(X; Y) ≤ H(X)` (`mutualInfo_le_entropy`, `mutualInfo_evolve_le_of_lt`). |
| [SingleErasingRedundancy](../Hstar/Diffusion/Quadratic/SingleErasingRedundancy.lean) | Exact minimax semantic-criticality point `(p*, m*) = (2 - √2, 1 - 1/√2)` on `singleErasing Bool true true` (`pStar_mStar_critical`, `erasingWeight_pStar_mStar`), strictly beating every raw-subcritical/raw-critical grammar (`p ≤ 1/2`, `raw_subcritical_min_leaf_lt_zStar`) and every semantically subcritical grammar (`p(2-m) < 1`, `semantic_subcritical_min_leaf_lt_zStar`, `singleErasing_linear_gap`). |
| [BoltzmannWork](../Hstar/Diffusion/Quadratic/BoltzmannWork.lean) | Expected total discovery work `E_p[L] / μ_p(t)`: exponential lower bound for fixed subcritical `p < 1/2` (`subcriticalWork_ge_exp`), `O(√n (4k)^n)` upper bound under near-critical Boltzmann tuning `p_n = (1 - 1/√(2n))/2` (`boltzmannWork_le`), and exponential separation (`boltzmann_exponential_separation`). |
| [MarginMixture](../Hstar/Diffusion/Quadratic/MarginMixture.lean) | Discrete geometric ladder of strictly subcritical grammars (`ε_k = 2^(-(k+1))`, `w_k = 1/((k+1)(k+2))`): every component has bounded entropy (`ladder_component_boundedEntropy`), while the mixture attains shell mass `≥ (3/(8(log_4 n + 3)^2)) * catalan(n)/4^n` (`ladderMix_shellMass_ge`), giving `O(log log n)` excess scale cost over criticality. |
| [LevinSearch](../Hstar/Diffusion/Quadratic/LevinSearch.lean) | Levin universal dovetailing optimality (`levinSearch_optimal`, `phaseWork_le`, `cumulWork_le`), `ladderMix` runtime-weighted discovery bound `(32/3)(log_4 n + 3)^2 4^n (T + 1)` (`ladderMix_levinSearch_le`), fixed-subcritical lower bound (`subcritical_levinWork_ge_exp`), and exponential separation (`levin_marginMixture_exponential_separation`). |
| [PrivilegedPoints](../Hstar/Diffusion/Quadratic/PrivilegedPoints.lean) | Isolates two distinct unique interior minimax points on `p(2-m) = 1`: uniform-shell minimax `mStar = 1 - 1/√2` vs. KL-reachability minimax `mRegret = 1 - 1/√5` (`critReachRadius_strict_min`, `mStar_lt_mRegret`), with asymmetric reachability blowup (`critKLRate_lt_reachRadius`, `critKLRate_to_mRegret_unbounded`). |
| [TwoOpCriticalSurface](../Hstar/Diffusion/Quadratic/TwoOpCriticalSurface.lean) | Exact 2D critical surface `(2p-1)(1 - p(1+θ^2))/(p(1+θ)^2) = (1-p)m₀` for left-erasing `app` + two-sided absorbing `join` (`twoOp_rate_eq_one_iff`), global subcriticality at `θ = 1` (`join_only_always_subcritical`), re-entrant subcriticality for `p ≥ 1/(1+θ^2)` (`twoOp_reentrant_subcritical`), and explicit three-phase ray witness (`twoOp_three_phase_ray`). |
| [SKJTransfer](../Hstar/Diffusion/Quadratic/SKJTransfer.lean) | Direct transfer to `skjAlgebra D` (including `SKJ / H*`): exponential moments (`SKJEvent.expMoment`), mutual-information capacity (`SKJEvent.mutualInfo_cap`), re-entrant subcriticality for `p ≥ 1/(1+θ^2)` (`skj_reentrant_subcritical`), and join-only global subcriticality (`skj_join_only_subcritical`). |

## 1. Shell redundancy and length generalization

For any finite complexity shell $S$ and positive weights $m$, `shell_redundancy_eq`
proves the exact decomposition

$$
\frac{1}{|S|}\sum_{x\in S}(-\log m(x)) - \log|S|
= \underbrace{-\log m(S)}_{\text{scale cost}}
+ \underbrace{\mathrm{KL}\big(U_S\,\|\,m(\cdot\mid S)\big)}_{\text{shape cost}},
$$

with nonnegative shape cost (`shellShapeKL_nonneg`). On the free binary magma
with one nullary and one binary label (`free_unit_shell_redundancy`), shape
cost vanishes identically and the scale cost on the $(n+1)$-leaf shell is

$$
-\log\!\left(\frac{\mathrm{Cat}(n)}{4^n}\right) - \log(1-p)
+ n\big(-\log(4p(1-p))\big).
$$

With margin $\varepsilon = 1 - 2p$, the linear slope is
$-\log(1-\varepsilon^2) \ge \varepsilon^2$ (`neg_log_four_mul_p_ge_sq`), which
vanishes if and only if $p = 1/2$. For a corpus of mean leaf count $L \ge 2$,
Chi--Geman MLE sets $\hat{p} = (L-1)/(2L-1)$; `chiGeman_length_generalization`
proves that switching to $p = 1/2$ costs at most $1/(2L-1)$ nats on a size-$L$
training tree while saving at least
$n/(2L-1)^2 + \log((2L-2)/(2L-1))$ nats on a size-$n$ test tree.

## 2. Entropy boundary, exponential moments, and universal priors

- **Finite mean size implies finite entropy:** `finiteEntropy_of_finite_meanSize`
  and `finiteEntropy_of_finite_meanSize_algebra` show that on any generated
  algebra with finite signature, $\mathbb{E}_m[d] < \infty \implies H(m) < \infty$.
  At the infinite-entropy critical boundary (`Presentation.critical_meanSize_infinite`),
  mean minimal complexity diverges and no exponential shell-mass decay can hold.
- **Universal-prior obstruction:** `finiteEntropy_not_dominate_universal` proves
  that no finite-entropy law can dominate $c/(n(\log n)^2)$ along any infinite
  injection $\mathbb{N} \hookrightarrow X$. Tightness with infinite Shannon
  entropy is therefore necessary for Kolmogorov/Solomonoff universality.
- **Certified subcriticality implies exponential tails:** `HornTable.expMoment`
  and `PredicateTable.Erasers.expMoment` lift both subcritical certificate
  families from [quadratic-diffusion.md](quadratic-diffusion.md) and
  [predicate-diffusion.md](predicate-diffusion.md) to uniform exponential
  moments $\sup_n \mathbb{E}_{\mu_n}[s^{d(x)}] < \infty$ for some $s > 1$,
  yielding exponential tails $\mu_n(d(x) \ge k) \le C s^{-k}$
  (`prob_minSize_ge_le_of_expMoment`) and strictly positive linear scale cost.

## 3. Information capacity and free-algebra entropy

`free_entropy_step_eq` proves that $H(\mathrm{step}\,u) = C + 2p\,H(u)$ is an
exact equality on the free algebra, giving the closed form
`free_entropy_evolve_eq` and limit $C/(1-2p)$ for $2p < 1$
(`free_entropy_tendsto_of_lt`). For every finite observation channel $K$,
`mutualInfo_le_entropy` proves $I(X; Y) \le H(X)$, so any subcritical entropy
bound caps learnable mutual information uniformly in time
(`mutualInfo_evolve_le_of_boundedEntropy`, `mutualInfo_evolve_le_of_lt`).

## 4. Semantic vs. raw criticality on `SingleErasing`

On `singleErasing Bool true true` ($\forall x,\, e x = e$ with second generator
$c$ and $m = \nu(e)$), the semantic critical curve is $p(2-m) = 1$. The unique
minimax point $(p^*, m^*) = (2-\sqrt{2}, 1 - 1/\sqrt{2})$ lies on $p(2-m) = 1$
with $p^* > 1/2$ (`pStar_bounds`, `pStar_mStar_critical`), balances both leaf
weights to $z^* = 3 - 2\sqrt{2}$ (`erasingWeight_pStar_mStar`), and strictly
beats every raw-critical/raw-subcritical grammar ($p \le 1/2$, per-leaf weight
$\le 1/6 < z^*$, `raw_subcritical_min_leaf_lt_zStar`) and every semantically
subcritical grammar ($p(2-m) < 1$, `semantic_subcritical_min_leaf_lt_zStar`,
`singleErasing_linear_gap`) by an exponential factor in target size.

## 5. Discovery work and subcritical margin mixtures

Under independent sampling from a subcritical binary PCFG over $k$ uniform leaf
symbols, expected total leaves generated to hit a size-$n$ target is
$\mathbb{E}_p[L] / \mu_p(t)$. `subcriticalWork_ge_exp` gives the lower bound
$\frac{p(1-p)}{1-2p}(4k)^n e^{n(1-2p)^2}$ for any fixed $p < 1/2$, whereas
near-critical Boltzmann tuning $p_n = (1 - 1/\sqrt{2n})/2$ achieves at most
$\sqrt{2n}(4k)^n$ (`boltzmannWork_le`, `boltzmann_exponential_separation`).

When target complexity $n$ is unknown, [MarginMixture](../Hstar/Diffusion/Quadratic/MarginMixture.lean)
constructs a discrete mixture over strictly subcritical grammars
$p_k = (1 - 2^{-(k+1)})/2$ with weights $1/((k+1)(k+2))$ (`ladderWeight_hasSum`).
Every component has bounded entropy (`ladder_component_boundedEntropy`), while
the mixture shell mass satisfies
$\mathrm{shellMass}(\mathrm{ladderMix}, S_n) \ge \frac{3}{8(\lfloor\log_4 n\rfloor + 3)^2}\frac{\mathrm{Cat}(n)}{4^n}$
(`ladderMix_shellMass_ge`), paying only $O(\log\log n)$ excess scale cost over
exact criticality.

## 6. Privileged interior points and 2D re-entrant geometry

Even within the codimension-1 critical curve $p(2-m) = 1$ of `SingleErasing`,
asymmetric reachability narrows the curve to unique interior points depending
on the target class ([PrivilegedPoints](../Hstar/Diffusion/Quadratic/PrivilegedPoints.lean)):

- **Uniform-shell minimax (`mStar = 1 - 1/√2`, `pStar = 2 - √2`):** uniquely
  minimizes worst-case per-leaf code length over all individual normal forms.
- **KL-reachability minimax (`mRegret = 1 - 1/√5`, `pRegret = (5 - √5)/4`):**
  uniquely minimizes the worst-case per-leaf KL divergence to all other
  critical grammars (`critReachRadius_strict_min`), achieving uniform radius
  $-\log((3-\sqrt{5})/2) = 2\log\varphi \approx 0.962$ nats/leaf
  (`critKLRate_lt_reachRadius`), whereas the converse reachability from
  boundary-near grammars diverges (`critKLRate_to_mRegret_unbounded`). The two
  points are strictly distinct (`mStar_lt_mRegret`).

Adding a second operation with two-sided top absorption (`e ⊔ y = x ⊔ e = e`,
join fraction $\theta \in [0, 1]$, top reset probability $m_0 \in (0, 1)$)
gives the exact 2D critical surface
([TwoOpCriticalSurface](../Hstar/Diffusion/Quadratic/TwoOpCriticalSurface.lean)):

$$
R = 1 \iff \frac{(2p - 1)\big(1 - p(1 + \theta^2)\big)}{p(1 + \theta)^2} = (1 - p) m_0.
$$

Unlike the single-operation curve, the supercritical region closes into a
bounded dome: at $\theta = 1$ every $p \in (0, 1)$ is subcritical
(`join_only_always_subcritical`), for every $\theta \in (0, 1]$ pushing
$p \ge 1/(1 + \theta^2)$ yields **re-entrant subcriticality**
(`twoOp_reentrant_subcritical`), and `twoOp_three_phase_ray` witnesses
subcritical $\to$ supercritical $\to$ re-entrant subcritical along the single
ray $\theta = 1/2, m_0 = 1/20$ at $p = 1/2, 13/20, 17/20$.

## Minimal 4-parameter `{S, K, J, APP}` simplex, knowledge gap, and the no-privileged-point theorem

For the minimal 4-parameter basis `{S, K, J, APP}` (3D simplex, 2D critical
triangle $\mathcal{C}$), four modules clarify what criticality actually singles
out — and prove that **there is no prior-free privileged single point inside
$\mathcal{C}$**:

- **No-privileged-point negative theorem and centroid circularity**
  (`Hstar/Diffusion/Quadratic/NoPrivilegedPoint.lean`):
  1. *Raw-syntax mutual incomparability:* `genKL_pos_of_ne` and
     `raw_no_privileged_point` prove that for any two distinct interior
     generator laws $g_1 \neq g_2$, both $D_{\mathrm{KL}}(g_1 \mathbin{\|} g_2) > 0$
     and $D_{\mathrm{KL}}(g_2 \mathbin{\|} g_1) > 0$.
  2. *Prior-dependence / circularity of single-point centroids:*
     `expectedGenKL_eq` proves the exact Bregman decomposition
     $\mathbb{E}_\pi[D_{\mathrm{KL}}(g \mathbin{\|} g')] =
     \mathbb{E}_\pi[D_{\mathrm{KL}}(g \mathbin{\|} \bar{g}_\pi)] +
     D_{\mathrm{KL}}(\bar{g}_\pi \mathbin{\|} g')$, and
     `every_interior_unique_centroid` proves that **every** interior point $g_0$
     is the unique Bayesian KL-centroid for a prior supported on the basis
     vertices ($\pi = g_0$). Calling any single centroid "privileged" therefore
     sneaks in an assumed prior or basis-dependent adversary set.
  3. *Quotient-level no-privileged-point theorem on `singleErasing`:*
     `singleErasing_lowerMass_eq_erasingWeight` identifies the exact limiting
     semantic probability on the quotient `singleErasing Bool true true` with
     `erasingWeight`, and `singleErasing_quotient_incomparable` proves that for
     **every** pair of distinct critical grammars $m_1 < m_2$, `G₁` beats `G₂`
     exponentially on the semantic normal-form family `cTree n` while `G₂` beats
     `G₁` exponentially on `eComb n`. Thus even after quotienting, no critical
     point dominates any other.
- **Knowledge-gap factorization** (`Hstar/Diffusion/Quadratic/QuotientGap.lean`):
  For any algebra homomorphism $q : M \to N$ (modeling
  $\mathrm{SKJ}/E_{\mathrm{known}} \xrightarrow{q_{\mathrm{gap}}} \mathrm{SKJ}/\mathcal{H}^*$),
  `entropy_evolve_gap` gives the exact chain rule
  $H(\mu_n^M) = H(\mu_n^N) + H(\mu_n^M \mid q)$, `BoundedEntropy.of_hom` proves
  subcriticality is preserved outward across unknown equations, and
  `klDiv_map_le` / `klDiv_evolve_hom_le` prove the data-processing inequality
  $D_{\mathrm{KL}}(q_* u \mathbin{\|} q_* v) \le D_{\mathrm{KL}}(u \mathbin{\|} v)$,
  upper-bounding Bayesian KL regret on the unknown quotient $\mathrm{SKJ}/\mathcal{H}^*$
  by KL regret on $\mathrm{SKJ}/E_{\mathrm{known}}$ or free syntax.
- **Linear single-point lower bound on `{S, K, J, APP}`**
  (`Hstar/Diffusion/Quadratic/SKJTrianglePrivilege.lean`):
  Under `K`-erasure (`K x y = x`) plus an abstract unknown-erasure gap
  $\delta \ge 0$, `kErasureRate_at_half_lt` pushes criticality into $p > 1/2$,
  where $p(1-p)$ is strictly decreasing (`p_mul_one_sub_strictAnti`), so the
  vertex branching ratio $r = (p_K(1-p_K)) / (p_{SJ}(1-p_{SJ})) < 1$.
  `triVertexMaxKL_ge_log_two_add_ratio` proves that **every** single critical
  point pays strictly positive linear worst-case KL redundancy
  $\ge \log(2 + r) > \log 2$ nats/leaf against the three vertices. The
  minimizer `triCentroidK`/`triCentroidSJ` ($g^*_K = r/(2+r) < 1/3$) is
  recorded only for that specific vertex-minimax objective and is not an
  intrinsically privileged point.
- **Mixtures vs. points (class-level separation)**
  (`Hstar/Diffusion/Quadratic/SimplexMixture.lean`):
  While no single prior on $\mathcal{C}$ is uniquely privileged either, the
  *equivalence class* of full-support mixtures over the 3D simplex drops
  worst-case regret from $\Omega(n)$ to $O(\log n)$, with the choice of prior
  affecting only $O(1)$ (or the $\log n$ prefactor). As one explicit closed-form
  representative, integrating out $p \in (0, 1)$ under $\mathrm{Beta}(1, 1)$ and
  $(g_S, g_K, g_J) \in \Delta_2$ under $\mathrm{Dirichlet}(1, 1, 1)$ gives
  `rbWeight` (`catalan_mul_betaTreeWeight_le_ladder`, total finite-tree mass
  $\ln 2 \le 1$), with uniform regret $\le \log(n(n+1)(n+2))$ across the entire
  3D simplex (`freeWeight_le_rbWeight`, `rbWeight_regret_le`,
  `rbWeight_fiber_dominance`). `bayesPosterior_log_ratio` and
  `bayesMix_negLog_le` give exact posterior concentration and predictive regret
  bounds for practical Bayesian estimation over a finite ensemble.

**Open semantic dichotomy on `SKJ / H*`:** On the open interior of $\mathcal{C}$
for `SKJ / H*`, the boundary edges are excluded prior-freely (each misses a
proper subalgebra: deterministic `{S, K}`, non-erasing `{S, J}`, or affine
`{K, J}`). Whether distinct *interior* critical grammars remain asymptotically
incomparable after quotienting by $\mathcal{H}^*$ (as in `singleErasing`) or
collapse up to a constant via Turing-complete self-interpretation remains open;
in neither case is there a prior-free uniquely privileged single point.

## Review

```sh
lake test
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.ShellRedundancy
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.MeanSizeEntropy
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.ExpMoment
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.InformationCapacity
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.SingleErasingRedundancy
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.BoltzmannWork
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.MarginMixture
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.PrivilegedPoints
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.TwoOpCriticalSurface
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.SKJTransfer
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.QuotientGap
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.SimplexMixture
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.SKJTrianglePrivilege
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.NoPrivilegedPoint
```
