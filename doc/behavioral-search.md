# Behavioral distance and local search

## Closed probes and the approximation order

The SKJ calculus has a substitution combinator (S), a constant
combinator (K), a join combinator (J), and application. Its concrete
observation quotient (H^*) identifies closed terms with the same
contextual solvability behavior. Write (xsqsubseteq y) when every
convergent observation of (x) also converges on (y), and (xsqcup u)
for the least upper bound implemented by (J). The bottom behavior
(ot) diverges in every argument stack. The behavior TOP converges in
every argument stack.

A closed probe (c) accepts (x) when (c,x) converges, equivalently
when the application has behavior other than (ot). Every finite
argument-stack test from the context lemma has a closed probe
representative. Let (p(c)=w(c)/Z), where (w(c)) multiplies all
production weights of the probabilistic context-free grammar (PCFG)
along the raw syntax tree of (c), and (Z=sum_c w(c)). Write (a) for
the positive application weight and (ell) for the sum of the three
positive leaf weights. The prior exists for (4aellle1) and gives
positive mass to every finite term.

The directional distance (d_+(x,y)) is the mass of probes accepting
(x) and rejecting (y). It vanishes exactly when (xsqsubseteq y).
The symmetric distance (d(x,y)=d_+(x,y)+d_+(y,x)) is a metric bounded
by one. Its diameter is (d(ot,mathrm{TOP})), at least the prior mass
of the identity combinator. Every probe that separates two behaviors
also separates these two endpoints.
[BehavioralMetric.lean](../Hstar/Diffusion/BehavioralMetric.lean) · [BehavioralEnergy.lean](../Hstar/Diffusion/BehavioralEnergy.lean)

## Finite patches and nonlinear observations

If (xsqsubseteq zsqsubseteq y), then
(d(x,y)=d(z,y)+d_+(z,x)). A patch (usqsubseteq y) gives
(z=xsqcup usqsubseteq y), introduces zero false positives relative
to (y), and preserves all old successes. Its improvement is the
mass of probes accepting (u) and rejecting (x), plus the mass of
probes accepting the join while rejecting both alternatives. The
second term detects nonlinear use of the input. For example, the
Church pairs ((I,ot)) and ((ot,I)), where (I) is identity,
admit a probe that tests the first field applied to the second. It
succeeds only on the join. With the join as target this is a strict
bonus. With the second pair as target it adds a false positive.
[BehavioralPatching.lean](../Hstar/Diffusion/BehavioralPatching.lean) · [UniversalAdditivity.lean](../Hstar/UniversalAdditivity.lean)

Given any missing probe, Böhm cover supplies one finite normal tree
below the target on which the probe succeeds. The same tree supplies
every use of the input. Joining the tree gives a gain at least (p(c))
for that probe (c), including when (c) is chosen to minimize raw
application count among the distinguishing probes. Covering successive
finite syntax slices by such patches gives an increasing sequence
converging to the target in the metric. The tail of the probe prior
bounds the residual after each slice. The proof gives a sequence
using the true convergence labels of the target.
For a source with (m) applications and a compiled patch with (s)
applications, the raw join has (m+s+2) applications. An explicit
selector realizes that semantic move as a single leaf edit between
two representatives with (2m+s+7) applications each. In the
join-free substitution-and-constant fragment, the two sequential
implementations of Boolean disjunction have no pure implementation
above both that still computes disjunction. Join supplies a greatest
implementation in the full calculus.
[BehavioralPatching.lean](../Hstar/Diffusion/BehavioralPatching.lean) · [BoolTables.lean](../Hstar/BoolTables.lean)

## A lower bound for bounded probes and patches

Start with (ot) and repeatedly build a Church pair whose first field
is TOP and whose second field is the preceding tree. These are finite
normal trees with a strict order at each step. A fixed closed probe
can switch from failure to success at most once along this chain.
A fixed candidate patch can first become below the target at most
once. For finite probe and patch lists of sizes (M) and (N), some
edge among the first (M+N+1) is invisible to all listed probes and
admits no strictly improving sound patch from the patch list.

For any application cutoff (k), there are consecutive trees of
strictly positive distance on which every probe of size at most
(k) agrees, and every sound patch of size at most (k) leaves the
source unchanged. Their distance is bounded by the prior mass of
programs with at least (k+1) applications. More generally that
tail at size (j) is at most
((2ell/Z)(4aell)^j), exponential in (j) when (4aell<1).
The exponent is in the raw syntax budget. The depth of the selected
tree depends on the size of the finite lists in the threshold argument.

A statistical query is an expected value under a fresh grammar
probe and its acceptance bit. For any query valued in ([0,1]),
the expectation gap between two behaviors is at most their distance.
Consequently, for the hard adjacent pair, a tolerance at least the
distance permits a common answer to each such query. This is a
limitation for the fixed grammar distribution and size-bounded
patches. Rates for arbitrary adaptive probe distributions or in the
Böhm depth of every target remain open.
[BehavioralDepth.lean](../Hstar/Diffusion/BehavioralDepth.lean)

## Diffusion, loss and extraction

On a finite reversible chain, the mean stationary one-step behavioral
distance equals twice the sum of the Dirichlet energies of the
convergence bits scaled by (sqrt{p(c)}). This quantity is preserved
by a quotient when the observation factors through the class map.
Arbitrarily deep single-leaf edits can attain the full diameter, by
placing a selector at increasing depth. In the complete countable
grammar walk, the aggregate stationary contribution from edits at
depth at least (n) is at most the diameter times the prior mass
of terms with at least (n) applications. Each individual proposal
at that depth has probability at most (1/(2(n+1))). The aggregate
bound becomes exponential in (n) for the subcritical grammar.
[BehavioralEnergy.lean](../Hstar/Diffusion/BehavioralEnergy.lean)

For costs (eta_+) and (eta_-), define the loss
(L(x)=eta_+ d_+(x,y)+eta_-d_+(y,x)) relative to target (y).
On an increasing move, the loss change is (eta_+) times the mass
of newly introduced false positives minus (eta_-) times the mass
of newly covered target probes. Below (y) the first mass vanishes
and any strict move lowers the loss when (eta_->0). Metropolis
tilting by (exp(-L)) leaves the original transition probability of
each distinct downhill move intact. The tilted stationary flow still
depends on the likelihood at the source and on the original flow.

For a simple covered path in a finite quotient, let (b_i>0) be the
certified tilted flow on its (i)-th edge. The capacity from the first
vertex to a target set containing the last vertex is at least
((sum_i b_i^{-1})^{-1}). When the finite chain admits a mean hitting
solution for this target set, the first vertex's mean hitting time is
at most (sum_i b_i^{-1}). The selector certificate for each edge
uses two raw representatives, one from each class. If they have
grammar weights (w(u)) and (w(v)), the original flow certificate
is proportional to (w(u)w(v)/(m_u+m_v+6)), where (m_u,m_v) are
their application counts. The normalization and selector production
weights are fixed by the finite syntax space. Any representatives
that increase both weights and decrease both sizes strengthen this
certificate, provided the new wrappers are present. Thus an
equivalence graph (E-graph) can improve the bound by proving the
class equalities and exposing better representatives. The existence
of a semantic path alone supplies no uniform lower bound on its
flow. Global posterior mixing still needs a chain-wide inequality.
[BehavioralSearch.lean](../Hstar/Diffusion/BehavioralSearch.lean) · [PathCapacity.lean](../Hstar/Markov/PathCapacity.lean)

## Probe-side join group testing vs. passive SQ hardness

Joining probes on the left-hand side (`probeJoin c1 c2`) gives exact
disjunction `lhsAccepts (probeJoin c1 c2) x ↔ lhsAccepts c1 x ∨ lhsAccepts c2 x`
with zero nonlinear cross-talk (`lhsAccepts_probeJoin`), lifting to balanced
binary pools of \(2^m\) probes (`lhsAccepts_binaryPool`). Adaptive `J`-pooled
bisection (`adaptiveBisect`) therefore locates an accepting probe among \(2^m\)
candidates in exactly \(m\) evaluations (`adaptiveBisect_correct`). In
particular, while passive fixed-grammar statistical queries suffer an
exponential \((4 a l)^{k+1}\) barrier on hard `nestedPair` edges, explicit
linear-size probes (`nestedPairProbe n`, with \(11n + 5\) applications) and
adaptive `J`-pooled bisection separate them exponentially
(`lhsAccepts_nestedPairProbe`, `passive_sq_barrier_vs_adaptive_bisection`).
[ProbeGroupTesting.lean](../Hstar/Diffusion/ProbeGroupTesting.lean)

## Reproduction

```sh
lake test
for module in Hstar.Diffusion.BehavioralMetric Hstar.Diffusion.BehavioralPatching \
    Hstar.Diffusion.BehavioralDepth Hstar.Diffusion.BehavioralEnergy \
    Hstar.Diffusion.BehavioralSearch Hstar.Diffusion.ProbeGroupTesting \
    Hstar.Diffusion.AsymmetricWindow Hstar.Markov.PathCapacity
do
    lake env leanchecker --fresh "$module" || exit
done
```

The behavioral section of [Test/Headlines.lean](../Test/Headlines.lean)
pins the statements and axiom lists. Replay uses Lean's kernel.

## Asymmetric loss on a three-state path

Put the least behavior at the start, the greatest behavior at the
bridge, and the constant combinator at the target. The constant
combinator returns its first argument. Assign base masses \(1/16\),
\(14/16\), and \(1/16\), and use symmetric flow \(1/32\) on each path
edge. A common penalty of \(\log 2\) for false-positive and missed
observations leaves the bridge a stationary majority.

Let \(b\) be the bridge loss and \(s\) the start loss. Set the penalty
for false positives to \(b\) divided by the bridge's directed distance
to the target, and the penalty for misses to \(s\) divided by the
target's directed distance to the start. Both distances are positive.
The verified window is \(\log 32\le b\le s-\log 4\). For example, at
\(s=\log 256\), every bridge loss from \(\log 32\) to \(\log 64\)
works. This tilt gives the target a stationary majority, keeps the
original transition into the bridge, and reduces the chance of returning
from it. Its probability of hitting the target by step three strictly
exceeds that for the symmetric tilt. The hard soundness restriction
removes the bridge and the target is unreachable from the start at
every finite horizon.
[Checked asymmetric example](../Hstar/Diffusion/AsymmetricWindow.lean)
