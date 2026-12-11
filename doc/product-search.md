# Product chains and compositional search

## Dirichlet comparison

For finite reversible chains with the same stationary law, if the second
energy bounds the first energy multiplied by a nonnegative constant, the
same comparison holds for the spectral gap and the log-Sobolev constant.
Canonical paths provide one certificate for the energy comparison. For
each ordered pair of states, choose a path from its first state to its
second. The charge to an edge is the path length times its number of
traversals by that path. Sum these charges weighted by the first chain's
stationary flows. The comparison follows when the resulting edge loads,
multiplied by the comparison constant, lie below the second chain's
flows. [Lean comparison and path bound](../Hstar/Markov/Comparison.lean)

## Behavioral patching and search

Closed convergence probes give a prior-weighted metric on the concrete
observation quotient. Below a target, joining a finite Böhm
approximant is a zero-regression update. A nested Church-pair family
gives a size-budget obstruction for both distinguishing probes and
sound patches. The selector witnesses turn any covered downhill
semantic path into a capacity bound for a finite tilted quotient.
[Behavioral metric, bounds and Lean entry points](behavioral-search.md)

## Compression-oracle search

A sound representative refresh repairs within-class mixing. Explicit
discarded-argument examples separate the hitting times of the local
leaf walk and the refreshed walk, including a likelihood-tilted
regime with a stationary target majority. The compression notes also
give selector bounds for weight and size slack, finite-sample lookup
fits, and the cost threshold in a renewal model.
[Compression-oracle proofs](compression-search.md)

## Decision-only guidance

Normalized Doob twists give two-sided stability on the exact positive
support. On a finite SKJ join, deductive bottom pruning and biased branch
choice together give constant success in a regime where either method
alone has arbitrarily small success. Forced propagation contracts out
of the path likelihood product.
[Normalized twists and decision-only search](decision-guidance.md)

## Finite spectral-gap decomposition

For a finite reversible chain, the restriction to a fiber of a surjective
class map uses the conditional stationary law and rejects exits. The
raw variance equals the quotient variance of the conditional means plus
the quotient-weighted mean of the restricted variances. The raw energy
equals the mean restricted energy plus the energy on cross-class edges.
[Lean variance and energy identities](../Hstar/Markov/Decomposition.lean)

Let \(\lambda_Q>0\) be a lower bound for the quotient gap,
\(\lambda_R>0\) a common lower bound for all restricted gaps, and
\(\gamma\) the maximum, over raw states, of the one-step probability
of leaving the current fiber. The checked Jerrum–Son–Tetali–Vigoda
lower bound for the raw gap is

\[
  \min\left\{\frac{\lambda_Q}{3},
             \frac{\lambda_Q\lambda_R}{3\gamma+\lambda_Q}\right\}.
\]

The proof bounds the squared difference of class means along each
crossing edge by three times the sum of the squared change across the
edge and the two squared deviations from the class means. The exit
probability weights those deviations. A fiber of a raw leaf-edit walk
that contains two application counts has gap zero, since every move
preserves the count. Hence its worst restricted gap is zero.
[Lean decomposition bound](../Hstar/Markov/Decomposition.lean) · [Lean application-count obstruction](../Hstar/Diffusion/LeafWalk.lean) · [Decomposition theorem](https://projecteuclid.org/journals/annals-of-applied-probability/volume-14/issue-4/Elementary-bounds-on-Poincar%C3%A9-and-log-Sobolev-constants-for-decomposable/10.1214/105051604000000639.pdf#page=5)

In the two-class bridge lift, each class has an ordinary and a bridge
representative. Let \(\varepsilon\) be the conditional mass of the
bridge, \(s\) the within-class refresh rate, and \(t\) the crossing
probability at a bridge. For \(0<\varepsilon<1\) and positive rates with \(s+t\le 1\), the
quotient gap is \(2\varepsilon t\), the worst restricted gap is \(s\),
and the maximum exit probability is \(t\). The raw gap obeys

\[
  \min\left\{\frac{2\varepsilon t}{3},
             \frac{2\varepsilon s}{3+2\varepsilon}\right\}
      \leq \text{raw gap} \leq \varepsilon s .
\]

For \(t>1/2\) the upper bound is strictly below the product of the
quotient and restricted gaps, even with positive within-class mixing.
The geometric extraction quotient at discount \(r\) is recovered exactly
by taking \(t=3/4\) and \(\varepsilon=4r(1-r)/3\), with
\(0<r<1\) and \(0<s\le 1/4\). The refresh models moving between
representatives of different sizes within one class.
[Lean bridge bounds and geometric lift](../Hstar/Diffusion/ExtractionBridge.lean)

## Independent coordinates and tests

A random-coordinate step chooses one coordinate and runs its chain while
holding the others fixed. Its stationary law is the product of the
coordinate stationary laws. The product Dirichlet energy is the sum of
the mean energies across coordinate fibers, weighted by the selection
probabilities. Variance and entropy under the product law are bounded by
the sum of the corresponding mean conditional variances and entropies.
Consequently, if every one of `k` coordinate chains has a given nonnegative
lower bound, the uniformly selected product chain has that bound divided
by `k`. This holds for both the spectral gap and the log-Sobolev constant.
[Variance bound](../Hstar/Markov/Product.lean) · [Entropy bound](../Hstar/Markov/ProductEntropy.lean)

Metropolis reweighting by a product of coordinate weights commutes with
taking the random-coordinate chain. In particular, conditioning on a
product of passing sets yields the product of the individually conditioned
chains with the original coordinate selection probabilities. For any positive
number of uniformly selected coordinates, `reweightOn_uniformProduct_tests`
gives this identity for the product of their test indicators. Applying the
product bounds uses lower bounds for the **conditioned** coordinate chains.
[Rectangular conditioning](../Hstar/Markov/ProductCondition.lean)

## Program witnesses

A nested Church pair is a tuple represented by functions that pass their
fields to a selector. The single-leaf selector edit can be placed inside
one slot. The two resulting raw programs reduce to the two tuples that
differ in that slot, and the sibling terms are identical in both witnesses.
For a finite quotient, lower bounds on the flows of these witnesses give
an energy comparison with a product reference chain. Variational comparison
then applies when their stationary laws agree. The witness flow hypothesis
accounts for the cost in probability of extracting a representative that
exposes the edit. [Lean slot witnesses and energy comparison](../Hstar/Diffusion/CompositionalWalk.lean)

A path of raw leaf edits preserves the application count, so two raw programs
with different counts cannot reach one another by those edits alone.
[Application-count invariant](../Hstar/Diffusion/CompositionalWalk.lean)

## A comparison with independent restart

In the checked finite model, let `k` independent fair bits represent tests and let one
additional fair bit determine success. Condition on all test bits being
true. An independent redraw of all bits is rejected unless the test bits
are still true, so from the unsuccessful state the one-step success rate
is `2^(-(k+1))`. A uniform coordinate update instead changes to success
with probability `1/(2(k+1))`. The two mean hitting times are the reciprocals
of these probabilities. The general identity allows an arbitrary test state
and arbitrary target in the free coordinate. An arbitrary flow lower bound
provides only a lower estimate on the conditioned rate. Rare targets can
have large hitting times even in chains with a large gap.
[Exact hitting-time comparison](../Hstar/Diffusion/ProductSearchExample.lean)

The same rates hold for a constructed walk on Church tuple representatives.
An oriented product edge has its stationary flow as mass. Reversing an edge
between distinct tuples edits one leaf in the changing slot and leaves the
other slots verbatim. The
contextual quotient forgets the orientation label and returns the source
tuple. Its kernel is exactly the product kernel, and after retaining `k`
tests it has gap at least `1/(k+1)`. The raw representatives are labelled
by oriented edges and their masses are chosen for this construction. For
the two direct tuple encodings, a path of leaf edits alone cannot connect
the two free-bit values because their application counts differ.
[Oriented edge chain](../Hstar/Markov/EdgeLift.lean) · [Church tuple realization and separation](../Hstar/Diffusion/ChurchProductWalk.lean)

## Grammar-weighted tuple slice

Put a selector around the same two bit arguments in each field. The two
selector variants differ by one leaf, and their reductions give the two bit
values. Each tuple in this finite slice is one distinct raw term, and the
terms denote distinct behaviors. If the grammar assigns equal weights to
the primitive symbols `S` and `K`, all these terms have equal grammar
weight. For example, the application rule and each of the three leaf rules
can have probability `1/4`.

Let `L` be the number of possible leaf replacements in any of these
terms. The grammar-weighted walk on the slice dominates the fair
coordinate chain in Dirichlet energy by the factor `2(k+1)/L` for
`k` test fields and one free field. Since `L` is linear in `k`, this
factor stays bounded away from zero. After conditioning on all tests
passing, the free bit flips with probability exactly `1/L`. The mean
hitting times are `L` for the leaf walk and `2^(k+1)` for independent
redraw. The conditioned spectral gap is at least `2/L` and the
log-Sobolev constant is at least `2/(L(10 + 16 log 2))`.

This finite family retains exactly the wrapped tuple representatives.
Adding other terms to a syntax space raises a separate question about
the fraction of each class's mass carried by the editable representatives.
For an individual slot edit, the common sibling context cancels relative
to the mass of the unwrapped source. If eligible representatives carry
at least a fraction `ρ` of the source class mass, distinct witness edges
can be summed for a bound linear in `ρ`. The per-witness coefficient
includes the second argument, the selector productions, and the leaf
selection denominator.
[Grammar-weighted tuple theorem](../Hstar/Diffusion/PCFGProductWalk.lean)

## Mixing bounds

Write `a` for a nonnegative lower bound on the spectral gap. For `n`
half-lazy steps, the variance contracts by at most `exp(-a n / 2)` when
`a ≤ 2`. A half-lazy step chooses with equal probabilities to hold or
run the original transition. Using a lower bound `a` on the log-Sobolev
constant in place of the gap gives the same exponential upper bound on
relative entropy. In particular, squared total variation from a point
of stationary mass `p_x` is at most `exp(-a n / 2) log(1/p_x)`.
[Variance estimate](../Hstar/Markov/Mixing.lean) · [Entropy and total variation](../Hstar/Markov/EntropyDecay.lean)

If every atom has mass at least `p > 0` and the flow between distinct
states `x` and `y` is at least `δ π(x) π(y)`, where `π` is the stationary
law, then the log-Sobolev constant is at least `δ / (10 + 16 log(1/p))`.
This gives a logarithmic bound in the minimum atom mass with explicit
constants. In the entropy estimate the initial factor contributes a
double logarithm to the step count at a fixed log-Sobolev rate. The rate
obtained from the flow comparison also depends on `p`.
[Complete-graph comparison](../Hstar/Markov/Mixing.lean)

## Finite observable quotients and probes

A definable closure sends each behavior in a finite input family to a
fixed point of the closure. The chain on the represented image inherits
quotient monotonicity. A three-state example realizes the two Boolean-cast
fibers on join, TOP, and bottom. The original gap is at most `3/16` and
the quotient gap is at least `3/4`. From stationarity, the mean time to
the bottom fiber drops from `16/3` to `8/3`. After one step, either quotient
start is within `1/4` of stationarity in total variation, while the raw
start at join is still farther away.
[Closure quotient and strict example](../Hstar/Diffusion/ClosureQuotient.lean)

Solvability after applying a finite argument list gives one coordinate of
an observational feature map. Strictly positive probe weights make the
feature map injective on completed behaviors. With summable nonnegative
weights, the feature inner products form a positive semidefinite kernel.
[Observational kernel](../Hstar/Diffusion/ObservationalKernel.lean)

## Countable syntax and extraction cost

Write `a` for the application weight and `l` for the sum of the leaf
weights. The total weight `Z` of all finite terms satisfies `Z = l + a Z²`
when `4 a l ≤ 1`, including equality. Bounding the sum over each depth by
`2l` proves summability without an enumeration formula. The normalized
raw leaf walk has a bounded positive-variance function of zero energy.
The indicator of zero application nodes is invariant under every raw
edit. The pushforward grammar law has total mass one, and selector
witnesses give strictly positive conductance between every pair of
term-represented contextual behaviors. Deciding the infinite-space
gap requires estimates on the flow out of sets of behaviors.
[Countable grammar](../Hstar/Diffusion/PCFG.lean) · [Contextual conductance](../Hstar/Diffusion/PCFGQuotient.lean)

In a two-class model with one representative per positive size, let
`r = exp(-β)` be the discount per size unit at inverse temperature `β`.
Only the size-two representative enables a class change. The mean size
is `1/(1-r)` and the spectral gap of the two-class chain is `2r(1-r)`.
The ratio is `2r(1-r)^2`. It vanishes at both ends of the temperature
range, and the unique optimum is `β = log 3`. Finite truncations converge
to this ratio at each fixed interior temperature. A fixed finite syntax
space has a uniform law at `β = 0`, so this example's hot-limit cost comes
from the unbounded family of representatives.
[Extraction temperature](../Hstar/Diffusion/ExtractionTemperature.lean)

A numerical run on a frozen 2,047-class graph retained the canonical
terms and single leaf replacements that simplified to a represented
class. It found 502 connected components. The largest had 1,518 classes,
and its gap divided by mean syntax size was largest at `β = 0` on the
grid from 0 to 2 in increments of 0.1. The numerical result concerns
the sampled representative set and its mutation alphabet.

## Shared-context conductance and mean leaf count

For a one-hole applicative context \(C[\cdot]\), let \(w(C)\) be the
product of production weights outside the hole. Then \(w(C[u])=w(C)w(u)\)
for every term \(u\). Let \(L(u)\) be the leaf count of \(u\), and
let \(L(C)\) count leaves outside the hole. A single-leaf selector edit
under the context gives a quotient-flow lower bound

\[
  \frac{\kappa}{2Z\bigl(L(C)+L(u)+L(v)+4\bigr)}
    \,w(C)w(u)w(v),
\]

where \(Z\) is the full grammar partition function and \(\kappa\) is
the smaller production multiplier of the two selector wrappers.
Independent redraw of the two chosen raw representatives has flow
equal to the product of their masses. That product pays \(w(C)\)
twice, so the lower bound relative to it gains a factor \(1/w(C)\).
For redraw of entire semantic classes the bound also includes the
conditional probabilities of extracting those two representatives.
The class priors sum over every representative in the fiber.
[Lean shared-context and redraw bounds](../Hstar/Diffusion/SharedContextConductance.lean)

Let \(a\) be the application-production weight and \(\ell\) the sum of
the three leaf-production weights. For the normalizable range
\(4a\ell\le 1\), the first leaf moment is finite exactly when
\(4a\ell<1\). At equality the partition function stays finite while the
first moment diverges. The proof uses a first-moment recurrence on finite
depth bounds and passes to the limit under the hypothesis of summability.
[Lean first-moment threshold](../Hstar/Diffusion/PCFG.lean)

The raw infinite leaf walk has gap zero throughout this range because
leaf edits preserve size. On the contextual quotient, suppose each leaf
rings at rate one and chooses uniformly between its two other labels.
The selector wrappers for all ordered pairs of terms give distinct
edges, so summing their conductances yields a Poincaré constant at least
\(\kappa Z/2\), with \(\kappa\) and \(Z\) as above. This includes the
critical grammar with infinite mean leaf count. The energy uses a
nonnegative extended sum, so the variational bound also covers
test functions of infinite energy.

For the term clock, one proposal is made per unit time and each of the
\(2L\) alternatives is equiprobable. Let \(N\) be a cutoff on the sum of
the two argument application counts, and let \(T_N\) be the probability
that this sum exceeds \(N\) for two independent draws from the grammar.
The coefficient is \(c_N=\kappa Z/[2(N+6)]\). If \(D\) bounds the
squared difference of a test function on any pair of terms, then
\(c_N V \le E + c_N T_N D\), where \(V\) is the stationary variance
and \(E\) is the Dirichlet energy, both in the same ordered-pair
normalization. The tail tends to zero, including at criticality, and
at cutoff \(N=2k\) it is at most \((4\ell/Z)(4a\ell)^{k+1}\),
which decays geometrically below criticality. If every representative
of a class has at least \(m\) leaves, the term-clock exit conductance is
bounded above by the corresponding leaf-clock conductance divided by
\(m\). The global term-clock gap and the existence of semantic classes with
vanishing normalized exit conductance remain open.
[Checked quotient clock comparison](../Hstar/Diffusion/PCFGClock.lean)

## Resistance and observation cuts

A potential with value one on the source and zero on the sink minimizes
energy when it is harmonic elsewhere. Capacity is that minimum. For
positive capacity, its reciprocal is the minimum dissipation of a unit
current between the two sets. Quotienting decreases resistance between
the corresponding inverse images. For a single source, reciprocal
capacity bounds the point-to-set mean hitting time. With singleton
electrodes, it equals the sum of the two opposite mean hitting times.
[Finite resistance](../Hstar/Markov/Resistance.lean)

For a probe of weight `w`, the probe's energy is `w/2` times the directed
stationary flow crossing its solvability cut. This flow can be computed
on raw states observed through the quotient map. The stationary mean
of the uncentered one-step squared probe displacement is twice the
Dirichlet energy.
[Probe energy](../Hstar/Diffusion/ProbeEnergy.lean)

## Recursive jump moments

The augmented raw moment matrix records jump rate, unnormalized drift,
and the uncentered second moment. Each child Jacobian transfers its
moments by congruence. Starting at zero, nonnegative weighted transfers
and a positive-semidefinite base preserve positive semidefiniteness.
A contractive iterate of the affine update gives a unique fixed point
and convergence of the whole sequence. If the spectral radius of the
complexified linear transfer is less than one, Gelfand's formula supplies
a contractive iterate.
[Spectral convergence](../Hstar/Diffusion/ComplianceSpectrum.lean)

For a scalar observable the carré du champ is half the uncentered
second moment. Its value on the quotient is the conditional raw value
on the source fiber for the lifted observable. Conditional jump variance
uses the jump rate and the drift too. Twice the carré du champ equals
the jump rate times the sum of the conditional variance and squared
conditional mean displacement.
[Raw jump moments](../Hstar/Diffusion/ComplianceJet.lean)

## Review

```sh
lake test
lake env leanchecker --fresh Hstar.Markov.Comparison
lake env leanchecker --fresh Hstar.Markov.Decomposition
lake env leanchecker --fresh Hstar.Diffusion.LeafWalk
lake env leanchecker --fresh Hstar.Markov.Product
lake env leanchecker --fresh Hstar.Markov.ProductEntropy
lake env leanchecker --fresh Hstar.Markov.ProductCondition
lake env leanchecker --fresh Hstar.Diffusion.CompositionalWalk
lake env leanchecker --fresh Hstar.Diffusion.ProductSearchExample
lake env leanchecker --fresh Hstar.Markov.EdgeLift
lake env leanchecker --fresh Hstar.Diffusion.ChurchProductWalk
lake env leanchecker --fresh Hstar.Diffusion.PCFGProductWalk
lake env leanchecker --fresh Hstar.Markov.Mixing
lake env leanchecker --fresh Hstar.Markov.EntropyDecay
lake env leanchecker --fresh Hstar.Diffusion.ClosureQuotient
lake env leanchecker --fresh Hstar.Diffusion.ObservationalKernel
lake env leanchecker --fresh Hstar.Diffusion.PCFG
lake env leanchecker --fresh Hstar.Diffusion.PCFGQuotient
lake env leanchecker --fresh Hstar.Diffusion.PCFGClock
lake env leanchecker --fresh Hstar.Diffusion.SharedContextConductance
lake env leanchecker --fresh Hstar.Diffusion.ExtractionTemperature
lake env leanchecker --fresh Hstar.Diffusion.ExtractionBridge
lake env leanchecker --fresh Hstar.Markov.Resistance
lake env leanchecker --fresh Hstar.Diffusion.ProbeEnergy
lake env leanchecker --fresh Hstar.Diffusion.ComplianceJet
lake env leanchecker --fresh Hstar.Diffusion.ComplianceSpectrum
```
