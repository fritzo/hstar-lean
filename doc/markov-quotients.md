# Finite reversible Markov quotients

A finite reversible chain has positive stationary mass \(p(x)\) at each state
\(x\) and transition probability \(K(x,y)\) from \(x\) to \(y\). Its
stationary flow \(c(x,y)=p(x)K(x,y)\) is symmetric. A surjection \(q\) sends
each state to its class. The quotient sums the masses and flows over the
fibers of \(q\). From a class, one step draws a fresh state according to \(p\)
conditional on that class, takes one step of \(K\), and returns the resulting
class. This describes, for example, a walk that samples an expression from an
equivalence class, edits it, and classifies the result.

`ReversibleChain.quotient_kernel` gives this transition formula. The quotient
is itself a `ReversibleChain`. `quotient_comp` identifies successive quotients
with the quotient by the composite surjection. An idempotent map gives a
quotient with its fixed points as states. [Lean construction](../Hstar/Markov/Quotient.lean)

## Energy and target discovery

The Dirichlet form of two real functions \(f\) and \(g\) is

\[
  \mathcal E(f,g)=\frac12\sum_{x,y}c(x,y)(f(x)-f(y))(g(x)-g(y)).
\]

The sum is over ordered state pairs, and the energy of \(f\) is
\(\mathcal E(f,f)\). `quotient_dirichlet` equates the quotient form with the
original form on functions pulled back along \(q\).
[Lean energy identity](../Hstar/Markov/Quotient.lean)

For a behavior observed through the class map, the stationary mean
distance between consecutive states is unchanged by quotienting. It is
twice the sum of Dirichlet energies of convergence bits weighted by
the square roots of their probe probabilities. A path with certified
positive flows also gives a lower bound on capacity through the
sum of reciprocal edge flows.
[Behavioral displacement and tilted search](behavioral-search.md)

An irreversible expand-compress update preserves the quotient transition
law when it is independent of the choice of representative. On the raw
space, conditional extraction gives a reversible alternative and a
uniform within-fiber spectral-gap certificate.
[Compression, posterior entropy, and counterexamples](compression-search.md)

## Mixing constants

The variational spectral gap is the infimum of energy divided by stationary
variance over functions of positive variance. The Diaconis–Saloff-Coste
log-Sobolev constant here uses energy divided by the stationary entropy of
the squared function, over functions of positive entropy. With \(m\) the
stationary mean of \(f^2\), this entropy is the stationary mean of
\(f^2\log(f^2)\) minus \(m\log(m)\), using natural logarithms and setting the
product to zero at zero. An empty family of ratios has infimum positive
infinity, which covers a quotient with just one class.

`quotient_variance` and `quotient_entropy` give exact preservation under
pullback. Thus every admissible quotient ratio is an original ratio, and the
quotient infimum is at least as large. Via `quotient_comp` this comparison
holds at each step of a sequence of surjections. The fixed-point quotient of
an idempotent map gives the same inequalities. [Lean statements](../Hstar/Markov/Constants.lean)

## Class weights and conditioning

Give each state a nonnegative weight \(w(x)\), and let \(Z\) be the
stationary mean of \(w\). When \(Z>0\), the reweighted chain lives on
the positive support of \(w\) and has mass \(p(x)w(x)/Z\) at \(x\).
Its off-diagonal flow from \(x\) to \(y\) is
\(c(x,y)\min(w(x),w(y))/Z\). This is the Metropolis correction of
the original reversible proposal. A proposed move between distinct
states of positive weight is accepted with probability
\(\min(1,w(y)/w(x))\). Rejected moves hold in place.

When the weight depends only on the class, the minimum weight factors
out of the off-diagonal fiber sums. The new masses and off-diagonal flows
agree in either order, and row sums determine the diagonal. The Lean
theorem `quotient_reweightOn` proves equality of the chains, including
holding probabilities. `quotient_tilt` uses weight \(\exp(-\ell)\) for a
real loss \(\ell\) on classes. `quotient_condition` keeps only the passing
classes and their raw representatives and rejects proposed exits.
[Lean reweighting and commutation](../Hstar/Markov/Tilt.lean)

If the original flow is bounded below by \(\delta\) times the product
of stationary masses, reweighting preserves such a bound with coefficient
\(\delta Z/M\), where \(M>0\) bounds the weight above. In particular, for
hard conditioning \(M=1\) and \(Z\) is the original stationary mass of
the passing set. The variance and entropy comparisons apply to the two
reweighted chains. The hitting-time comparison applies when both
first-step systems have solutions. [Lean coefficient bound](../Hstar/Markov/Tilt.lean)

## Modified log-Sobolev and continuous-time relative entropy

For a density \(f\) with respect to the stationary law \(p\), use
\(\operatorname{Ent}_p(f)=\mathbb E_p[f\log f]-
\mathbb E_p[f]\log\mathbb E_p[f]\), with zero contribution at \(f=0\).
For a probability density, this is the Kullback–Leibler divergence
from the law with mass \(p(x)f(x)\) to \(p\). All logarithms are natural.
For positive \(f\), the entropy production is
\(\mathcal E(f,\log f)\). Write \(\rho_0\) for the infimum of production
divided by twice the entropy over positive \(f\) with positive entropy.
If \(\alpha\) is the standard log-Sobolev constant used here and
\(\lambda\) is the spectral gap, then \(2\alpha\le\rho_0\le\lambda\).
[Lean hierarchy](../Hstar/Markov/MLSI.lean) · [Bobkov–Tetali](https://www-users.cse.umn.edu/~bobko001/papers/2006_JTP_BT_Modified.pdf)

Quotienting increases \(\rho_0\). Metropolis reweighting by a positive
likelihood between \(m\) and \(M\) preserves at least \(m/M\) times
the original constant. This uses the variational entropy cost
\(f\log(f/c)-f+c\), minimized in stationary expectation at the positive
scalar \(c=\mathbb E_p[f]\). If every off-diagonal stationary flow is at
least \(\delta p(x)p(y)\), the modified constant is at least
\(\delta/2\), independently of the smallest stationary mass.
[Lean comparisons and independent-redraw bound](../Hstar/Markov/MLSI.lean)

For continuous time, write \(P_t=\exp(t(K-I))\), where \(K\) is the
transition operator and \(I\) is the identity. At strictly positive
densities the entropy derivative is
\(-\mathcal E(P_tf,\log P_tf)\). For any nonnegative initial density,
including one with zeros, the entropy at time \(t\ge 0\) is bounded
by the initial entropy times \(\exp(-2\rho t)\) for every certified
lower bound \(\rho\ge 0\) on \(\rho_0\). The discrete-time distinction
already appears on the two-state deterministic flip. Its modified
constant is at least one, and a positive nonconstant density retains
its entropy after one step.
[Lean semigroup, entropy decay and flip example](../Hstar/Markov/BayesError.lean)

From a point start \(x\), the initial divergence is
\(\log(1/p(x))\). A positive certified rate \(\rho\) gives time
\(\log(\max\{1,\log(1/p(x))/\varepsilon\})/(2\rho)\) for tolerance
\(\varepsilon>0\). For a bounded observable, the checked
total-variation estimate bounds the squared expectation bias by
four times the squared absolute bound on the observable times the
relative entropy. This applies to a finite grammar law tilted by
the exponential of negative loss.
[Lean posterior error and time certificate](../Hstar/Markov/BayesError.lean) · [Finite grammar posterior](../Hstar/Diffusion/PCFGWalk.lean)

Along a factorized quotient with a loss that factors through the final
classes, the coarser tilted law is the pushforward of the finer tilted
law. Its initial density is the conditional mean of the finer density,
which weakly decreases relative entropy by Jensen's inequality. The
finer certified rate remains valid, so the time certificate weakly
decreases. It decreases strictly at a common positive rate when a
merged fiber has unequal input densities and the finer initial
entropy exceeds the tolerance. This compares separate semigroups at
their respective posterior laws. An observable on the final classes
has the same stationary expectation as its pullback to the finer
classes. A committor difference alone cannot
force a strict reduction, since a stationary start already has a zero
time certificate.
[Lean factorized quotient and strict entropy improvement](../Hstar/Markov/BayesError.lean)

## Bounded likelihoods

For Metropolis reweighting with \(0<m\le w(x)\le M\) at every state \(x\),
the new spectral gap and log-Sobolev constant are at least \(m/M\) times
their original values. The new energy is at least \(m/Z\) times the
original energy. Variance and entropy are at most \(M/Z\) times their
original values, by minimizing the stationary mean of the squared deviation
and of a nonnegative logarithmic cost, respectively. The normalizer \(Z\)
cancels in both ratios. The Lean theorems are
`spectralGap_reweightOn` and `logSobolevConst_reweightOn`.
`tilt_constants` gives the factor \(\exp(\ell_{\min}-\ell_{\max})\)
when the loss is bounded between \(\ell_{\min}\) and \(\ell_{\max}\).
With exact extrema, this is the exponential of minus the oscillation of
\(\log w\), where oscillation means maximum minus minimum.
[Lean perturbation bounds](../Hstar/Markov/Tilt.lean) · [Holley–Stroock perturbation principle](https://arxiv.org/pdf/1202.1510#page=23)

## Barker and square-root proposals

For positive endpoint weights \(a=w(x)\) and \(b=w(y)\), Barker accepts a
proposal from \(x\) to \(y\) with probability \(b/(a+b)\). Its symmetric
flow multiplier before division by \(Z\) is \(ab/(a+b)\), which lies
between \(\min(a,b)/2\) and \(\min(a,b)\). The two corrections have the
same stationary law, so this orders their off-diagonal kernels in the
sense of Peskun and gives \(E_{\mathrm B}\le E_{\mathrm M}\le 2E_{\mathrm B}\)
for the Barker and Metropolis energies of every function. Barker
commutes with quotienting for class weights by `quotient_barker`.
[Lean comparison](../Hstar/Markov/Tilt.lean) · [Barker acceptance in Zanella, §4.2](https://arxiv.org/pdf/1711.07424#page=8)

The Boolean-closure example has three equally weighted states \(0,1,2\).
The transitions between \(0\) and \(1\) have probability \(1/8\) in
either direction, and those between \(1\) and \(2\) have probability
\(1/2\) in either direction. The unused probability holds in place.
Merge \(0,1\) and give their class likelihood \(1\), and give the singleton
class likelihood \(9\). The sum of the square-root scores
\(K(x,y)\sqrt{w(y)/w(x)}\) in row \(x=1\) is \(2\).
Doubling Barker's multiplier would already give off-diagonal probability
\(41/40\) in that row.
[Lean row computations](../Hstar/Diffusion/ClosureQuotient.lean)

Normalize the square-root scores in each row and apply the
Metropolis–Hastings correction for the desired mass \(p(x)w(x)/Z\).
The cross-class flow is \(3/44\) if the correction precedes quotienting
and \(1/11\) if quotienting comes first. The difference comes from the
row normalizers, which are \(1\) and \(2\) on the two states of the
merged class. The Lean counterexample is
`quotient_sqrtMetropolisHastings_ne`.
[Lean counterexample](../Hstar/Diffusion/ClosureQuotient.lean)

The row-normalized proposal itself has stationary mass proportional to
\(p(x)w(x)N(x)\), with \(N(x)\) the sum of the square-root scores in row
\(x\). At that law, its symmetric flow is proportional to
\(c(x,y)\sqrt{w(x)w(y)}\). For class weights this factor can be taken
outside the fiber sums, and the row sums recover the pushed-forward
mass. This gives commutation at the proposal's own stationary law.

## Doob transforms and committors

For a nonnegative potential \(h\), retain the states where \(h(x)>0\).
The reversible Doob law has mass \(p(x)h(x)^2/Z_h\), where \(Z_h\) is the
original stationary mean of \(h^2\). Its off-diagonal flow is
\(c(x,y)h(x)h(y)/Z_h\). A state is superharmonic if its one-step
average of \(h\) is at most \(h(x)\). This condition on the positive
support makes the remaining row mass nonnegative. At a harmonic state,
where equality holds, the exact transition is \(K(x,y)h(y)/h(x)\),
including the holding transition. The theorem `quotient_doobOn`
gives commutation when \(h=H\circ q\) for a class function \(H\) and
the raw row condition holds. The quotient inherits superharmonicity.
[Lean row law and commutation](../Hstar/Markov/Doob.lean)

A committor is one on a chosen boundary, zero on the other, and harmonic
between the boundaries. For a committor in the unit interval, the reversible
construction fills the remaining row mass at the one-boundary with holding
probability. The stopped kernel keeps the same transitions up to the first
visit to that boundary, where it absorbs. Lean checks that each stopped
row sums to one. [Lean committor and stopped kernel](../Hstar/Markov/Doob.lean)

Let \(h\) be the raw committor and \(H\) the quotient committor for two
boundaries made up of whole classes. Capacity is the minimum Dirichlet
energy with these boundary values. The increase in capacity under
quotienting is exactly \(\mathcal E(h-H\circ q,h-H\circ q)\). On each
edge inside a fiber the difference of \(H\circ q\) is zero, so that
edge contributes its full raw committor energy to the defect.
[Lean capacity identity](../Hstar/Markov/Doob.lean)

In a two-class quotient with one class on each boundary, the boundary
values determine both committors everywhere. This applies to the
three-state hitting-time example below. A separate checked example adds a
source to the Boolean-closure path and keeps the merged pair as the
interior class. The transition probabilities along that path are \(1/2\),
\(1/8\), and \(1/2\) from the source to the sink, with the same
probabilities in reverse. The raw committor values on the merged pair
are \(5/6\) and \(1/6\), and the quotient gives \(1/2\). The capacity
increase is \(1/24\), with \(1/72\) coming from the edge inside the
merged class.
[Lean committor examples](../Hstar/Diffusion/CommittorExample.lean)

For positive potentials without a superharmonicity certificate, local row
normalization gives a reversible twist. Stationary-flow quotients commute
with class twists, and representative-dependent transient transitions
have an exact defect formula.
[Locally normalized twists and decision guidance](decision-guidance.md)

## Stationary mean hitting times

Choose a target set of classes. Let \(h\) and \(H\) solve the original and
quotient first-step equations, respectively. Each solution is zero on its
target and equals one plus its expected value after one transition elsewhere.
In the original chain the target is the union of the chosen classes. Write
\(\mathbb E_p\) for the stationary mean on the original chain and
\(\mathbb E_{q_*p}\) for the mean under its pushforward.
The theorem `hitting_mean_sub_quotient` proves the identity below.
[Lean hitting-time equations](../Hstar/Markov/Hitting.lean)

\[
  \mathbb E_p[h]-\mathbb E_{q_*p}[H]
    =\mathcal E(h-H\circ q,h-H\circ q).
\]

The theorem takes the two solutions as hypotheses. When they are the finite
expected hitting times, the identity measures the saving in transitions from
a stationary starting draw. For example, take three states with uniform mass.
In both directions, transitions between the first two states have probability
\(1/4\). Transitions from the third state to the first and second have
probabilities \(1/4\) and \(1/2\), respectively, with the same probabilities
in the reverse direction. The remaining probability stays in place. With the
third state as target, the first two hitting times are \(16/5\) and \(12/5\).
Merging those states gives a class hitting time of \(8/3\) and saves \(4/45\)
steps in the stationary mean. Starting from the second state gives an increase
from \(12/5\) to \(8/3\).

To review the statements and replay their proofs with Lean's kernel, run

```sh
lake build Hstar.Markov.Tilt Hstar.Markov.Doob Hstar.Diffusion.ClosureQuotient Hstar.Diffusion.CommittorExample Headlines
lake env leanchecker --fresh Hstar.Markov.Quotient
lake env leanchecker --fresh Hstar.Markov.Constants
lake env leanchecker --fresh Hstar.Markov.Hitting
lake env leanchecker --fresh Hstar.Markov.Tilt
lake env leanchecker --fresh Hstar.Markov.Doob
lake env leanchecker --fresh Hstar.Markov.MLSI
lake env leanchecker --fresh Hstar.Markov.BayesError
lake env leanchecker --fresh Hstar.Diffusion.ClosureQuotient
lake env leanchecker --fresh Hstar.Diffusion.ClosureTrap
lake env leanchecker --fresh Hstar.Diffusion.CommittorExample
```

## Point-to-point hitting under a type closure

A four-state reversible walk has the greatest behavior as its start,
the least as its target, and two syntactically distinct representatives
of the join combinator. The Boolean closure fixes the endpoints and
merges the two join representatives with the start. The spectral gap
increases from at most \(1/48\) to at least \(19/48\), while the mean
first-hit time from the specified start increases from \(160/19\) to
\(192/19\) steps. The raw route through the first join representative
has successive transition probabilities \(1/2\) and \(1/4\). The
second representative contributes mass to the quotient start but
supplies little flow to the target.
[Checked closure counterexample](../Hstar/Diffusion/ClosureTrap.lean)
