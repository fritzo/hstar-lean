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
flows. [Lean comparison and path bound](../Hstar/ForMathlib/MarkovComparison.lean)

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
[Variance bound](../Hstar/ForMathlib/MarkovProduct.lean) · [Entropy bound](../Hstar/ForMathlib/MarkovProductEntropy.lean)

Metropolis reweighting by a product of coordinate weights commutes with
taking the random-coordinate chain. In particular, conditioning on a
product of passing sets yields the product of the individually conditioned
chains with the original coordinate selection probabilities. For any positive
number of uniformly selected coordinates, `reweightOn_uniformProduct_tests`
gives this identity for the product of their test indicators. Applying the
product bounds uses lower bounds for the **conditioned** coordinate chains.
[Rectangular conditioning](../Hstar/ForMathlib/MarkovProductCondition.lean)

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
[Oriented edge chain](../Hstar/ForMathlib/MarkovEdgeLift.lean) · [Church tuple realization and separation](../Hstar/Diffusion/ChurchProductWalk.lean)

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
[Grammar-weighted tuple theorem](../Hstar/Diffusion/PCFGProductWalk.lean)

## Mixing bounds

Write `a` for a nonnegative lower bound on the spectral gap. For `n`
half-lazy steps, the variance contracts by at most `exp(-a n / 2)` when
`a ≤ 2`. A half-lazy step chooses with equal probabilities to hold or
run the original transition. Using a lower bound `a` on the log-Sobolev
constant in place of the gap gives the same exponential upper bound on
relative entropy. In particular, squared total variation from a point
of stationary mass `p_x` is at most `exp(-a n / 2) log(1/p_x)`.
[Variance estimate](../Hstar/ForMathlib/MarkovMixing.lean) · [Entropy and total variation](../Hstar/ForMathlib/MarkovEntropyDecay.lean)

If every atom has mass at least `p > 0` and the flow between distinct
states `x` and `y` is at least `δ π(x) π(y)`, where `π` is the stationary
law, then the log-Sobolev constant is at least `δ / (10 + 16 log(1/p))`.
This gives a logarithmic bound in the minimum atom mass with explicit
constants. In the entropy estimate the initial factor contributes a
double logarithm to the step count at a fixed log-Sobolev rate. The rate
obtained from the flow comparison also depends on `p`.
[Complete-graph comparison](../Hstar/ForMathlib/MarkovMixing.lean)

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

## Review

```sh
lake test
lake env leanchecker --fresh Hstar.ForMathlib.MarkovComparison
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProduct
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProductEntropy
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProductCondition
lake env leanchecker --fresh Hstar.Diffusion.CompositionalWalk
lake env leanchecker --fresh Hstar.Diffusion.ProductSearchExample
lake env leanchecker --fresh Hstar.ForMathlib.MarkovEdgeLift
lake env leanchecker --fresh Hstar.Diffusion.ChurchProductWalk
lake env leanchecker --fresh Hstar.Diffusion.PCFGProductWalk
lake env leanchecker --fresh Hstar.ForMathlib.MarkovMixing
lake env leanchecker --fresh Hstar.ForMathlib.MarkovEntropyDecay
lake env leanchecker --fresh Hstar.Diffusion.ClosureQuotient
lake env leanchecker --fresh Hstar.Diffusion.ObservationalKernel
```
