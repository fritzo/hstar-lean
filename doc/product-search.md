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
chains with the original coordinate selection probabilities. Applying the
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

## A comparison with independent restart

As a finite model, let `k` independent fair bits represent tests and let one
additional fair bit determine success. Condition on all test bits being
true. An independent redraw of all bits is rejected unless the test bits
are still true, so from the unsuccessful state the one-step success rate
is `2^(-(k+1))`. A uniform coordinate update instead changes to success
with probability `1/(2(k+1))`. The two mean hitting times are the reciprocals
of these probabilities. This comparison specifies the restart kernel and
the target. A bound obtained by conditioning an arbitrary flow estimate
alone only gives a lower bound on the new rate. A product gap alone also
allows rare targets with large hitting times.

## Review

```sh
lake test
lake env leanchecker --fresh Hstar.ForMathlib.MarkovComparison
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProduct
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProductEntropy
lake env leanchecker --fresh Hstar.ForMathlib.MarkovProductCondition
lake env leanchecker --fresh Hstar.Diffusion.CompositionalWalk
```
