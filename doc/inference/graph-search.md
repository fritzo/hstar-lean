# Graph search and incomplete quotients

## Turning routes into coverage bounds

[Explorer](../../Hstar/Inference/Discovery/Routes.lean) describes a
sequence of visited states on a possibly infinite graph. It asks for
two lower bounds after any event determined by the past.

* A global move can reach \(i\) with probability at least \(a g(i)\).
* From \(i\), a local move can reach \(j\) with probability at least
  \((1-a)K(i,j)\).

These are joint probability inequalities against the history event,
so zero probability histories cause no division. Use lower bounds for
actual visits. For example, a rejected proposal can count if the support
cache records it and the next edge really can start from it.

For a route with initial point \(x_0\) and \(d\) local edges, define
\[
 p=g(x_0)\prod_{j<d} K(x_j,x_{j+1}),\quad
 h=a(1-a)^d p.
\]
`Explorer.follow` certifies block success at least \(h\).
`Explorer.miss` bounds the probability of missing the endpoint after
\(n\) visits by \((1-h)^{\lfloor n/(d+1)\rfloor}\).
`Explorer.coverage` multiplies each such bound by its target weight,
sums over a finite core and charges full weight outside it. Route
lengths may vary by endpoint. Reaching a core point other ways only
helps this bound.

## Tuning the global branch

`optimal_refresh` maximizes the branch factor at \(a=1/(d+1)\).
For a global seed followed by three local edges, choose one quarter.
For direct discovery alone, choose one. The calculation holds the two
component floors fixed. When several route lengths matter, evaluate
the weighted coverage bound at candidate mixtures using the actual
visit budget for each. A longer route with larger edge probabilities
can win. State-dependent costs and a changing proposal require their
own estimates. This criterion concerns recording states, independently
of the stationarity of a particle sampler.

## What a class merge buys

[Discovery.Quotient](../../Hstar/Inference/Discovery/Quotient.lean)
uses summable real weights. A provisional class map \(q\) is sound for
a semantic map \(t\) if \(t=r\circ q\) for some \(r\). Then

* `push_factor` permits multiplication by a class-constant likelihood
  before or after summing the weights in each fiber.
* `delayed_merge` preserves normalized expectations of bounded semantic
  tests even when provisional classes are still separate.
* `missing_image` shows that crediting a discovered class with its
  **full** weight covers at least the weight of the discovered spellings.
* `iid_curve_le` compares the [independent discovery curves](discovery.md)
  at every budget. Pushing both the proposal and the target through
  the class map can only decrease expected uncovered weight.

For instance, two spellings with weights 0.2 and 0.3 give a class of
weight 0.5. Seeing the first certifies 0.2 of retained mass. Crediting
0.5 requires knowing the other 0.3. With only a cache, zero-extend its
raw weights before merging and use the [tail certificate](missing-mass.md)
at the raw level. If a query distinguishes the spellings, keep enough
information to evaluate it before merging.

## Review

```sh
lake build Hstar.Inference.Discovery.Routes Hstar.Inference.Discovery.Quotient
lake env leanchecker --fresh Hstar.Inference.Discovery.Routes
lake env leanchecker --fresh Hstar.Inference.Discovery.Quotient
```
