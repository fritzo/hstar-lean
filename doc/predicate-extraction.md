# Extracting predicate rules from partial tables

The [probability calculation](predicate-diffusion.md) takes one nullary
membership flag and one binary gate per predicate and corresponding label.
This guide describes how to build those arrays once and use them while
fitting a probabilistic context-free grammar. All Lean names below are
relative to `Hstar.Diffusion.Quadratic`.

## Input contract

Let $X$ be the partially ordered quotient algebra. Each name in a finite
equivalence graph denotes an element of $X$. Names can coincide in meaning.
A successful lookup of a nullary or binary function must denote its actual
value. Supply two names $L,H$ enclosing all of $X$ and separate tests for
proved $a\le b$ and proved $a\not\le b$. A false test means no evidence.
A missing function value fails any check requiring that lookup.
These are the `EGraph` and `OrderIndex.Sound` contracts in
[OrderExtraction](../Hstar/Diffusion/Quadratic/OrderExtraction.lean).
For the order extractor each binary function $f_b$ must be monotone
in both arguments, where $b$ indexes the binary labels.

Choose a numbered list of queries. An interval $[a,d]$ means
$\{x\in X:a\le x\le d\}$. A row query for $b$ means that $f_b(x,y)$
is independent of $y$ at the given $x$. A column query fixes $y$ instead.
Include both queries for each binary label, then add intervals as useful.

**First search.** For each offered name $x$, test
$f_b(x,H)\le f_b(x,L)$. Monotonicity sandwiches the whole row between
these endpoints. With exact lookups and comparisons the test is necessary
and sufficient (`constant_iff_endpoints`). `OrderIndex.rows` and
`columns` use two lookups and at most one comparison per name per direction.
Try successful names as singleton intervals. Wider intervals can capture
mass on elements with no graph name.

## Build a cell

In [ExtractedTable](../Hstar/Diffusion/Quadratic/ExtractedTable.lean),
`Query.proposals` takes two ordered shortlists of predicate indices.
Prepend a wildcard to each and form their Cartesian product, varying the
right side fastest. Lists of lengths $m,n$ give $(m+1)(n+1)$ rectangles.
Alternatively supply any ordered list of pairs. A rectangle tests at most
one predicate on each of two independent draws.

For target query $i$ and binary label $b$, run `Query.accept` per rectangle.

1. Replace each interval by itself, each erasure query or wildcard by
   $[L,H]$. Call the resulting intervals $[a,d]$ and $[e,h]$.
2. Look up $u=f_b(a,e)$ and $v=f_b(d,h)$. The output lies in $[u,v]$.
3. Apply the corresponding `Query.covers` test below. For a nullary value
   $x$ use the same test with $u=v=x$ to set its flag.

| Target | Evidence required |
|---|---|
| Interval $[s,t]$ | $s\le u$ and $v\le t$ |
| Row for label $c$ | $f_c(v,H)\le f_c(u,L)$ |
| Column for label $c$ | $f_c(H,v)\le f_c(L,u)$ |

The row check proves a common output across the interval. It can miss a
family of constant rows with different outputs. For example, the first
projection $f_c(x,y)=x$ erases everywhere but fails on any interval with
distinct ordered endpoints. A universal Horn clause with empty premises
can express this fact directly.

## Add semantic Horn consequences

[PredicateHorn](../Hstar/Diffusion/Quadratic/PredicateHorn.lean) takes a
list of `BinaryClause` records per operation. Each must already be justified
on $X$. For predicates $P_j$, left and right premise lists $A,B$ and result
index $r$, the obligation is

$$
\forall x,y,\quad
(\bigwedge_{j\in A}P_j(x))\land(\bigwedge_{j\in B}P_j(y))
\implies P_r(f_b(x,y)).
$$

Supply a Boolean inclusion table `sub` whose true entries prove subset
relations. Include the diagonal for identity matches. `BinaryClause.select`
keeps a rectangle when some clause passes all three checks. Its left test
implies every left premise, its right test implies every right premise,
and the result implies the target. A wildcard needs an empty premise list
on its side. Multiple premises about one draw share that draw. No products
of their marginal bounds are justified by this conjunction.

`select_sound` checks this matching procedure. Deriving the input clauses
from more general first-order formulas is a separate proof obligation.

## Combine and retain proofs

[HornCompiler](../Hstar/Diffusion/Quadratic/HornCompiler.lean) implements
`Rectangle.compile`. Take the maximum of three lower bounds, using zero
for a missing alternative.

* Take the largest individual rectangle probability bound.
* Scan from last to first. Keep a rectangle if separated from every one
  already kept. Sum the kept bounds. Separation on either input suffices.
  Intervals $[a,d]$ and $[e,h]$ separate if $a\not\le h$ or $e\not\le d$
  is proved.
* Take the first left-only and first right-only rectangle in original
  order. For bounds $s,t$ use $1-(1-s)(1-t)$ by independence.

`Query.search_iff` characterizes logical coverage exactly for the proposed
pairs passing the order checks. The numerical bound can underestimate the
union. With constant-time lookups, filtering $C$ proposals by order costs
$O(C)$, greedy packing costs $O(C^2)$ in the worst case and gate size is
$O(C)$. Budget proposals per cell before forming large products.

Start with `Query.table`. Use `BinaryClause.augment` to combine the
previous gate and a newly compiled Horn gate by maximum. `augment_rate`
proves the rate cannot increase for the same grammar, valid seed and
round count. Keep old gates when adding proposals. Repacking everything
can change which disjoint family wins.

## Evaluate and fit

For $k$ synchronous rounds, start from the row and column indices and
repeat $k$ times the operation of retaining current indices and adding
all input indices of their gates across binary labels. Memoize cells as
visited. [PredicateSlice](../Hstar/Diffusion/Quadratic/PredicateSlice.lean)
proves in `PredicateTable.prune_rate` that clearing all other cells leaves
the rate unchanged for every grammar and seed. Recompute dependencies
when gates or depth change.

Recompute bounds from zero at each trial grammar. For binary weights
$w_b$ with $0<\sum_b w_b<1$, let $s_b,t_b$ be the resulting row and
column bounds. `Query.certify` proves that $R_k=\sum_b w_b(2-s_b-t_b)<1$
implies uniformly bounded entropy and pointwise convergence to a law of
mass one with finite Shannon entropy. For augmented tables apply
`PredicateTable.Erasers.certify` with the same query meanings.
A fitting constraint $R_k\le 1-\varepsilon$ with margin $\varepsilon>0$
therefore gives a sufficient region. Equality at one has no such guarantee.

[FiniteEM](../Hstar/Diffusion/Quadratic/FiniteEM.lean) proves a separate
expectation-maximization step. For observation $o$, latent alternative
$z$ and positive production weights $u_i$, use a finite sum over $z$ of
$c_{oz}\prod_i u_i^{n_{ozi}}$ with fixed nonnegative coefficients $c_{oz}$
and natural counts $n_{ozi}$. Require positive marginals throughout the
feasible set. Compute counts $N_i$ by averaging under the exact posterior
at $u$, weighting by observation frequencies and adding pseudocounts.
For any feasible replacement $v$ accept when

$$
\sum_i N_i\log v_i \ge \sum_i N_i\log u_i.
$$

`FiniteEM.Model.constrained_step` proves nondecrease of log likelihood
with the pseudocount log penalty, including ordinary likelihood for zero
pseudocounts. Both points must satisfy the same constraints. The proof
does not cover approximate counts or infinitely many derivations per
observation. Extending the likelihood proof to cyclic sums and determining
how closely the certified region approaches the entropy boundary remain open.

Run `lake build Hstar.Diffusion.Quadratic.ExtractedTable Hstar.Diffusion.Quadratic.PredicateHorn Hstar.Diffusion.Quadratic.PredicateSlice Hstar.Diffusion.Quadratic.FiniteEM`
and `lake test` to review the proofs and pinned statements.
