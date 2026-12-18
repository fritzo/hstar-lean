# Predicate probabilities for constrained grammar fitting

A probabilistic context-free grammar (PCFG) on a semantic algebra $X$ has
unconditional weights $g_a$ for nullary labels $a$ and $w_b$ for binary
labels $b$. They sum to one. Write $p=\sum_b w_b$, with $0<p<1$.
The [quadratic evolution](quadratic-diffusion.md) starts with a normalized
reset and gives a law $\mu_n$ after $n$ synchronous steps.

The goal is to maximize corpus likelihood close to the boundary of finite
limiting Shannon entropy. See [criticality and learning](criticality-learning.md)
for checked shell-redundancy, exponential-moment, information-capacity, and
discovery-work characterizations of this boundary. The algorithm here gives a
**sufficient constraint** on the original production weights. A failed test
leaves criticality unknown.

## Compile once

Choose finitely many semantic events $P_i\subseteq X$. A useful starting set
is the two principal cones $x\sqsubseteq a$ and $a\sqsubseteq x$ at each
selected equivalence graph (E-graph) node $a$. Also include events such as
“ignores the next argument” when a Horn rule establishes them. The events
may overlap. Their probabilities need not sum to one.

For a nullary function, record every proved membership of its value in
$P_i$. For binary function $f_b$, compile sufficient conditions on the pair
of inputs for $f_b(x,y)\in P_i$. Each condition has a numerical evaluation
on event probability lower bounds $v$. Missing proofs contribute zero.

| Condition | Evaluation |
|---|---|
| Unconditional | $1$ |
| Left input in $P_j$ or a separate rule testing only the right input | $v_j$ |
| Left in $P_j$ **and** right in $P_k$ | $v_j v_k$ |
| Left in $P_j$ **or** right in $P_k$ | $1-(1-v_j)(1-v_k)$ |
| Alternative proofs with unknown overlap | Maximum of their bounds |
| Provably disjoint alternatives | Sum of their bounds |

The two input draws are independent. Two tests of the same draw generally
are dependent. Disjointness must hold on the semantic algebra. Distinct
graph nodes can denote the same element. The Lean definitions `Gate.valid`
and `Gate.sound` enforce this distinction in [Predicate.lean](../Hstar/Diffusion/Quadratic/Predicate.lean).

[PredicateOrder.lean](../Hstar/Diffusion/Quadratic/PredicateOrder.lean)
provides constructors for monotone functions. For example, a known
$f_b(a,c)\sqsubseteq d$ proves that the rectangle $x\sqsubseteq a$,
$y\sqsubseteq c$ forces $f_b(x,y)\sqsubseteq d$. Reverse the inequalities
for upper cones. For join, membership in a lower cone is exactly the
conjunction of the two input memberships. Membership in an upper cone
follows from either input membership. This last implication can be strict.

The [extraction guide](predicate-extraction.md) describes a checked compiler
for interval and erasure queries, Horn clauses, and sparse evaluation.

An alternative is to collect rectangles at their known result
nodes, combine alternatives by maximum, then propagate the maximum along
the order table. Share the resulting expressions between outputs. Blindly
materializing a separate rectangle for every pair and every weaker target
can cost cubic space. The Lean constructors check witnesses supplied by
the caller. Finding a useful sparse set of proofs remains a search problem.

## Recompute at each trial grammar

1. From zero, run $N$ steps of the existing certified inside pass to get
   node weights $z_e$. Seed $v_i^0=\sum_{e\in S_i}z_e$, where $S_i$ is any
   set of nodes known to belong to $P_i$. Alternatively take $N=0$ and
   zero seeds. `PredicateTable.graph` uses the simultaneous graph bound,
   so even noninjective graph interpretations are allowed.
2. Write $A_i$ for the proved nullary labels and $F_{ib}$ for a compiled
   gate. Perform $k$ synchronous rounds

   $$
   v_i^{t+1}=\max\left(v_i^t,\sum_{a\in A_i}g_a+\sum_b w_b F_{ib}(v^t)\right).
   $$

3. `PredicateTable.iter_sound` proves $0\le v_i^k\le\mu_n(P_i)$ for **all**
   $n\ge N+k$. The bounds only improve with more rounds. Retaining the
   old bound is sound because the time interval on which it is required
   shrinks. A previous grammar's seed has no such guarantee.

For an observed atom $a$ with lower and upper cone floors $L,U$, the
intersection bound $\max(0,L+U-1)$ is valid (`Floors.atom`). A singleton
event floor bounds the limiting probability whenever the atom probabilities
converge (`Floors.limit_lower`). Inverting unrelated lower bounds by Möbius
inversion can give invalid results because the inverse has signed entries.

## Two uses of the same rate

For each $b$ choose events with indices $l_b,r_b$ on the left and right.
Use the empty event for an unknown side. Evaluate

$$
R_k=\sum_b w_b(2-v^k_{l_b}-v^k_{r_b}).
$$

`PredicateTable.rate_iter` proves this is nonincreasing in $k$. Its
meaning depends on the proof attached to the selected events.

* **Erasure.** Membership on one side makes the result independent of the
  opposite input. The result may depend on the erasing input. For finitely
  many binary labels, $R_k<1$ proves uniformly bounded entropy, convergence
  to a probability law, and finite entropy of that law
  ([`Erasers.certify`](../Hstar/Diffusion/Quadratic/PredicateLimit.lean)).
  For tests in $[0,1]$, two iterates at times at least $N+k+j$ differ in
  expectation by at most $R_k^j$ by `ErasureControl.comparison`.
* **Finite output.** Whenever either selected event holds, the output
  belongs to a fixed finite set. Both inputs may matter. With positive
  productions on a generated algebra, $R_k<1$ proves uniformly bounded
  finite-time entropy ([`Floors.finite_outputs`](../Hstar/Diffusion/Quadratic/PredicateImage.lean)).
  Every element of the finite set eventually has a uniform positive atom
  probability. Its output surprisal is then bounded by a constant.
  Elsewhere the usual product bound applies. This argument alone gives
  no convergence guarantee.

### Application and join

[PredicateSKJ.lean](../Hstar/Diffusion/Quadratic/PredicateSKJ.lean)
checks four events for the ordered combinators S, K and J, assuming TOP
and BOT absorb application on the left. They are the empty event, TOP,
the set {TOP, BOT, K}, and all values that ignore their next argument.
Write their floors as $0,t,h,e$, respectively, with the empty floor zero.
For application, a head in the third event always produces an eraser,
even for an unresolved argument, since $Kxy=x$. For join, two erasers
produce an eraser by distribution of application over join.

Writing $u=w_{\rm app}$, $j=w_{\rm join}$, $a=g_{\rm TOP}$,
$d=g_{\rm BOT}$, $c=g_K$, and $q=1-(1-t)^2$, the candidates before taking
the maximum with the previous floors are

$$
t'=a+ut+jq,\quad h'=a+d+c+ut+jq,\quad
e'=a+d+uh+j\max(q,e^2).
$$

The rate is $u(2-e)+j(2-2t)$. `SKJEvent.seed_sound` seeds these four
events from the ten-node example. At round zero this recovers its scalar
rate. `SKJEvent.certify` accepts any sound seed. With $p=0.55$ and equal
weights within each arity, the first graph step gives $1.001$. One
predicate round lowers this to $0.9279689375$. The numbers were checked
using exact rational arithmetic in the reference tests. This compares
against holding the seed fixed.

### Successor of minimum

For reset to zero and $f(x,y)=1+\min(x,y)$ use $P_i=\{x:x\le i\}$ for
$i=0,\ldots,K$. A binary output belongs to $P_{i+1}$ exactly when either
input belongs to $P_i$. After $i+1$ rounds the floor for $P_i$ is exact.
Either input in $P_K$ forces the output into $P_{K+1}$. Thus the finite
output test has rate $2p^{2^{K+1}}$ after $K+1$ rounds.
[PredicateMinSucc.lean](../Hstar/Diffusion/Quadratic/PredicateMinSucc.lean)
proves that some finite cutoff works for every $0<p<1$. At $p=0.99$,
seven events suffice, giving rate about $0.553$. For this same grammar
[every original finite Horn table fails](quadratic-diffusion.md#a-limit-of-the-finite-certificate-hierarchy).
Convergence here follows separately from `MinSucc.atom_limit` and
`MinSucc.finite_limit`. Completeness of the new language in general is open.

## Use in a fitter

Let $\ell$ be the observed corpus log likelihood computed by the existing
inside-outside method. A candidate optimization problem is to maximize
$\ell$ on the production simplex subject to $R_k\le1-\varepsilon$, for a
chosen positive margin $\varepsilon<1$. To target a particular certified
level set, use equality when feasible. It may be nonsmooth or empty.
The entropy-critical surface itself is unknown. A likelihood lower bound
from observed predicates can help diagnose truncation, but maximizing that
bound need not maximize $\ell$.

The [Python reference](../scripts/criticality/predicates.py) returns the rate,
event floors, and reverse derivatives with respect to unconditional production
weights and initial floors. For a graph seed, `evaluate_graph` scatters the seed derivative
back to nodes using the same incidence sets $S_i$. Propagate it through
the graph iterations and add that contribution to the direct weight
derivative. A constrained optimizer can combine this derivative with
the corpus gradient. When using normalized coordinates, apply the chain
rule for that normalization. At tied maxima the code selects one branch.
Reevaluate the constraint after a proposed step, especially near ties.

For $m$ graph nodes, $d$ events, $s$ seed incidences, and $L$ total entries
in the sparse gate and production tables including the event vector, the
additional pass costs $O(s+kL)$ arithmetic operations. The code stores
$O(L+kd)$ working values for reverse evaluation by recomputing gates.
Two cones per graph node give $d=2m$ before adding other events and
$s\le 2m^2$ for those cones. No quadratic bound on $L$ follows merely from
having a quadratic order table.

The numerical code evaluates a supplied table. Its structural checks do
not prove the semantic Horn conditions. Floating point evaluation and
reverse differentiation are outside the Lean proof. Use exact rationals
on small examples. Production certification near the boundary needs
controlled rounding or an independent verification pass.

## Reproduce

```sh
python3 -B -m unittest discover -s scripts/criticality -v
lake test
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.PredicateMinSucc
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.PredicateOrder
LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Diffusion.Quadratic.PredicateSKJ
```
