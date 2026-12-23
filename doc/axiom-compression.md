# How much theory buys a compact program repository?

Can a finite collection of Horn rules with at most three variables keep a
saturated equivalence graph (E-graph) within **10% of the optimal node count**
for the applications we need to look up? What saturation work does this take,
and how many queries repay that investment?

## Fix the workload before comparing theories

Use closed programs over substitution `S`, constant `K`, join `J` and application
(together called SKJ). In order, the equations are
`S f g x = f x (g x)`, `K x y = x` and `J x y = x ⊔ y`, where `⊔` denotes join.
The SKJA vocabulary also names the definable type constructor
[`A`](a-simple.md). A deployment might give 30–40 closed programs their own
nullary names. Keep that dictionary fixed, including its definitions.
A new rule adds consequences without introducing generators.
The extension with codes and a reflection oracle is outside this model.

Choose a finite set of programs to serve. Include all applications needed
for bottom-up lookup, including subexpressions. Write $w$ for the resulting
set of ordered pairs of child programs and $u$ for a finite set containing
both children of every pair. Keep temporary inference terms separate from
the retained workload. Budget their peak memory independently.

A class key $k$ maps each program to its stored equivalence class (E-class).
For a functional application table, each distinct ordered pair of child
classes costs one entry (E-node). With $n$ nullary names, charge

$$
E(k) = n + |\{(k(f),k(x)) : (f,x)\in w\}|.
$$

The benchmark $E_*$ uses the contextual behavior of each program as its key
($H^*$ observational equality). This is optimal among sound class identifications
for the same explicit table. It presumes all requested keys are retained.
Deleting entries, changing representations, or computing missing answers
online changes the problem. Indexes, order facts, proofs and replication
have separate costs.

## Checked storage certificates

[Compression.lean](../Hstar/EGraph/Compression.lean) proves the following in
`Hstar.EGraph.Compression`.

* `nodes_le` proves that merging classes cannot increase the stored node count.
* `nodes_bound` gives $E(k)\le n+c^2$ for $c$ represented child classes.
  `nodes_dense` proves equality when $w=u\times u$. Ten percent extra
  classes then costs 21% extra application entries. For sparse tables the
  distribution of the missing merges matters.
* `sandwich` uses any label $b$ agreeing on contextually equal terms and
  any sound class key $k$ to give $E(b)\le E_*\le E(k)$. For example, a
  vector of exact outcomes in fixed observation contexts can serve as $b$.
  Timeout is unknown and cannot be used as a negative outcome.
* `separated_bound` alternatively gives $n+|s|\le E_*$ for a sample
  $s\subseteq w$ whose distinct pairs are separated on at least one child
  by a certified failed order comparison in an [atlas](../Hstar/EGraph/Atlas.lean).
  The results of applying those children can all coincide.
* `ten_percent` certifies $10 E(k)\le 11 E_*$ from $10 E(k)\le 11 E(b)$.
  A failed check leaves the question open. Improve the lower bound by
  separating more pairs or the upper bound by deriving more equalities.

## Theory and compute

A Horn rule has a conjunction of premises and a single conclusion.
Measure the theory by its rules, recording encoded size and matching cost
as well as count. Three variables still allow arbitrarily large patterns.
Track Lean proofs and any extra assumptions separately. Proof discovery
effort is outside the saturation budget.

For a fixed workload and engine, vary the rules and the work budget.
Report the smallest observed rule cost reaching the target at each budget
and the least observed work for each theory. Compare a rule against the
same engine without it. For example, in
[`congruence_amplification_extensional_concrete`](../Hstar/EGraph/Advantage.lean)
each choice of `S K K` or `S K S` is already applied to an argument. Both
reduce to that argument by the base laws. Counting raw spellings there
does not measure new savings from importing the identity.

## Sampling programs and valuing lookups

Use a probabilistic context-free grammar (PCFG) over the fixed dictionary
to select workloads, for example by a probability cutoff on finite programs
or by sampling queries and retaining their subterms. Record the selection
method, weights, and expansion of aliases. Freeze the sample across runs.
A sample certificate only covers the retained table.

No criticality assumption is needed for these finite inequalities.
For scaling experiments compare fitted weights on and near the **semantic**
critical boundary, specifying the quotient used to estimate it. The raw
binary branching threshold need not describe that boundary. See
[criticality and learning](criticality-learning.md) and
[`entropy_evolve_gap`](../Hstar/Diffusion/Quadratic/QuotientGap.lean)
for the entropy lost under additional equations. Entropy alone does not
bound the unweighted number of retained application entries.

Measure query coverage independently of storage. For a held-out stream
record lookup cost, unanswered equality and order queries, distinct fallback
proofs and bulk build cost. Use [`hybridRunCost_eq`](../Hstar/EGraph/Atlas.lean)
and [miss-rate bounds](../Hstar/EGraph/MissRate.lean) to compare the total
against solving the same queries online. The practical question is which
next investment saves the most storage or fallback work at the expected
query volume.

## Checked finite inference engine

[Horn.lean](../Hstar/EGraph/Horn.lean) implements a reference engine in
`Hstar.EGraph.Horn`. A pattern uses application, closed constants and three
variable slots. An atom is a contextual order comparison. Express an equation
by including both directions. Premises inspect the previous round, and the
engine retains a conclusion only when both endpoints belong to the working
set. A pattern can contain nested applications. Variables range over closed
programs, including any temporary programs chosen before saturation.

* `run_sound` proves soundness at every round assuming each rule preserves
  semantic order on every substitution satisfying its premises.
* `scan_count` counts exactly $r m^3$ rule and assignment pairs per full
  scan for $r$ rules and $m$ working terms. This includes unused slots.
  It excludes matching, membership and construction costs. It gives a
  baseline for indexed implementations.
* `fixed`, `least` and `early_stop` show that starting empty yields the least
  closed table by round $m^2$, with early stopping at the first unchanged scan.
  Each productive scan adds at least one of the $m^2$ possible comparisons.
* `theory` inserts reflexivity and transitivity. Supply computational laws
  and application monotonicity as explicit rules. `row_eq` proves equality
  of final outgoing rows is exactly mutual derivability. Intermediate rows
  need not have this property. A functional graph export also needs
  congruence on the applications retained in the table.
* `storage_mono` proves that adding rules or working terms cannot increase
  the final node count on a **fixed** retained workload. `certified` applies
  the 10% test to that count. `same_closure` detects a redundant extension
  by one additional scan over the old saturated table. Such an extension
  might still reduce the number of rounds needed to reach saturation.

The least table can miss true comparisons. In particular, a derivation
using a term outside the working set may be unavailable. These theorems
give a finite test for a proposed theory and workload. Whether a small
theory passes at increasing scales remains open.

## What does one more equation save?

[`functional`](../Hstar/EGraph/Horn.lean) proves that two three-variable
application monotonicity rules suffice for congruence when the working
set contains the mixed application. For example, to identify `a c` with
`b d` from `a = b` and `c = d`, also admit `b c` during inference. Check
this condition or verify output consistency directly before exporting a
functional table.

[Marginal.lean](../Hstar/EGraph/Marginal.lean) proves
`Hstar.EGraph.Horn.shared_savings`. Suppose two functions have different
old keys and the same new key, and all old identifications persist. Let $d$
count the **distinct old argument classes** represented for both functions
in the retained workload. Then

$$E(\text{new}) + d \le E(\text{old}).$$

To see why, discard the second function's entries for those arguments.
Each discarded key has a surviving equivalent entry in the first row.
Further merges can only decrease the count. This bound applies to sparse
tables and avoids charging the same argument class more than once.

For a concrete rule, write `I = S K K` for identity. The equation
`S (K f) I = f` holds by extensionality because both sides send any
argument `a` to `f a`. The two directions form `etaRules`. Theorems
`eta_sound` and `eta_savings` prove soundness and the savings bound over
any previous saturated theory when the two old rows differ. This is a
local lower bound on saved entries. Adding estimates for multiple merges
would require proving that the savings do not overlap.

### Same class merge, different storage savings

[StorageExample.lean](../Hstar/EGraph/StorageExample.lean) compares two
local tables with child programs `K`, `J`, and `e = S (K K) I`. The base
engine uses reflexivity, transitivity and the two application monotonicity
rules. Adding the extensional equation identifies `e` with `K`.
[`not_denoteTerm_j_le_k`](../Hstar/EGraph/Atlas.lean) separates `J` from
`K`, so we know the exact semantic count. The Lean kernel evaluates both
finite runs.

| Requested applications | Base nodes | With equation | Semantic optimum |
| --- | ---: | ---: | ---: |
| All nine ordered pairs | 12 | 7 | 7 |
| Only `K K` and `e J` | 5 | 5 | 5 |

Both rows include three nullary names and exclude the separate table
defining the children. In the second row, the two arguments still differ
after the functions merge. The base table already meets the node target
despite missing the equality. In the first row it fails the target. These
tiny tables isolate a storage effect, without estimating its frequency
in a sampled program repository.

## Evaluating a larger build

Run a baseline and several rule extensions on the same workload. Let $B$
be the largest certified lower bound and $U$ the smallest sound node count
seen across runs. For a baseline of $C$ nodes there are three outcomes.

| Check | What follows |
| --- | --- |
| $10C \le 11B$ | The baseline meets the target. |
| $10C > 11U$ | The baseline misses the target, even without knowing the exact optimum. |
| Otherwise | The current bounds leave the answer open. |

The second test can use an expensive offline reference run. For each new
equation compare the predicted common-argument savings with the observed
drop in nodes, additional matches, peak temporary nodes, and change in
held-out fallback work. A useful control is to remove just that equation
from the strongest theory and rebuild. A high overlap with other equations
can make its contribution much smaller there than in the baseline.

The next open scaling question is whether these bounds stay close enough
to decide the target as the retained workload grows under a fitted grammar.
The finite results do not supply a rate for that gap.

## From queries to expected storage

[Occupancy.lean](../Hstar/EGraph/Occupancy.lean) handles independent draws
from one finite probability law. Each query can request an arbitrary subset
of a fixed application workload. All subterms in one query may be dependent.
Freeze the dictionary, class key and saturation result across draws.

Let $K$ be the set of application keys for the full workload, $m_a$ the
probability that one query omits key $a$, $q$ the number of queries and
$n$ the number of nullary names. In `Hstar.EGraph.Occupancy`,
`expected_nodes` gives the expected size of the union of all requested keys,

$$n + \sum_{a\in K}(1-m_a^q).$$

This directly prices a rule extension by taking the difference between the
old and new sums. Compute the probability of a merged key from the event
that **any** spelling occurs. Adding probabilities can double-count queries.
By `deficit`, if all omission probabilities are at most $r$, the expected
shortfall from the full table is at most $|K|r^q$. By `limit_nodes` the
expectation converges to the full count if every key has positive demand.

There is also a bound on disagreement with the full 10% test.
For a positive integer $d$, if changing the verdict requires missing at least
$d$ keys, the probability of that change is at most $|K|r^q/d$.
Use the following keys and margins, writing $C$ for full stored nodes and
$O$ for the full semantic optimum.

| Full verdict | Keys to cover | Sufficient margin | Theorem |
| --- | --- | --- | --- |
| Pass | Semantic | $10C+11(d-1)\le 11O$ | `ten_percent_risk` |
| Fail | Stored | $11O+10(d-1)<10C$ | `false_pass_risk` |

Taking $d=1$ always works in the indicated row. The theorem bounds an
unconditional sampling probability. It does not give a posterior probability
that the full table passes after observing a successful sample.

## Reproduce the checks

The four example theorems are `full_optimal`, `sparse_optimal`, `full_gain`
and `sparse_no_gain` in `Hstar.EGraph.Horn.Example`. The pinned statements
and axiom reports are in [Test/Headlines.lean](../Test/Headlines.lean).

```sh
lake build Hstar.EGraph.StorageExample
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.StorageExample
lake test
```
