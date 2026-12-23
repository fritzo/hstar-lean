# How much theory buys a compact program repository?

Can a finite collection of Horn rules with at most three variables keep a
saturated equivalence graph (E-graph) within **10% of the optimal node count**
for the applications we need to look up? What saturation work does this take,
and how many queries repay that investment?

**A uniform guarantee is impossible for computable sound estimators.**
The [worst-case theorem](#why-the-workload-matters) below leaves room for
good performance on typical workloads. The finite results give tests for
individual tables and tools to evaluate the cost of meeting the target.

[The Extensional Atlas](extensional-atlas.md) explains how a persistent
E-graph shares certified facts across provers and repeated queries.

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

### A sufficient query budget from the grammar

[GrammarStorage.lean](../Hstar/EGraph/GrammarStorage.lean) specializes
the calculation to a binary grammar. At positive remaining depth, choose
application with probability $p$ and otherwise draw a nullary name from
the dictionary. At depth zero draw a name. Expand names into their fixed
closed definitions. A query requests all application subterms that fall
in a predetermined finite workload $w$.

For a depth $k$, `floorMass` counts the probability of requesting a given
pair using only samples that finish strictly before the cutoff. By
`uniform_miss`, a lower bound on each literal pair transfers to every
merged key and every sampling depth at least $k$. This can include many
spellings of a subterm.

A simpler bound uses a positive number $b$ at most $p$ and at most the
unconditional probability of a name for each of `S`, `K` and `J`.
Suppose every requested application uses at most $k$ production choices
in its primitive spelling, counting both leaves and application nodes.
Then `Floor.bound` gives probability at least $b^k$ from just one spelling.
For $q$ independent queries, `Floor.exponential` bounds the probability
of missing **any** pair in $w$ by $|w|\exp(-q b^k)$. For positive tolerance
$ε$ and nonempty $w$, `Floor.budget` gives the sufficient condition

$$q \ge \frac{\log(|w|/ε)}{b^k}.$$

Here the logarithm is natural. Full coverage transfers every fixed-table
comparison simultaneously, including the 10% test. This worst-case
budget may be large. It ignores shorter aliases, sharing across spellings
and most internal occurrences. It charges queries, not the work of
generating or processing them.

### Discovery inside a program

[Subterm.lean](../Hstar/EGraph/Subterm.lean) improves the query bound
at and above the **raw** branching threshold $2p=1$.
This threshold concerns syntax generation. Semantic criticality after
identifying equal programs is a separate property.

Fix a literal pair $(f,x)$. Let $s_i$ be the probability of missing this
application everywhere in a depth-$i$ draw and $P_i(t)$ the probability
of generating exactly program $t$. The theorem `recurrence` gives

$$s_{i+1}=(1-p)s_0+p(s_i^2-P_i(f)P_i(x)).$$

Both children must miss. Among those draws, subtract exactly the case
where the root itself matches. Neither child of a finite application can
contain that application. This argument also handles names whose expanded
definitions contain the target, via $s_0$.

Write $c=b^k$ for the preceding probability bound. For $2p\ge 1$,
`Floor.discovery` gives $1-s_{k+m}\ge\min(mc/2,\sqrt c)$ after $m$
additional levels. Thus for $m\sqrt c\ge 2$, `Floor.critical_coverage`
bounds the chance of missing any pair by

$$|w|\exp(-q\sqrt c).$$

This trades depth for queries. At $2p=1$, `critical_work` proves that
expected expanded leaf count at depth $i$ is exactly $(1+i/2)$ times
the mean leaf count of a sampled name. The extra depth can consume the
entire square-root improvement in query volume. Any gain in actual work
needs a separate argument, for example one accounting for shared evaluation.

### Above the branching threshold

[Branching.lean](../Hstar/EGraph/Branching.lean) proves that above the
raw threshold, linear depth suffices for a constant probability of seeing
each target. For $2p>1$, choose $0<α<1$ with $g=p(2-α)>1$.
If a child has discovery probability $x$, occurrence in at least one of
the two children contributes $p x(2-x)$ in the next round. This gives a
factor at least $g$ up to probability $α$, which then persists.

In particular `Floor.amplified` gives probability at least
$\min(g^m b^k,α)$ at depth $k+m$. Choose an integer $d$ with $g^d b>1$.
At depth $(1+d)k$, `Floor.linear_depth` bounds the probability of missing
any pair by $|w|(1-α)^q$. The constants depend on the grammar.
`Floor.supercritical` constructs such constants for every $2p>1$.
The cost is substantial. By `work_lower`, expected expanded leaf count
at depth $i$ is at least $(2p)^i$ times the initial mean. Reducing the
number of independent samples can still increase total compute.

### Expected savings for a specific rule

[QuerySavings.lean](../Hstar/EGraph/QuerySavings.lean) applies this analysis
to the extensional equation above. Fix the inference universe and old theory.
Assume the old saturated table distinguishes $f$ from $e=\mathtt{S (K f) I}$.
Choose a set $D$ of common arguments with pairwise distinct old classes.
Write $m_{fa}$ and $m_{ea}$ for the single-query probabilities of omitting
the two literal applications to argument $a$. Then `sampled_eta` bounds
expected saved nodes from below by

$$\sum_{a\in D} (1-m_{fa}^q-m_{ea}^q).$$

This uses a union bound within each argument and linearity across arguments.
For small samples the bound can be negative. Restrict $D$ to arguments
with a positive contribution to tighten it.

At or above the branching threshold, under the same depth and size
hypotheses as `Floor.critical_coverage`, `Floor.critical_savings` gives
the simpler lower bound $|D|(1-2(1-\sqrt c)^q)$. Only the retained table
varies across samples. Rebuilding the inference universe from each sample
would require checking the old distinctions and availability of the rule
instances again.

### Certifying a failed storage target

[RuleTest.lean](../Hstar/EGraph/RuleTest.lean) turns marginal savings into
negative evidence. Suppose the old table has $C$ nodes and an offline
sound comparison table has $U$ on the same workload. By
`reject_by_comparison`, $11U<10C$ rules out the target for the old table.
The comparison theory need not extend the old one.

There is a local version that avoids saturating a second table.
By `eta_gap` and `reject`, finding more than $C/11$ distinct old argument
classes shared by the two previously distinct functions suffices.
The threshold is strict because equality gives exactly the allowed slack.

For a fixed candidate argument set $D$ as above, choose a positive integer
$d$ such that $C+11(d-1)<11|D|$. If a sample meets the 10% target, at least
$d$ of those arguments must be missing one or both applications. By
`pass_risk` the probability of a pass is therefore at most

$$\frac{1}{d}\sum_{a\in D}(m_{fa}^q+m_{ea}^q).$$

When both omission probabilities are bounded by $r$ for each argument,
`uniform_pass_risk` gives $2|D|r^q/d$. Only these two rows need coverage.
The rest of the workload may contain arbitrarily rare keys.

## What must a successful theory cost?

[LibraryCost.lean](../Hstar/EGraph/LibraryCost.lean) fixes a finite library
of candidate rules and a working set. Charge a nonnegative integer price
per included rule. Unit prices count clauses. Encoded lengths apply when
the encoding is additive. Reflexivity and transitivity are built in.

Remove a group of rules and saturate **all** remaining candidates.
If this already fails by comparison to any sound reference, every
successful sublibrary must contain a rule in the removed group
(`Hstar.EGraph.Horn.mandatory`). This follows from monotonicity.
The reference need not be available to the deployed engine.

* `cost_floor` adds up the cheapest required contributions from disjoint groups.
* `packing` allows overlap. Assign each group a weight, checking for each
  rule that its groups' combined weight fits within its price. The sum
  of group weights lower-bounds the cost of every successful sublibrary.
  Scaling to integer units permits fractional charges.
* `least_core` identifies an exact minimum when a successful subset consists
  entirely of individually necessary rules. If several alternatives suffice,
  a least subset need not exist.

[MinimalRules.lean](../Hstar/EGraph/MinimalRules.lean) verifies this on the
earlier example. Among the four optional clauses (two monotonicity clauses
and two directions of the extensional equation), `Example.full_core`
proves that a subset passes exactly when it includes **both** directions.
Thus two clauses suffice and one cannot suffice within this library.
`Example.minimum_cost` extends this to any additive prices.
`Example.sparse_empty` proves zero optional clauses suffice for the sparse
table. These are optima for the local key counts. A deployment requiring
extra inference rules for output consistency must account for them too.

## Joint rule and saturation budgets

[Checkpoint.lean](../Hstar/EGraph/Checkpoint.lean) makes partial results
comparable. Raw rows can change as new consequences arrive. At a checkpoint
close only reflexivity and transitivity on the current table. Use mutual
reachability to extract classes. `checkpoint_sound` proves soundness for
sound rules. `checkpoint_mono` proves that more rounds, rules or workspace
can only decrease the number of retained keys at equal or greater round
count. `checkpoint_final` recovers the full table's class key. Output
consistency on retained applications still needs checking.

[Budget.lean](../Hstar/EGraph/Budget.lean) defines executable search
`Hstar.EGraph.Horn.Problem.best` over a finite library and two budgets.

* The first budget limits the sum of rule prices.
* The second counts rule and assignment pairs in whole synchronous scans.
  With $m$ working terms and $r$ active clauses including the two built-in
  order rules, one scan costs $rm^3$. Charge final order closure separately.
  The reference extraction uses $m^2$ order scans, each with two clauses.
  These counts exclude term construction, table operations and the offline
  search over sublibraries.

For each affordable subset, run as many scans as possible up to $m^2$.
`best_round` proves this loses no opportunity. `Problem.attained` and
`Problem.best_le` prove that the reported count is achievable and minimal
over all affordable subsets and scan counts. `Problem.reaches` characterizes
the 10% test, `Problem.semantic_lower` checks the lower bound for a sound
library, and `Problem.eventual` recovers the saturated problem at sufficient
work. These results concern the selected library and engine. Exhaustive
search is intended for small libraries and validation of other optimizers.

[ScanExample.lean](../Hstar/EGraph/ScanExample.lean) proves the exact
threshold `Example.price_work`. For the full local table, the rule budget
must cover both directions of the equation and the scan budget must reach
$4\cdot3^3=108$. Together these suffice. At 108 checks, adding two optional
monotonicity clauses increases the cost per scan to 162. The larger theory
cannot finish a scan and stores more keys (`Example.larger_slower`).
The best achievable count remains monotone in both budgets
(`Problem.antitone`) because the smaller theory remains available.

## Incremental and distributed saturation

[Agenda.lean](../Hstar/EGraph/Agenda.lean) treats each rule and assignment
as a task. Run tasks with empty bodies first. When a new comparison arrives,
wake the tasks with that premise. Deduplicate tasks within each round and
test their bodies against the entire current table. `delta_step` and
`schedule_eq` prove agreement with every synchronous scan, including
intermediate results.

`linear_tests` bounds total body tests over the entire run by the number
of empty-body tasks plus the total number of instantiated premises.
Each new comparison triggers its subscribers at most once.
With at most $l$ premises per rule, `cubic_tests` gives at most
$r m^3(1+l)$ tests. `full_tests` also bounds tests by the cost of the
same number of full scans. The reference definition finds subscribers
by filtering. A fast implementation would index those lists. These
bounds exclude index building, lookup, deduplication and memory costs.

Workers with the same snapshot can divide tasks with arbitrary overlap
(`process_union`). [Distributed.lean](../Hstar/EGraph/Distributed.lean)
allows stale reads too. Each merge event uses a subset of known facts,
executes a subset of allowed tasks and adds the results to the table.
`History.upper` proves every intermediate table stays inside the least
closure, and `History.checkpoint_decreases` shows retained node counts
cannot increase at successive checkpoints.

For convergence, every enabled task with an outstanding in-scope conclusion
at the start of an interval must get a read containing its premises by the
end. No single worker needs the full table. If every start has such a
finite interval, `History.eventual` proves eventual equality with the
reference closure. If each interval takes at most $D$ merge events,
`History.bounded_delay` gives a bound of $m^2D$ events. This is a
scheduling hypothesis, with no assertion about network latency.

## Why the workload matters

[Grid.lean](../Hstar/EGraph/Grid.lean) proves a worst-case obstruction
in `Hstar.EGraph.Grid.no_constant_factor`. Fix the number of nullary names.
Even a total computable **numerical upper bound** on the semantic node
count cannot stay within any fixed factor on every finite workload.
The estimator receives a program code and a natural number specifying
the workload. It may spend arbitrarily much finite time. The theorem
applies whenever the counts returned by an engine satisfy these assumptions.

Here is the family. For a closed program $t$ and a Scott numeral $i$,
use the gated program $g_i=t\ i\ (\mathtt K\ i)$. Request all $n^2$
applications $g_i\ g_j$ with $0\le i,j<n$. Theorem `workload_eq` checks
that we charge exactly their application subterms, recursively.

* If $t$ returns a Scott numeral, each $g_i$ returns $i$. The numeral
  tests distinguish the children. The full table therefore needs at
  least $n^2$ application entries.
* If $t$ diverges, all $g_i$ denote bottom. The outer table needs at
  most one entry. `support_bound` counts the definitions too. The Scott
  numerals share a chain of predecessors, and each gate adds at most
  three more application nodes. By `semantic_bound`, the total including
  names is at most $C_t+4n$, with $C_t$ fixed independently of $n$.

Now let $t$ run a universal partial computation. If the estimator ever
returns less than the number of names plus $n^2$, the computation must
diverge. If it did this for some $n$ on every divergent input, searching
over $n$ would recognize nonhalting. This contradicts the halting theorem.
Thus `count_obstruction` gives **one** divergent program on which the
estimator charges at least the quadratic amount for every $n$. The ratio
exceeds every fixed factor eventually. The proof is nonconstructive.

A second formulation, `unbounded`, assumes only that the engine's key
mergers on gated terms are sound and that the existence of a merger at
some size is recursively enumerable. That means a procedure eventually
recognizes each positive instance and may run forever on negative ones.
This assumption allows changing the inference universe with the workload.

[SampledGrid.lean](../Hstar/EGraph/SampledGrid.lean) proves `sampled`.
Fix one of these adverse tables and retain only its pairs seen in sampled
programs. At sufficient depth and query volume, the probability of passing
the chosen factor test is at most any prescribed positive tolerance, using
the budget in `Floor.budget`. Indeed, a pass requires incomplete coverage.
The estimator can adapt to the retained subset.

This result conditions on selecting the table first. It gives no lower
bound on how often these tables occur under a fitted grammar, or on their
density in complete size shells. The 10% goal on representative workloads
remains open.

## Reproduce the checks

The four example theorems are `full_optimal`, `sparse_optimal`, `full_gain`
and `sparse_no_gain` in `Hstar.EGraph.Horn.Example`. The pinned statements
and axiom reports are in [Test/Headlines.lean](../Test/Headlines.lean).

```sh
lake build Hstar.EGraph.SampledGrid Hstar.EGraph.Distributed
lake build Hstar.EGraph.ScanExample Hstar.EGraph.RuleTest Hstar.EGraph.Branching
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.SampledGrid
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.RuleTest
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.StorageExample
lake test
```
