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
