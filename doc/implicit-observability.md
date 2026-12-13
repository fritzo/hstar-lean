# Implicit observability and QLESS

What should count as an answer to a mathematical experiment? We treat
computations as experiments and axioms as revisable hypotheses.
We want to keep every program available for study, including partial
programs, while asking which conclusions are determined by the evidence.

**Working position.** Take a set of natural numbers seriously as a
determinate observable if a finite arithmetical specification has a
solution and all its solutions agree on that set. Allow the explanations
to disagree on auxiliary data. Ask separately how a finite investigator
could learn the answer. This is a proposed criterion for observability.
Its adequacy as a theory of scientific learning is open.

The case for keeping `QLESS` is provisional. Its total numerical decisions
fit this criterion exactly. Its positive observations go further. Some
excess is unavoidable if we want a uniform way to observe arbitrary
programs. Each total Boolean program can dispense with most of the oracle in
a precise sense. One hyperarithmetical subtable suffices for that
program on all inputs. Even programs that always return true can
collectively require every row. The two laws in step 5 already force
coanalytic hardness when they hold for all primitive recursive trees.
The issue is which experiments we lose if we weaken those laws.

For example, suppose two explanations give different comparison tables.
If they agree on every answer to an experiment, we can study the answers
without committing to either complete table. This resembles the
[extensional consumer](semiset-codes.md) that gives the same result on
every spelling of a behavior. The two invariance conditions concern
different choices, of model and of representative respectively.

## What Lean establishes

Use lightface complexity throughout, with no external set parameters.
An arithmetical formula can quantify over numbers and consult its free
sets. A predicate is analytic ($\Sigma^1_1$) if it has an existential
set quantifier followed by arithmetic, and coanalytic ($\Pi^1_1$) if
it has a universal one. The predicates with both descriptions are the
hyperarithmetical sets ($\Delta^1_1$).

In the combinatory calculus with substitution, constants and join
(SKJ), extend programs by the stratified comparison oracle
[`QLESS`](quoting-oracle.md). Write $Q$ for its least comparison table.

| Question about natural number inputs | Checked answer |
| --- | --- |
| Which sets have a finite program returning exactly the correct Boolean selector on every input? | Exactly $\Delta^1_1$ by [`computesPredicate_iff_hyperarithmetical`](../Hstar/Oracle/Strength.lean). |
| Which sets have a program returning the identity on members and bottom on nonmembers? | Exactly $\Pi^1_1$ by [`computesSemiPredicate_iff_coanalytic`](../Hstar/Oracle/Semi.lean). Bottom supplies no positive observation. |
| How difficult is membership in $Q$? | Complete for $\Pi^1_1$ under primitive recursive many-one reductions by [`tableIndex_coanalytic` and `coanalytic_reduces_to_tableIndex`](../Hstar/Oracle/Strength.lean). |

The distinction resembles that between computable decisions and
computably enumerable positive observations in ordinary programming.
The analogy has a limit. A finite trace can cite finitely many oracle
rows, but each cited row can require infinitary justification.
[`round_strict` and `no_finite_support`](../Hstar/Oracle/QLessContinuity.lean)
show that even the union of all finite semantic rounds misses true rows
and that one comparison step can require infinitely many premises.
A finite proof by induction may still cover all of them.

## Research programme

[Observability.lean](../Hstar/Oracle/Observability.lean) proves the first
two results. [HyperarithmeticalSupport.lean](../Hstar/Oracle/HyperarithmeticalSupport.lean)
proves the third. [Boundedness.lean](../Hstar/Oracle/Boundedness.lean) proves the fourth.
[TreeLaws.lean](../Hstar/Oracle/TreeLaws.lean) and
[Learning.lean](../Hstar/Oracle/Learning.lean) give the conditional
lower bound and the learning result in steps 5 and 6.

### 1. What must escape the boundary?

Let $U(e,n)$ be a fixed positive test for true on program number $e$
and input $n$. Require it to distinguish the two Boolean selectors
on total deciders. Leave its behavior on other programs unrestricted.
If $U$ were hyperarithmetical then so would be $D(n)=\neg U(n,n)$.
If every hyperarithmetical set has a total decider, a decider with
index $d$ for $D$ gives $U(d,d)\iff\neg U(d,d)$.

`diagonal_not_hyperarithmetical` proves the abstract argument.
`trueTrace_diagonal_not_hyperarithmetical` applies it to the
true trace in [`Strength.lean`](../Hstar/Oracle/Strength.lean). No internal
universal evaluator is needed. This rules out a hyperarithmetical
uniform observation relation. It leaves open how much stronger the
relation must be.

### 2. Which answers are forced by a specification?

Write $X$ for the observed set and $Y$ for auxiliary data. Require an
arithmetical formula $A(X,Y)$ with at least one solution and a unique
first component. Both membership and nonmembership in that component
are analytic. For either bit, ask for a solution exhibiting the bit.

Lean uses an equivalent presentation, `ImplicitlyObservable`. An
arithmetical condition admits at least one set of auxiliary data and
an arithmetical readout agrees on every bit across all admitted sets.
One can record the readout as a separate component by adjoining its
defining equation. The theorem `ImplicitlyObservable.hyperarithmetical`
proves the upper bound. For the converse, realize a hyperarithmetical
predicate by a total Boolean program and use the following explanation.

For a total Boolean program $p$, let $F$ be [`QLess.step`](../Hstar/Oracle/QLess.lean).
An explanation $R$ must satisfy $F(R)\subseteq R$ and never exhibit both
distinguishing Boolean traces on the same input to $p$. Let $X$ record
the true traces. Use [`arithmeticStep` and `observationMatrix`](../Hstar/Oracle/QLessArithmetic.lean)
to express these conditions arithmetically.

The table $Q$ witnesses existence. Every closed $R$ contains $Q$, so
monotonicity preserves the correct trace. Exclusivity excludes the other.
This proves agreement on answers under the totality hypothesis. Two
trace tests alone do not certify equality of arbitrary completed values.
`ComputesPredicate.explains` supplies the same witness $Q$ for every
total experiment. `ComputesPredicate.agreement` proves invariance, and
`implicitlyObservable_iff_hyperarithmetical` gives the equivalence.

### 3. How little evidence suffices?

Write $p(R,n)$ for the completed meaning of program $p$ on numeral $n$
using table $R$. For each $p$ total Boolean at $Q$,
`ComputesPredicate.support` proves

$$
\exists S\subseteq Q.\quad S\text{ is hyperarithmetical}
\quad\land\quad \forall n.\ p(S,n)=p(Q,n).
$$

Complexity refers to numerical row indices. The equality covers every
trace of the original program before any Boolean cast. The proof
leaves the chosen subtable free to omit consequences of its own rows.
In contrast, the explanations in step 2 contain every true row.

**Selection.** [Selection.lean](../Hstar/Oracle/Selection.lean) proves
numerical selection for total coanalytic relations. `Positive` presents
a predicate by a monotone arithmetical test of $Q$. For numerical
predicates this is equivalent to being coanalytic. This presentation
lets numerical quantifiers and conjunctions share the same oracle.

Convert each candidate witness to a tree that is well-founded exactly
when the witness works. Among successful candidates, minimize the rank
of the root, breaking ties by the witness index. An accessible node
has rank the supremum of the successors of its children's ranks.
`RankComparison.below_iff` gives a positive way to compare ranks.
The left node must be accessible. An ill-founded right node loses to
every accessible left node. The inductive rule requires each left
child to have some right child at least as high. This rule lets
`Positive.select` specify the unique winner without testing which
candidates are ill-founded.

**Support.** For each input, candidate Boolean answer and finite trace,
choose a finite list of true oracle rows witnessing that trace.
An empty list is allowed when the answer is wrong or the selector lacks
the trace. These exemptions are coanalytic because the answer is
hyperarithmetical and the selector is pure. Membership in the union of
the selected lists is coanalytic. So is nonmembership, since for every
obligation there exists a selected list omitting the row precisely
when every selected list omits it. Uniqueness matters here.
`comparison_support` recovers every required comparison from that
union. Monotonicity gives the other inequality for the program result.

**Why the order of quantifiers matters.** Given any true row, construct
a program that ignores its input, asks for that row and applies the
resulting identity to the true selector. Removing the row makes the
program return bottom. Thus `contains_of_preserves_true` forces every
true row even if we only preserve input zero for all implementations
of the constant true function. By `tableIndex_not_hyperarithmetical`
and `no_uniform_support`, no single sound hyperarithmetical subtable
can do this. The theorem concerns the evidence used by a program.
It supplies neither a procedure for finding the subtable from syntax
nor a justification of its rows from simpler rows.

### 4. Is there one ordinal bound per experiment?

Start with the empty table, apply $F$ at successors and take unions at
limits. Write $Q_\alpha$ for stage $\alpha$. [ComputesPredicate.bounded](../Hstar/Oracle/Boundedness.lean)
gives a single computable ordinal $\alpha$ at which the original total
Boolean program has its full meaning on every input. Here a presentation
is a primitive recursive well-order on a type with a primitive recursive
encoding. The stronger `bounded_rows` covers any lightface analytic
subset of true rows, including the subtable from step 3.

**Proof by attempted refutation.** [Refutation.lean](../Hstar/Oracle/Refutation.lean)
grows a witness for membership in the subset while trying to omit that
row from a closed table. Each marked row carries a trace of its pure
left side with a convergence certificate. At round $n$, check the first
$n$ candidate replies to every old challenge. A reply gives a finite
list of premises and a certificate covering the trace on the right.
Mark at least one premise of each successful reply and challenge it in
turn. An empty successful list ends the branch. On an infinite branch
the complement of the marked rows would be closed and omit a true row.

Fix a genuine membership witness. If all current traces are still
uncovered at a stage, every strictly smaller stage permits one more
move. Each successful reply has a missing premise at the larger
stage, so that premise admits a challenge at the smaller stage.
The move may depend on which smaller stage we choose. Thus
`Refutation.delay` bounds the stage by the rank of the current node,
including at limits. The [Kleene–Brouwer order](../Hstar/Oracle/ComputableOrdinal.lean)
on finite paths (extensions first, siblings in numerical order)
presents an ordinal above the root rank. The proof gives no algorithm
for selecting a valid bound from arbitrary program syntax.

### 5. Is the excess complexity necessary?

[TreeLaws.hard](../Hstar/Oracle/TreeLaws.lean) gives a conditional
lower bound. Let $F$ be any monotone rule on sets of rows and $Q$ its
least fixed point. For every primitive recursive child relation,
suppose there is a family of queries $q(n)$ whose numerical codes are
primitive recursive in the node $n$. Use an injective coding of rows.
Two laws suffice.

1. **Introduction.** If all child queries belong to $Q$, so does the
   parent query.
2. **Deletion.** For each child $i$ of $n$, the parent query is absent
   from $F(Q\setminus\{q(i)\})$.

By monotonicity, any one-step derivation from a subset of $Q$ must
therefore use each child. Intersect $Q$ with the rows whose every
preimage under $q$ is accessible (admits well-founded induction).
Deletion makes this smaller table closed, so leastness gives equality.
Introduction proves the converse by induction. Thus `TreeLaws.mem_iff`
identifies the query with accessibility, forcing hardness for
$\Pi^1_1$. Each child relation may use its own compiler.

This weakens the [original hypothesis](../Hstar/Oracle/QLessInduction.lean)
of an exact equation at every hypothetical table. Checking the equation
only at $Q$ would be insufficient. The constant rule returning every row passes
that test for a self-loop and accepts the loop (`unfolding_insufficient`).

For `QLESS`, `treeLaws_uniform` supplies both laws. The stronger
one-round equation gives `query_stage_iff`. A node enters precisely
at the successor of its well-founded rank, with inaccessible nodes
absent forever. This explains the cost of supporting these tree
queries. Whether a different interface could avoid supporting them
while retaining the same total experiments remains open.

### 6. What can a finite investigator learn?

[Learning.lean](../Hstar/Oracle/Learning.lean) studies a protocol
with a supplied well-order. Fix one primitive recursive presentation
as in step 4. At each position apply the comparison rule to the union
of all earlier answers. Keep every positive answer. Each input has two
primitive recursive row requests, one for membership and one for
nonmembership. The correct one must arrive by the end of the order.
The other must never arrive, even in the full table.

**Exact power.** `learns_iff_hyper` gives exactly $\Delta^1_1$.
Even one positive request with a guaranteed deadline for true
instances suffices for this characterization (`LearnedBy.hyper` and
`learnedBy_of_hyper`). The second request lets us wait for positive
evidence in either case.

- **Upper bound.** A set of numbers records which rows appear at
  each position. The condition `History.Valid` on this record is
  arithmetical. There is a record and well-founded induction forces
  all valid records to agree at every position. Step 2 now gives
  `rows_hyper`, so reading a row at the end is hyperarithmetical.
- **Lower bound.** Reduce membership to a row using coanalytic
  completeness. The image of the positive inputs is analytic, hence
  bounded by step 4. Repeat for the complement and use the later
  deadline.

**What the order buys.** Every true row appears by some presented
stage (`covered_iff`). No such stage contains all rows (`stage_ne_table`).
Even a stream of sound batches whose membership relation is uniformly
arithmetical misses a row (`misses_row`), whether or not the batches
grow monotonically. Thus [relative convergence](semiset-codes.md)
still needs a source of evidence.

**Exact common bound.** [ClosureOrdinal.lean](../Hstar/Oracle/ClosureOrdinal.lean)
defines `cutoff` as the least upper bound of all ordinals satisfying
`Presented` (`cutoff_spec`). To see why this supremum exists, choose
one presented bound per true row. There are only countably many
rows, and at the supremum of the chosen bounds all have arrived.
Every presented stage is incomplete, so every presented ordinal is
strictly smaller than that supremum.

The table grows strictly up to this bound (`stage_strict`) and equals
the full table exactly from there on (`stage_eq_iff`).
`preserves_true_iff` gives the same threshold for preserving just
input zero across all implementations of constant truth. Each such
program individually has a smaller bound by step 4. Thus the bound for any one experiment
is smaller than the bound for the language. The formal statement
uses `Presented` throughout. Identifying it with other conventions
for ordinal notations would require a separate equivalence proof.

The protocol assumes an external proof of well-foundedness.
A finite description of the ordering does not supply that proof.
Even the first round already decides pure contextual order.
No ordinary algorithm for running the rounds or recognizing
valid deadlines follows. In particular the theorem does not show
that a predicative investigator can certify every required ordering.

[Finite ranking certificates](ranking.md) supply this proof for a
restricted language of natural counters with resets. They can justify
infinitely branching queries beyond all finite rounds. There is a
general limitation even for a single computable child relation.
By [`certificate_bound`](../Hstar/Oracle/CertificateLimits.lean),
any one sound arithmetical checker has a uniform computably presented
bound on the ranks it certifies.

[TreeRules.lean](../Hstar/Oracle/TreeRules.lean) gives
[finite rules and a decision procedure on closed finite regions](quotation-sequents.md#tree-queries).
These have a different cost model. Checking a negative certificate
only inspects pairs in a finite list. Accepting a positive result
from pruning requires independent evidence of coverage.

For review, run `lake build Hstar.Oracle.Learning Hstar.Oracle.TreeRules`,
then `lake test` for the statements and axiom checks. Replay each
module separately with `lake env leanchecker --fresh Hstar.Oracle.Learning`
and `lake env leanchecker --fresh Hstar.Oracle.TreeRules`. For the
common bound, build `Hstar.Oracle.ClosureOrdinal` and run
`lake env leanchecker --fresh Hstar.Oracle.ClosureOrdinal`.

## Reading and cautions

- [Feferman, *Predicative Foundations of Analysis*](https://math.stanford.edu/~feferman/papers/pfa.pdf).
  The Feferman–Schütte ordinal $\Gamma_0$ bounds a classical account
  of autonomous predicative justification. It lies below the Church–Kleene
  ordinal $\omega_1^{CK}$, the supremum of the computable ordinals.
  Our proposal concerns definability and leaves justification open.
- [Simpson, *Implicit definability in arithmetic*](https://sgslogic.net/t20/papers/impdef.pdf).
  Compare arithmetical singletons with sets definable from such a
  singleton. Our specification permits multiple auxiliary witnesses.
- [Pohlers, *Computability Theory of Hyperarithmetical Sets*](https://www.uni-muenster.de/imperia/md/content/logik/Skripte/pohlers._computability_theory_of_hyperarithmetical_sets.pdf),
  especially Theorems 7.2.8 and 7.4.5 on boundedness and weak
  uniformization. See steps 3 and 4.
- [Montalbán, *Indecomposable linear orderings and hyperarithmetic analysis*](https://math.berkeley.edu/~antonio/slides/singapore.pdf).
  Taking exactly the hyperarithmetical sets as the set universe over
  the standard natural numbers changes the interpretation of some
  assertions. A computable ill-founded order can lack a hyperarithmetical
  descending sequence. Absence of an observable counterexample need
  not imply unrestricted well-foundedness.
