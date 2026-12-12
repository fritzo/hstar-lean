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
collectively require every row. Whether useful comparison laws alone
force this much complexity remains open.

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
proves the third. Steps 4–6 are research targets.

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
limits. Write $Q_\alpha$ for stage $\alpha$. Seek a computable ordinal
$\alpha$ for each total Boolean program such that $Q_\alpha$ suffices
on every input. A computable ordinal admits a computable well-order
presentation. Their supremum is the Church–Kleene ordinal
$\omega_1^{CK}$.

**Proposed proof by attempted refutation.** Build one computable tree
for the whole subtable $S$ from step 3. Start by guessing a row in $S$
and grow an analytic witness for membership one digit at a time. In
parallel, try to show that this row is absent from a closed table.
Keep a finite list of rows claimed absent. For each, choose a trace
of its pure left side with a convergence certificate. For every
candidate finite list of premises and convergence certificate covering
that trace on the right, mark at least one premise absent. A successful
empty list ends that branch. Schedule all obligations fairly, including
those generated later. All local checks should be decidable.

On an infinite branch the complement of the marked rows would be
closed and would omit a row of $S$, contradicting $S\subseteq Q$.
The crucial next lemma should relate the tree rank to the actual
stage of entry. Fix a genuine membership witness. If all marked rows
are absent from $Q_{\alpha+1}$ and each already chosen trace is still
uncovered there, extend the branch one step preserving these conditions
at $Q_\alpha$. For a new trace use failure of the step rule. For a
challenged list use an absent premise. At limits use monotonicity.
Try induction on $\alpha$ to bound the ranks of all delayed rows by
the rank of this one tree, then use the computable Kleene–Brouwer
ordering of its nodes (extensions first, siblings in numerical order).
This would give existence of a bound without an algorithm for finding
one from arbitrary program syntax.

### 5. Is the excess complexity necessary?

Start with [`mem_qlessTable_iff_acc`](../Hstar/Oracle/QLessInduction.lean)
and [the tree queries](../Hstar/Oracle/QLessTrees.lean). Isolate laws
that let a model uniformly express the least predicate containing a
node whenever it contains all its children, for any computable child
relation. This would force hardness for $\Pi^1_1$ by well-foundedness.
Then weaken the laws. Which follow from independently useful comparison,
recursion and quotation rules? The diagonal argument alone gives no
minimality theorem for `QLESS`.

### 6. What can a finite investigator learn?

[Relative convergence of extensional names](semiset-codes.md) assumes
a supplied stream of sound facts with sufficient coverage. Ask how
the stream is obtained. A computable sequence of binary guesses
stabilizing on each input reaches exactly $\Delta^0_2$, the sets
computable with a halting oracle, by the limit lemma. A monotone
computable enumeration of positive facts reaches only computably
enumerable sets.

Specify what an experiment receives, what it can revise and what counts
as success. Try nested limits or induction over a supplied well-order.
Account for the evidence that the order is well-founded. For each
protocol, seek upper and lower bounds and identify sound finite
[sequent rules](quotation-sequents.md) for E-graph saturation and
local term reduction. Keep revisable guesses distinct from established
E-class equalities.

## Reading and cautions

- [Feferman, *Predicative Foundations of Analysis*](https://math.stanford.edu/~feferman/papers/pfa.pdf).
  The Feferman–Schütte ordinal $\Gamma_0$ bounds a classical account
  of autonomous predicative justification. It lies below $\omega_1^{CK}$.
  Our proposal concerns definability and leaves justification open.
- [Simpson, *Implicit definability in arithmetic*](https://sgslogic.net/t20/papers/impdef.pdf).
  Compare arithmetical singletons with sets definable from such a
  singleton. Our specification permits multiple auxiliary witnesses.
- [Pohlers, *Computability Theory of Hyperarithmetical Sets*](https://www.uni-muenster.de/imperia/md/content/logik/Skripte/pohlers._computability_theory_of_hyperarithmetical_sets.pdf),
  especially Theorems 7.2.8 and 7.4.5 on boundedness and weak
  uniformization. These are starting points for steps 3 and 4.
- [Montalbán, *Indecomposable linear orderings and hyperarithmetic analysis*](https://math.berkeley.edu/~antonio/slides/singapore.pdf).
  Taking exactly the hyperarithmetical sets as the set universe over
  the standard natural numbers changes the interpretation of some
  assertions. A computable ill-founded order can lack a hyperarithmetical
  descending sequence. Absence of an observable counterexample need
  not imply unrestricted well-foundedness.
