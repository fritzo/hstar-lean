# What survives a change of description?

A program has two lives here. We can run it in a context and ask whether
it succeeds. We can also count its symbols, give it probability, edit a
leaf, or wait for it to finish. Two programs can agree in every experiment
of the first kind and disagree in every experiment of the second.

Try a small change. Replace a closed program `x` by `K x u`, where `u` is
any closed program. The constant combinator `K` discards its second
argument. We have found another spelling of the same answer. Have we
learned anything?

* A type test gives the same verdict.
* A prover can reuse the equality in every enclosing expression.
* A searcher has another place to edit, perhaps an enormous dead branch.
* A statistician who had counted only `x` may have missed most of the
  probability of that answer.

This is a reading map organized by **which questions a representation
preserves**. The linked results are entry points into the proofs. The
comparison below distinguishes checked results from paper arguments.
The last section proposes experiments.

## 1. From a bit to a behavior

The language **SKJ** builds programs by application from substitution
`S f g x = f x (g x)`, erasure `K x y = x`, and join `J x y`.
Application associates to the left. A probe is a closed program supplied
with the value under test. Its bit is one if evaluation can succeed.
**BOT** fails on every argument stack and **TOP** succeeds on every stack.

Write **H\*** for closed programs identified when every context gives
the same success bit. Write `x ≤ y` when every success of `x` is also
a success of `y`. The [context lemma](observations.md) lets us use finite
argument stacks to compare behaviors. [Closed probes](../Hstar/Diffusion/BehavioralMetric.lean)
give the same order (`le_iff_lhsAccepts`). There is a subtle difference
between these two instruments.

Take the pairs `(I, BOT)` and `(BOT, I)`, where `I` is identity. A Church
pair hands its two fields to a supplied function. Consider two experiments.

* Open the pair once and apply its first field to its second. Both pairs
  fail, and their join fails too.
* Project the first field from one use of the input and the second from
  another. Apply the former to the latter. Each pair alone still fails.
  On their join both projections give `I`, so the experiment succeeds.

A stack observes the join as a union. A program holding the join as an
argument can use it twice. This is the small example I would keep in view
while reading [join degrees](join-degrees.md),
[boxed syntax](semiset-codes.md), and
[`exists_mixed_probe_bonus_and_false_positive`](../Hstar/Diffusion/BehavioralPatching.lean).
A fair coin choosing one whole pair before the experiment gives success
probability zero in the second experiment. A join and a mixture answer
different questions even on two alternatives.

## 2. From a behavior to a family

There are several ways to keep a choice coherent.

| What must stay together? | How the proof does it | What can still vary? |
| --- | --- | --- |
| Uses of an input in a successful computation | [Böhm cover](bohm-approximation.md) supplies one finite approximation below the input | The approximation can depend on the observation |
| Both fields of an admissible pair across a finite batch of finite casts | [`FiniteShape.shared_exact`](sampling-a.md) supplies one exact pair | The pair can depend on the whole batch |
| The syntax offered to a consumer | [Box each tree](semiset-codes.md) by passing it whole to the consumer before joining results | The collection of known spellings can grow |
| References to a running computation | [The shared machine](../Hstar/LambdaKappa/SharedMachine.lean) represents repeated structure by references | Cost depends on the representation and machine |
| Random quantities in a ratio | [Nested inference](inference/nested-inference.md) specifies their joint distribution | Changing the coupling can raise or lower variance |

The first three concern logical witnesses. The last two invite comparisons
with them. A shared proof witness supplies neither a runtime bound nor a
variance bound.

The [affine data](data-as-affine-terms.md) question comes one step
earlier. Who gets to request a second use? An affine expression uses
each bound variable at most once. A Church numeral for two calls its
argument twice. A Scott numeral lets the caller inspect one constructor
and decide whether to continue. Moving that decision across the interface
changes which programs count as data.

**Why types sit near the center.** A closure enlarges each input and
applying it twice does nothing further. Its fixed values are its inhabitants.
The combinator **A** collects pairs of programs `(r,s)` satisfying
`r (s x) ≤ x` for all inputs `x`. An exact pair gives equality throughout.
The [main theorem](a-characterizations.md) identifies a finite program
with the least upper bound of admissible pairs, even allowing completed
pairs. There are three separate achievements here.

1. The specification names a value in a larger space.
2. A finite program has exactly that value. Some equally short
   [specifications of suprema](semantic-suprema.md) have no pure program.
3. After suitable casts a single instance can attain the result.
   [Finite tests](intersection-lowering.md) can make such values cheap to
   compare. [Stopping](a-lowering.md) can still be hard to certify.

One can follow this back to programming languages. A cast applies a closure
to a value. The [System F compiler](system-f.md) translates an explicitly
typed language with quantification over types into the same untyped
calculus. Types themselves become values that programs can apply.

The distinctions show up within one data type. On
[Scott natural numbers](../Hstar/Counterexamples/NatSpineSample.lean),
a comparison can have a small witness even when **every** finite join of
instances misses the whole infinite spine. Conversely an
[infinite antichain](../Hstar/Pomagma/SamplingOrder.lean), a family of
mutually incomparable values, can coexist with eventual exact sampling.
Counting inhabitants alone seems a poor guide to what can be observed.

## 3. Three ways to take a limit of programs

Suppose each experiment eventually gives its final answer. What may
happen along the way? [ProbeGap](../Hstar/ProbeGap.lean) proves both
inclusions below are strict (`strict_hierarchy`). Read each row as
requiring **some** sequence of pure programs with the stated properties.

| What can happen before each answer settles? | Which tables can we reach? |
| --- | --- |
| Every yes is retained forever | Completed behaviors |
| A yes can be withdrawn, but must be true in the final table | Points of the sobrification, or explained tables |
| Even a final no can receive a temporary yes | All limits of predictions |

The middle row is `explained_iff_settles_below`. To build the sequence,
match all probes up to each successive syntax depth with a program that
introduces no forbidden successes. Conversely, for a finite batch wait
until all its answers have settled. The program at that stage explains
the batch and fits the whole table. Neither direction gives an effective
way to recognize when to stop.

The [observation completion](completed-observations.md) takes unions of
stack profiles. A profile lists the stacks on which a value succeeds.
Every success in a completed value has support from a pure behavior below
it. Those lower behaviors are directed, meaning any two have a common
upper bound among them. Their join works.

The [behavioral metric](../Hstar/Diffusion/BehavioralMetric.lean) instead
puts positive probability on each closed probe, with total mass one.
Distance is the probability of disagreement. A sequence is Cauchy
(its late terms become arbitrarily close to one another) exactly when
each probe bit eventually settles. Indeed a single changing bit costs its
positive weight, and a finite set of bits carries all but arbitrarily
little weight. Thus the metric completion records all limiting bit tables.
The choice of positive weights affects rates but leaves these tables unchanged.

### Which tables describe values?

[ProbeTable](../Hstar/ProbeTable.lean) records a completed value by running
every pure probe on it using completed application (`mem_answers`).
The table determines the value and reflects its order (`answers_le_iff`).
Say a pure program **fits** a proposed table when it introduces no
forbidden successes. The theorem `exists_answers_iff` characterizes the
tables of completed values by two conditions.

1. For every finite batch of probes, one fitting program matches all
   their answers, including the negatives.
2. The join of any two fitting programs still fits.

The second condition matters to the proof because a nonlinear probe can
succeed only after a join. Together these conditions let us reconstruct
the value by taking the union of stack profiles of all fitting programs.
The admissible pairs below satisfy the first condition and fail the second.
Fitting quantifies over **all** probes. Checking a finite data set
alone cannot establish it.

### Where does topology enter?

Take the **positive observation topology** on pure behaviors. A basic
open set requires finitely many successes. It makes no demands about
failures. Call a table **explained** when it satisfies condition 1 above.
For any table, the family of fitting programs is closed. Each forbidden
success rules out an open set.

An **irreducible** family is nonempty and any two open sets meeting it
also meet it together. The points of the **sobrification** are the
irreducible closed families. [ProbeTopology](../Hstar/ProbeTopology.lean)
checks the following correspondence (`explainedEquiv`).

* From an explained table take its fitting behaviors. Two finite lists of
  successes witnessed in this family have a shared witness by condition 1.
* From an irreducible closed family take the union of the probe answers of
  its members. Irreducibility combines each finite batch. Any behavior
  outside the family has a finite positive neighborhood disjoint from it,
  so cannot fit the table.

These operations are inverse. The theorem `realizable_table_iff` says that
such a family represents a completed value exactly when it is **directed**,
meaning any two members have a common upper bound in the family.
This is a correspondence on points. Irreducibility alone falls short.

### The middle gap comes from the pairs defining A

Take the table of all probes that succeed on **some** admissible Church
pair. Remarkably, [the same width samples](../Hstar/A/Topology.lean)
used to study A settle on this entire table (`sample_settles`).
Every sample is admissible, so it never reports a forbidden success.
A probe on an encoded pair is itself a callback on the two fields.
This is why the earlier topology of callbacks applies (`continuous_pack`).

Now ask the following question of an input `z`. Project its first field,
project its second field independently, and compute

```text
first(z) (second(z) BOT).
```

On every admissible pair `(r,s)` the result is BOT, since
`r (s BOT) ≤ BOT`. Consider the following two admissible pairs.
Here DIV is the greatest strict function. It sends BOT to BOT and TOP to TOP.

| Input | First field | Second field | Test result |
| --- | --- | --- | --- |
| Strictness pair | DIV | BOT | BOT |
| Safety pair | BOT | TOP | BOT |
| Join of the two | DIV | TOP | TOP |

Both pairs fit the table. Their join introduces a forbidden success
(`mixed_pair_success`). Any common upper bound does too. Hence the
closed family of **all** fitting behaviors is irreducible but fails directedness
(`exists_irreducible_closed_not_directed`). It is important to take all
fitting behaviors here. The displayed two pairs alone need not witness
the other predicted successes.

This also refutes joint continuity of binary join (`not_continuous_join`).
If the successful test on the join persisted on an open rectangle about
the two inputs, irreducibility would put one admissible pair in both
neighborhoods. Joining that pair with itself returns the pair, which
fails the test.

Thus **the observation completion misses a point of the sobrification**.
A itself remains the exact supremum of admissible pairs. Taking that
supremum permits mixed observations that a shared pair cannot support.
Even a perfect prediction of which experiments can succeed on a single
pair is different from predicting experiments on the supremum.

### What if we never take back a yes?

[ProbeLimit](../Hstar/ProbeLimit.lean) calls a sequence settled on a
table when each probe eventually gets its final answer. Different probes
can settle at different times.

**A table describes a completed value exactly when some sequence of
pure programs settles on it without ever losing a success.**
This is `exists_answers_iff_monotone`. It concerns the existence of
such a sequence. Other sequences reaching the same table can backtrack.

* Starting with a completed value, use `answers_finite` to match
  successively larger finite sets of probes with pure lower approximations.
  Keep the running join. It remains below the value, so even a new
  nonlinear success is safe.
* Starting with an increasing sequence, take the union of its profiles.
  Any success on the union already occurs at a finite stage by
  [`embed_app_le_iSup`](../Hstar/Oracle/CompletedConstants.lean).

The theorem `settles_iff` connects this order statement to prediction.
For every critical or subcritical grammar in the behavioral metric,
settling on a specified table is equivalent to the probability of
disagreement with that table tending to zero. The proof uses summability
in one direction and positive weight on each probe in the other.
These proofs do not require a computable sequence or give a stopping rule.

### What if we allow temporary false positives?

The theorem `exists_unrealized_limit` gives a sequence that settles on
a table outside the observation completion. Even one of its yes answers
has no fitting pure explanation (`exists_unexplained_success`).
So the obstruction arises before we even ask about joining explanations.

* **A table outside.** Take the increasing pure sequence `t₀, t₁, …` from
  [`not_compact_top`](../Hstar/Oracle/Transfer.lean). Its supremum is TOP
  and each stage is strictly smaller. For each index `n`, choose a pure
  program `fₙ` accepting TOP and rejecting `tₙ` by
  [`exists_lhs_separator`](../Hstar/Diffusion/BehavioralMetric.lean).
  It rejects every earlier stage too. Now regard the programs themselves
  as data. Pass to a subsequence on which every probe bit settles.
  To do this, successively keep an infinite subsequence constant on the
  next bit and take the diagonal.
* **The contradiction.** Among those probes are “apply the given program
  to TOP” and “apply it to `tₘ`” for each fixed index `m`. The limit
  answers yes to the former and no to every latter question. No completed
  function can do this. A fitting pure explanation for the yes at TOP
  must already succeed at some finite stage by `embed_app_le_iSup`.
  That would contradict one of the no answers.

Here is the whole obstruction in a table. Each cell asks whether
`fₙ tₘ` succeeds. A question mark is an answer we never needed.

| Function | t₀ | t₁ | t₂ | … | TOP |
| --- | --- | --- | --- | --- | --- |
| f₀ | no | ? | ? | … | yes |
| f₁ | no | no | ? | … | yes |
| f₂ | no | no | no | … | yes |
| limiting answers down the columns | no | no | no | … | yes |

**Further paper consequence.** Each program row eventually says yes as we
move right, by the same directed supremum law. Each finite-stage column eventually says no as we move
down. Consequently even the **success bit of application** has no jointly
continuous extension to the product of the metric completion with itself.
Along the chosen subsequence the function inputs converge, and the argument stages
converge to TOP on every probe. Using TOP throughout gives yes, while
using the matching stage throughout gives no.

Lean checks the order and prediction statements directly on tables.
The identification with the abstract metric completion and the joint
continuity consequence above are paper arguments.

This gives a possible meeting place for learning and semantics.
A predictor can settle every fixed experimental question while its
answers collectively violate a law of programs. A stronger guarantee is
available in [`exists_bohm_patch_chain`](../Hstar/Diffusion/BehavioralPatching.lean).
It builds an increasing sequence by adding patches below a given pure target using its true
labels. The metric tail bound measures remaining disagreement. The order
invariant explains why the approximations fit together.

Two other boundaries deserve their own names. [Positive observations of
admissible pairs](../Hstar/A/Topology.lean) let one sample sequence
converge to every pair. That topology records successes only. And
[oracle representation](../Hstar/Oracle/Representation.lean) asks which
completed values a program with an extra primitive can express, using
the complexity of deciding which pure behaviors lie below a value.
Even an oracle returning a completed value must respect the law above.

### When does independent reuse respect duplication?

[ProbeAlgebra](../Hstar/ProbeAlgebra.lean) gives the points of the
sobrification an application operation. For families `F` and `X`, choose
a function in `F` and an argument in `X` independently, apply them, and
take the positive closure of the results. This works because a separately
continuous operation sends two irreducible families to an irreducible
image (`irreducible_image₂`). First reconcile the two demands on the
function while holding the arguments fixed. Then reconcile the demands
on the argument using that same function.

The equations for composition (B), exchange (C), erasure (K), and
identity (I) survive. The duplication equation for S has a sharper
answer. Write application by juxtaposition, and interpret a pure
combinator as the closure of its singleton. Then

```text
S F G X ≤ F X (G X)
```

in the inclusion order. The left side shares one choice from X.
The right side can make two independent choices. The theorem
`Point.realizable_iff_subs` says that equality for every F and G
characterizes exactly the points representing completed behaviors.

**One experiment suffices** (`Point.directed_iff_test`). Take F to be
join J and G to be identity I. Sharing joins each member with itself.
Independent choice joins arbitrary members. Thus equality asks exactly
whether the closed family contains the join of any two members.
Conversely, if the family is directed, replace the two independent
choices by a common upper bound. Monotonicity and downward closure
give the full equation. The admissible pairs above fail this test.

This also suggests keeping a tuple of choices together as a single
environment. The operation `Point.push` takes the closed image under
a continuous transformation of one behavior. It preserves irreducibility
and respects composition (`Point.push_comp`). This handles successive
changes of one encoded environment. It leaves the contextual rules for
live names and nested binders open.

### Can the completion itself remember a shared choice?

Yes, by taking a consumer as input. For a family W let `boxed W` be
the supremum of the programs `box x = λk. k x` over members x of W.
This is exactly the [existing enumeration](../Hstar/Oracle/Bind.lean)
used in the oracle development. The consumer receives a whole member
and may use it as often as it likes before the results are joined.

[ProbeBox](../Hstar/ProbeBox.lean) proves that for **arbitrary** families
the order of their encodings is exactly inclusion of their tables
(`boxed_le_iff`). Thus families with the same table have the same encoding.
For irreducible closed families the table recovers the family, giving an
order embedding of the sobrification into the completion (`Point.encoding`).
A point that cannot answer probes as an ordinary value can still
represent its answers as a function of the probe.

There is even a finite program for independent application. Given
encodings u and v and a consumer k, `runTerm` implements

```text
run u v k = u (λf. v (λx. k (f x))).
```

Theorems `runTerm_apply` and `boxed_ap` verify the program on completed
inputs and identify the output on two encodings. The implementation
uses only composition and exchange. This does not require the input
families themselves to have finite definitions.

Supplying identity forgets the choice and returns the ordinary supremum.
Reboxing can only increase the result. For a point of the sobrification
all of the following are equivalent (`Point.rebox_iff_subs` and the
preceding results).

* Forgetting and reboxing leaves the encoding unchanged.
* The family is directed.
* Its predictions are realized by a completed value.
* The duplication equation holds for all functions.

The admissible pairs give a finite example on both sides. Their encoding
is exactly the denotation of `A (λr s. box (pair r s))`
(`boxedPairsTerm_eq`). At identity it gives exactly A (`forget_pairs`).
It lies strictly below `box A` (`boxed_pairs_strict`), and the same
family strictly separates the two sides of the duplication equation
(`pairs_subs_strict`).

### What do the marginals forget?

[ProbeEnvironment](../Hstar/ProbeEnvironment.lean) tests a tuple of
behaviors by evaluating an open expression in that environment and
running a probe on the result. These successes generate the topology
on environments. A **joint family** is an irreducible closed set in
that topology. A **marginal** is the closed family obtained by reading
one coordinate.

A simultaneous substitution assigns an expression to each name. It
induces a continuous transformation of environments (`continuous_change`),
so its closed image transports joint families. Transport preserves
identity and composes (`transport_id`, `transport_comp`). Evaluating after
transport gives exactly the same point as evaluating the substituted
expression in the original family (`observe_subst`). This allows repeated
variables. All occurrences use the same original environment.

Take two names, a and b. Start with the admissible pairs, and compare
the closures of two sets of assignments.

| Assignments | Marginal of a | Marginal of b | Result of joining a and b |
| --- | --- | --- | --- |
| Give both names one pair | All pairs, closed | All pairs, closed | The original closed family |
| Choose a pair for each independently | All pairs, closed | All pairs, closed | A strictly larger family |

The separating observation is the mixed-field test above.
`same_marginals` checks both marginal equalities and the strict inequality.
In general the shared interpretation of an application lies below the
independent application of its two operand families
(`shared_le_independent`). The two-name example makes that inequality
strict (`shared_lt_independent`).

The environment results concern simultaneous substitution of ordinary
open expressions. They do not yet give contextual completeness for
nested shared binders or a verified translation of all joint families
to Church tuples.

### Replay the results

The table and limit modules use `Hstar.Observation.Completion`. The
topology, separation, algebra, boxing and environment modules use
`Hstar.Observation.Positive`.

```sh
lake build Hstar.ProbeBox Hstar.ProbeEnvironment
for name in ProbeTable ProbeLimit ProbeTopology ProbeGap ProbeAlgebra ProbeBox ProbeEnvironment
do
  lake env leanchecker "Hstar.$name"
done
```

## 4. From individual values to populations

Return to `K x u`. The **fiber** of a behavior is the set of all its
spellings. Passing from syntax to behavior raises several different
counting questions.

| Quantity attached to a fiber | What to retain | Reading route |
| --- | --- | --- |
| Shortest description | Minimum size | [Counting distinct classes at criticality](../Hstar/Diffusion/QuotientZeta.lean) |
| Probability of the answer | Sum of spelling weights | [Fiber entropy](fiber-entropy-conjectures.md) and [grammar mixtures](../Hstar/Diffusion/Quadratic/MarginMixture.lean) |
| Chance of moving to another class | Stationary flow between classes and mass of the source | [Reversible Markov quotients](markov-quotients.md) |
| Time to obtain an answer | A representative and execution evidence | [`cost_regression_exponential`](../Hstar/EGraph/CostSafe.lean) |
| What a prover can reuse | Certified equalities and separations | [The extensional atlas](extensional-atlas.md) and [proof complexity](proof-complexity.md) |

A particularly direct bridge is already checked.
[`quotient_behavioralJumpMean`](../Hstar/Diffusion/BehavioralEnergy.lean)
preserves mean behavioral distance traveled in one stationary step
for a finite reversible chain, with a critical or subcritical probe
grammar and observations that depend only on the class.
The [quotient energy identity](../Hstar/Markov/Quotient.lean) compares
functions constant on each class. This explains how a walk can improve
its worst relaxation rate while leaving mean observed motion unchanged.
The quotient transition redraws a spelling conditional on the class. A prover that
always picks the shortest spelling implements a different walk.

### What can an incomplete prover already get exactly right?

Suppose a cache has three distinct spellings with weights 2, 3 and 5.
The first two mean the same thing. A test accepts just those two.
Before their equality is proved the predicted probability is 5/10.
After merging it is still 5/10. Throw away the second spelling's weight
and it becomes 2/7. Discover a fourth accepted spelling of weight 10
and it becomes 15/20, even with perfect equality information.

This separates **discovery** from **identification**. On a fixed cache
with additive weights, any sound partition gives exactly the same mean
for a test constant on true classes. The test still needs to be supplied.
The relevant results are [`delayed_merge`](../Hstar/Inference/Discovery/Quotient.lean)
and [`truncation_error`](../Hstar/Inference/MissingMass.lean).
The latter bounds the remaining error for tests valued between zero and
one by the fraction of mass missing from the cache. A uniform prior over
distinct classes changes the problem completely.

## 5. Three ways to continue the conversation

* **Which observers preserve sharing?** For which probes does success
  on the supremum of an irreducible family imply success on one member?
  Join-preserving probes are a starting point. The pair test above
  shows what any broader criterion must exclude. Compare
  [genericity of A](a-genericity.md) with [join degrees](join-degrees.md).
* **How much does another proof buy?** Replay one stream of discoveries
  with different schedules of sound equality merges. Keep the spelling
  weights fixed. Track the semantic mean, number of stored classes, and
  work to find the next success. The first is a control. The other two
  might reveal when proof effort pays for itself. Compare
  [angelic search](angelic-search.md) with [optimal refresh](optimal-refresh.md).
* **When is a change of scale harmless?** Compare the triangle with
  [`noncommuting_limits`](../Hstar/Inference/RSA/OrderOfLimits.lean)
  for Rational Speech Acts, a model of speakers and listeners reasoning
  about one another. Even a positive two-by-two table with fixed support
  can exhibit the effect as rationality exceeds one. The limits there
  concern initial beliefs and reasoning depth. What uniform bound would
  permit exchanging limits in each example?

The first route asks what can exist, the second what is worth knowing,
and the third when a finite experiment can be trusted at another scale.
All three start by naming the observation we hope to preserve.
