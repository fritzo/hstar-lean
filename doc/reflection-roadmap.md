# From ranked proofs to rules on programs

The [callback presentation](loop-arithmetic.md) gives the
[full arithmetic translation](source-arithmetic.md) with one unary
predicate, thirteen Horn clauses and six closed equations in the Scott
instance. Any locally decoded orbit takes at most two more equations.
The same program compares outputs of loops and recognizes data. The
membership test can be ordinary order.

The preceding [iterator presentation](iterator-clauses.md) translates proofs of
[full second-order arithmetic](source-arithmetic.md) using thirteen
positive Horn clauses, one unary predicate and ordinary program
equations. [Seventeen clauses](ground-clauses.md) use two unary
predicates and store the rank operations. The polynomial version
of either presentation uses twelve closed equations beyond
application congruence and computation for substitution and constants.
Coverage of the datatype is one of those equations.

The preceding [guarded unary presentation](guarded-arithmetic.md) translates
every proof in the repository's full second-order arithmetic calculus.
It uses twenty positive Horn clauses above program conversion, two
unary relations and ordinary application. It requires no new binary
symbols. A [single guard equation](guarded-layers.md) suffices to use
any infinite certified finite polynomial datatype. It also supports
direct order rules for recursion on the whole datatype.

The [earlier unary presentation](unary-reflection.md) includes an
optional unary predicate `Known` for storing a theorem on its own key.
The [fixed-node experiment](unary-reflection.md#finite-experiments)
suggests trying direct order rules. It held the available applications
fixed and gives no estimate for full saturation.

The [binary presentation](binary-reflection.md) serves as a reference
calculus. Its eleven clauses for ranks reduce to
[four alignment clauses](twenty-clauses.md), and
[one fixed conclusion](existence-facts.md) expresses comprehension.
The unary rules recover the same unbounded entailments. The
[conversion audit](conversion-audit.md) separates fresh-variable
equational reasoning from ground saturation. The
[executable compiler](finite-sequents.md) supplies the endpoints.
Names below are relative to `Hstar.Observation.Completion.Reflection`.

## The algebra to keep

A single equation `P ∘ P = P` licenses the general rules for the
projection `P`. Here `∘` denotes composition, `≤` observation order and
`BOT` the least behavior. Write `Q` for another projection,
`D(P,Q,f) = P ∘ f ∘ Q` for normalization, and
`f *Q g = f ∘ Q ∘ g` for composition through `Q`.
Write `Total(P,f)` when every `x` satisfying `P x ≤ D(P,P,f) x`
satisfies `P x ≤ P BOT`. The following are checked Horn consequences
under the projection equations. A Horn rule infers one conclusion from
a conjunction of premises. A comma separates premises.

```
Total(P,g), D(P,P,f) ≤ D(P,P,g)                 => Total(P,f)
Total(P,f *P f)                                  => Total(P,f)
Total(P,f)                                       => Total(P,f *P f)
Total(Q,g *P f), D(P,Q,f) BOT = P BOT            => Total(P,f *Q g)
Total(P,f), P x ≤ D(P,P,f) x                     => P x ≤ P BOT
```

Rotation and squaring cost no chosen data representation. Binary union
deserves a separate policy. Even commuting normalized factors can fail
there for arbitrary projections. The [counterexample](projection-algebra.md#a-boundary-at-binary-join)
is a reason to distinguish general retracts from zero-set projections.

[Unique fixed points](unique-fixed-points.md) give a unary spelling of
the totality premise. It is equivalent to `UniqueFix D` together with
`D BOT = P BOT`, where `D = D(P,P,f)`. The same unary fact gives
fixed point fusion. On a presented datatype one particular scan
certifies uniqueness for every guarded recursion body.

For [presented datatypes](data-projections.md), the additional tests can
be shared. One example is the [membership scan](insertion-sets.md).
For two rule graphs, a *single* comparison checks inductive closure on
zeros and coinductive closure on nonzeros. The [matching compiler](matching.md)
shows when to remove the projections from this comparison. It needs
correctness of the raw graph programs on every input predicate.

## Separating inference from conversion

The [eighteen clauses](horn-reflection.md) now derive the reference
proof rules in a language with completed program indices. This includes
zero-set induction from predecessor totality and arbitrary ranked
induction by a separate existence scheme. All source derivations
translate, with open parameters. [Witness retention](witness-reflection.md)
alone supplies no missing existence principle.

The [finite instance](finite-sequents.md) now accounts for conversions
and checks the reduction with sixteen sequent clauses. The
[first space measurements](sequent-costs.md) cover guard choices,
rank alignment, totality and one use of comprehension.
A possible later restriction would supply existence
only for least solutions of comparisons between two graph programs.

## What local decoding buys

The [finite power set stages](program-sets.md#arithmetic-from-the-stages)
now pass the full translation. The same successor provably admits no
global decoder. [Guarded formation](../Hstar/Oracle/GuardedFormation.lean)
retains data membership while processing the recursive call and derives
case analysis from induction. The four closed data facts cover seed
formation, successor formation, decoding on data and one induction test.
Comprehension remains a separate clause.

The [shape construction](guarded-layers.md) gives a choice of two
guards. One enumerates actual constructor arguments. The other is
shared by all representations of the same shape and enumerates ordinary
trees. The latter also supports induction on images where constructors
forget their arguments. Mere enumeration of such images can hide a
failed induction step.

## Next comparisons

The [independent source](source-arithmetic.md) now translates to the
guarded unary calculus, which also admits [feedback](feedback.md)
between equations and proofs. [Formation equations](formation-equations.md)
replace three of the four initial judgments. One
[pointwise restriction rule](pointwise-restrictions.md) unifies
the exports. [Closure and comparison](seeded-closure.md) recover
the remaining induction fact from coverage. Can we in turn derive
coverage from a common algebra of constructors?
The whole-datatype induction and fusion rules are semantic consequences.
It is open which of them can replace clauses in that theory.

On the search side use full saturation over the available classes.
Report occupied application slots alongside the class count.
Recompute congruence when new nodes imply equalities. Compare direct
order rules on generated data against the shared tree versions, keeping
the enumeration distribution fixed. Count conclusions on common keys
and record costs to saturation separately.

Measure how far unary theoremhood and order suffice on independent
program distributions. The [first experiments](unary-reflection.md#finite-experiments)
supply terms for known workloads and withhold proof edges. The
[reference comparison](reflection-search.md) shows that literal tree
size alone rarely exposes the needed keys. Vary enumeration weights,
hold them fixed across rule variants and measure shared conclusions,
intermediate terms and work to saturation. In particular, include
longer chains where the middle judgment is useful in several proofs.

The [single complement equation](complement-masks.md) and
[sharp agreement rank](agreement-rank.md) reduce separate costs.
It remains open how often ordinary proofs need the rank-general
existence clause once the common cases are specialized.

## Checked reductions

[Conditional reflection](fresh-reflection.md) establishes the
fresh-variable rule, stability, implication, both binders and the
encoding of a comparison by a single closed exclusion.
