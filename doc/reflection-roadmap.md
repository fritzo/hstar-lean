# From ranked proofs to rules on programs

The [unary presentation](unary-reflection.md) translates full
second-order arithmetic with twenty Horn clauses, two unary relations
and ordinary program application. It requires no new binary symbols.
The strongest current search results come from skipping packed proof
keys when order or direct theoremhood suffices. The optional unary
predicate `Known` stores a theorem on its own key. In a [fixed-node experiment](unary-reflection.md#finite-experiments)
with 65,536 classes a single derived order clause raised the number of
distinct arithmetic and finite-set conclusions from 29 to 77 of 77.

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

## Next comparisons

First compare the fixed-node experiment with closure under creation
of application nodes among existing classes. Start with small
carriers and report the occupied application slots alongside the
class count. Recompute congruence when new nodes imply equalities.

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
