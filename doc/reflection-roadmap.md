# From ranked proofs to rules on programs

The [binary presentation](binary-reflection.md) now gives two candidates
for a saturation comparison. Both translate every derivation in the
reference system for full second-order arithmetic, including open
formulas. The first uses 27 positive Horn clauses and the second uses
31 with [rank-zero shortcuts](compact-totality.md). They share the
[program equations](finite-sequents.md#equation-budget). The open
question is how many proofs survive at a fixed enumeration budget.

The first candidate has a checked round trip with the sixteen sequent
rules (`Board.exact_iff`). The second recovers the first induction fact
by two cuts and directly imports two forms of program order. The
theorems `Board.fast_full` and `Board.fast_sound` check the translation
and the model separately. The same [executable compiler](finite-sequents.md)
supplies the endpoints for both. `Spelling.meaning` checks their formula
interpretation under matching assignments. Names are relative to
`Hstar.Observation.Completion.Reflection`.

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

## How to compare candidates

A useful test would compare the same conclusions in saturated databases
with and without each family of derived rules. Hold the input basis,
weights and enumeration budget fixed within a comparison. Report numbers
of distinct intended conclusions, next the number of additional
equivalence classes occupied by their supporting programs, and separately
the work to reach saturation. Repeat with independently chosen weights.
Distinguish exact syntax sharing from equivalence after rewriting, and
count one conclusion only once even if many certificates prove it.

The membership example supplies a small control. The duplicate-insertion
input terms together cost 49 distinct application subterms, while the
compiled exclusion costs 272. A direct insertion law could be worth
keeping even if the general exclusion mechanism remains indispensable
for other goals. This is a hypothesis about search. The measurements
above do not estimate the fraction of proofs that survive a fixed
equivalence-class budget.

## Checked reductions

[Conditional reflection](fresh-reflection.md) establishes the
fresh-variable rule, stability, implication, both binders and the
encoding of a comparison by a single closed exclusion.
