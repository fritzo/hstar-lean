# From ranked proofs to rules on programs

The [finite proof translation](formal-reflection.md) gives a reference
calculus for full second-order arithmetic. The [projection algebra](projection-algebra.md)
supplies small rules applicable beyond arithmetic. A remaining design
question is how much of the reference calculus can be derived from a
compact collection of rules about programs. This is a proposal for the
next comparison, with checked results distinguished from open targets.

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

## The missing derivation

The key open target is a proof transformer out of `Reflection.Formal`
into a smaller calculus with explicit assumptions on existence.
One possible decomposition is as follows.

1. Retain the finite conversion checker. For the generated arithmetic
   instance, require certificates of the decoder equations. A constant
   constructor otherwise gives a formal contradiction.
2. Derive the zero-set induction rule from totality of a predecessor
   graph. The [tree scan](insertion-sets.md) suggests a parallel derivation
   for membership induction. Check the derivations in the target calculus,
   beyond the current semantic proofs.
3. Use ranked judgments for equation tests and nested exclusion. At rank
   zero a judgment tests equality of the two fields. At the next rank it
   excludes inputs satisfying the previous judgment. Reconstruct the
   Hilbert proof rules by manipulating finite certificates for these
   judgments.
4. Keep a separate existence scheme. For each eligible predicate on the
   data and each parameter environment, assert existence of one program
   whose zeros agree with the predicate at every datum. The full fragment
   allows all finite ranks. A complementary experiment restricts the
   scheme to solution sets of comparisons between two graph programs.
   [Witness retention](witness-reflection.md) transfers existing solutions
   into a subcollection. It cannot serve as the missing proof of
   existence in this plan.

The proof obligation is preservation of every reference derivation,
including open parameters and the same witness across all data.
A rank bound on a semantic check gives no such derivation by itself.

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
