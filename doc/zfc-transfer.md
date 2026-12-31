# From set theory to program deductions

Adding one closed assertion to the [annihilator core](working-theory.md)
suffices for a theorem transfer from
Zermelo–Fraenkel set theory with choice (ZFC). The assertion says a
specific finite class theory has a well-founded membership graph on
the natural numbers. This is a large axiom of existence. Counting it
as one fact says very little about its cost or its naturalness.

See [callback sets](callback-sets.md) for smaller alternatives and a
comparison of the exact program terms. [Stage induction](stage-induction.md)
uses a strengthened version of the indexed presentation to export an
ordinary recursive equation.

## What transfers

[Graph.zfc_transfer](../Hstar/Oracle/WorkZFC.lean) connects three separate
judgments for each closed first-order membership sentence `p`.

1. A proof of `p` from finitely many instances of the [ZFC source axioms](../Hstar/Oracle/ZFCSource.lean)
   gives a derivation of `Graph.setGoal b p` in the program calculus.
   Both variants `b` of the annihilator core work.
2. Any derivation of this goal implies truth of `p` in the set part of the
   intended class domain. The domain uses Lean's universe of small sets.
3. [Graph.zfc_collapse](../Hstar/Oracle/WorkZFC.lean) turns source proofs
   of `p` and its negation into equality of any two finite program terms.
   In particular, consistency in the sense of keeping two programs apart
   implies source consistency.

The first assertion establishes **derivability**. Its Lean proof uses
classical completeness and gives
no practical procedure for compiling proof terms. Soundness uses a
separate construction of a countable elementary substructure of the
intended model. None of this derives the added assertion in the arithmetic
core or proves the conservativity of all rules checked in Lean.

## What the extra fact says

The whole extension is `Graph.Founded.theory b relational`. Its extra
fact is the arithmetic translation of `founded relational`. Here
`relational` is a fixed [list of twenty-six class axioms](class-models.md).
A binary relation on natural numbers is represented by one set of
numbers. A vertex represents a set when it is a member of some class.

The program goal for a sentence asserts a conjunction.

* There exists a graph satisfying the class axioms and external
  well-foundedness. Every nonempty subset of its vertices has a minimal
  member.
* On **every** graph satisfying the class axioms, the sentence holds
  after restricting its quantifiers to sets. This part does not assume
  external well-foundedness.

The distinction matters. With a proof from the finite class axioms,
the arithmetic core alone proves the second conjunct. In isolation
that conditional would also work for an inconsistent list of axioms.
The first conjunct makes the translation nonvacuous.
[Graph.setWitness](../Hstar/Oracle/WorkSetTheory.lean) shows that
certification of the extension entails existence of a well-founded
set model validating all the source schemas.

A proof about sets still needs a bridge to yield a fact about a
particular program. The interpretation does not identify arbitrary
completed programs with vertices. A class model can be countable
externally while its power sets are complete relative to its own
membership relation.

## Why a finite class theory suffices

The proof factors through first-order completeness for the exact
calculus implemented here. The [class axioms](class-models.md)
ensure that each set domain satisfies the ZFC schemas. Consequently,
any source theorem holds on the restricted domain of every such
structure. [Henkin.complete](../Hstar/Oracle/HenkinComplete.lean)
turns this semantic implication into existence of a membership proof
from the fixed list. The [relative arithmetic transfer](../Hstar/Oracle/WorkRelative.lean)
then compiles the finite proof under the extra assumption.

The completeness proof builds a countable countermodel from a
syntactically consistent finite list. Names are numbered in order
of introduction.

* [HenkinStep](../Hstar/Oracle/HenkinStep.lean) decides a formula
  consistently and introduces a fresh witness to a true existential or
  a false universal.
* [HenkinChain](../Hstar/Oracle/HenkinChain.lean) revisits each pair of
  formula and tuple of names arbitrarily late. Once all those names are
  in scope, each decision persists as a shifted hypothesis. An instance is
  accepted when provable at all sufficiently late stages.
* [HenkinQuotient](../Hstar/Oracle/HenkinQuotient.lean) identifies names
  under eventual provable equality. Substitution makes membership
  well-defined on this quotient. The truth lemma interprets acceptance
  in this model, contradicting any claim of semantic consequence with no
  formal proof.

## A conservativity theorem for translated sentences

[Graph.exact_image](../Hstar/Oracle/WorkExactImage.lean) puts an exact
boundary on discovery in this fragment. Let `s` be **any certified
extension** of the bundle and `p` any closed class sentence. Then

```
s proves the translated assertion of p
    if and only if
the twenty-six class axioms prove p.
```

For the reverse direction use the compiler. For the forward direction,
soundness gives truth of the universal implication on all graphs on
the natural numbers. Every model of the finite list is infinite.
Starting with the empty set, repeated singleton formation gives an
injection of the natural numbers. The [countable substructure lemma](../Hstar/Oracle/MembershipHull.lean)
therefore applies to **each** model. It transfers the implication to
arbitrary domains in the lowest universe. Completeness now supplies
a finite proof. In fact `Graph.reify` starts directly from a Lean proof
that the translated assertion is true.

Two useful consequences follow.

* `Graph.conservative_set_goal` specializes to the set goals above.
  Additional certified clauses can shorten proofs without adding any
  new set goals. The theorem covers neither arbitrary program claims
  nor more general observations about the model.
* `Graph.guarded_iff` gives the same characterization for the bare
  universal implication, already over the arithmetic core. The strength
  of **model existence** matters when extracting consequences, even
  though the two translations accept the same class sentences in their
  respective bundles. This is why a theorem-to-theorem map alone is a
  poor measure of foundational strength.

The [learning theorem](../Hstar/Oracle/WorkClassLearning.lean)
gives a complementary guarantee. If the **additions** are a finite list
of ground proof facts in this translation, certifying them is equivalent
to showing their conservativity over the bundle. In this direction the
**conclusions** may be arbitrary program claims. Even interleaving with
future assumptions preserves this result. See `Graph.learning_iff` and
[the definition of signed conservativity](conservative-learning.md).

| What may be added | Which conclusions are preserved |
| --- | --- |
| Any certified clauses | Translated class assertions |
| Certified translated class assertions | Every native claim in every extension |
| A native rule with a derivable internal [certificate](native-validity.md), assuming the eight bridges | Every native claim in every extension |

Exactness here is relative to the finite class calculus. The result
does not prove that the class calculus is conservative over ZFC.

## Working inside the extension

[Founded.modus and Founded.clash](../Hstar/Oracle/WorkAssertion.lean)
work even when the inputs have been discovered by program deduction.
The first detaches an implication, the second takes opposite translated
assertions to an arbitrary native equality. Both use the same graph when
specializing the universal implications. Neither needs the original set
proofs or an assumption of soundness of the current bundle. These are
proof transformations, with no additional clauses.

## What remains for proof strength

There are two specific missing reductions. First, the Lean proof uses
classical choice, propositional extensionality and quotient soundness.
A relative consistency proof in a weak arithmetic metatheory requires
tracking the resources of the reduction itself. A direct syntactic
compilation of the two axiom schemas into class operations would avoid
the nonconstructive search for a first-order proof.

Second, a class proof of an arithmetical statement about a program is
still a proof *inside the interpreted structures*. To get a native
conclusion, identify which interpretations of numbers and finite
observations agree with the ambient ones, then derive the corresponding
export in the calculus. External well-foundedness suggests starting
with finite observation certificates and then accessibility of a
computable relation. Neither export follows just from
`Graph.zfc_transfer`.

## Reproduction

The names `Graph` and `Henkin` abbreviate
`Hstar.Observation.Completion.Reflection.Work.Graph` and
`Hstar.Membership.Henkin`. The namespace `Founded` is in `Graph`.

```sh
lake build Hstar.Oracle.WorkZFC Hstar.Oracle.WorkAssertion Hstar.Oracle.WorkClassLearning
lake env leanchecker Hstar.Oracle.HenkinComplete Hstar.Oracle.WorkZFC Hstar.Oracle.WorkAssertion Hstar.Oracle.WorkExactImage
```
