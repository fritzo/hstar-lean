# A finite theory of classes via one membership graph

One ground fact adds a well-founded model of a finite class theory to the
[twelve-rule arithmetic core](working-theory.md). A closed proof in
the class calculus translates to an ordinary proof fact. Two opposing
proofs of the same sentence would identify **any two programs**.
[Graph.classTransfer and Graph.classModel](../Hstar/Oracle/WorkClassTheory.lean)
check the translation and its intended-model justification separately.

The stronger [twenty-six sentence presentation](../Hstar/Oracle/ClassOps.lean)
gives a set model of **Zermelo–Fraenkel set theory with choice (ZFC)**,
including every standard schema instance with parameters. A separate
[proof translation](../Hstar/Oracle/WorkSetTheory.lean) from ordinary
ZFC derivations takes first-order completeness as an explicit hypothesis.
[The integrated transfer](zfc-transfer.md) discharges it in Lean and
proves conservativity for the translated fragment.

## The sixteen class axioms

The source is [natural deduction](../Hstar/Oracle/MembershipProof.lean)
with equality, one binary membership symbol, and the
[sixteen sentences](../Hstar/Oracle/ClassAxioms.lean) called `withChoice`.
The first fifteen adapt Harvey Friedman's [*Simplified Axioms for Class
Theory*, sections 1–2](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2020/09/NBGAxioms091520.pdf).
The intended system is the finite presentation of von Neumann–Bernays–Gödel
class theory there. We expand sethood as membership in some class,
use class foundation, separate complement and binary union, and read
inverse union by membership. We add ordinary choice for sets in the
form of a transversal for disjoint nonempty sets. The [independent
reading](../Hstar/Oracle/ClassLaws.lean) checks indices and scopes
against formulas about any binary relation.

The theorem quantifies over proofs from that exact list. Friedman's
Theorem 3.21 gives an external argument for the underlying class theory.
There is a subtle issue in its last step discussed below.

## The twenty-six sentence presentation

Ten explicit closure conditions let us check the set theory directly.
The [extra sentences](../Hstar/Oracle/ClassOps.lean) ask for identity,
membership, constant maps, complement, converse, intersection,
composition, two projections that together cover all ordered pairs,
images of sets under partial class functions, and an inductive set
for the ordinary successor operation. Relations are classes of
Kuratowski pairs. Each operation is a separate first-order sentence.
We keep some redundant axioms for comparison with the smaller list.
Besides these ten operations and choice, the set interpretation uses
only extensionality, pairing, union, power set and foundation.

Two projections suffice for arbitrarily many variables. This is
the relation algebra idea of Tarski and Givant. See also Maddux's
[*Finitary Algebraic Logic*, Part II](https://www.researchgate.net/publication/378334722_FINITARY_ALGEBRAIC_LOGIC_PARTS_I_AND_II)
on pairing relation algebras. Here we use actual binary relations
and require the projections to be total functions. Store the
environment in a single set. To bind a variable, move to an environment
whose first projection is its value and whose second projection is
the previous environment. Joint surjectivity is enough. The projections
need no common inverse function. [Closed.represents](../Hstar/Oracle/MembershipRelations.lean)
constructs a relation for every first-order formula with two distinguished
variables and arbitrarily many parameters. [Operations.replacement and
Operations.separation](../Hstar/Oracle/ClassSchemas.lean) follow by
taking the image under a partial function, using partial identity for
separation.

Three different statements are checked.

1. In **every** class model of the twenty-six sentences, the sets
   satisfy [ZFC](../Hstar/Oracle/MembershipZFC.lean). This includes
   ill-founded models. Each schema ranges over actual finite formulas,
   with parameters from the model.
2. In the intended completion, [Graph.setModel](../Hstar/Oracle/WorkSetTheory.lean)
   certifies the arithmetic core plus one ground fact. Its truth provides
   an externally well-founded witness by `Graph.setWitness`. The
   [model construction](../Hstar/Oracle/ClassOpsModel.lean) uses the
   full class of ordered pairs satisfying each predicate in Lean and
   restricts to a countable elementary substructure. The semantic
   argument uses the strength of the ambient metatheory.
3. A [ZFC derivation](../Hstar/Oracle/ZFCSource.lean) specifies a finite
   list of explicit instances and a natural deduction. Its
   [soundness](../Hstar/Oracle/MembershipSound.lean) and the
   [restriction of quantifiers to sets](../Hstar/Oracle/MembershipSets.lean)
   show that every such conclusion holds in the sets of every small
   model of the finite class presentation. Turning this semantic
   consequence into a class proof is the explicit hypothesis of
   `Graph.zfc_of_complete`. It says that for every finite list and
   sentence, validity in all small models of the list gives a proof
   in our [particular calculus](../Hstar/Oracle/MembershipProof.lean).
   [Henkin.complete](../Hstar/Oracle/HenkinComplete.lean) supplies this
   implication. Opposing ZFC derivations collapse all program equations
   by [Graph.zfc_collapse](../Hstar/Oracle/WorkZFC.lean).

The reduction of contradiction proofs uses first-order completeness. It does not measure which weak base
theory can formalize the reduction. A proof obtained via completeness
need not resemble the supplied deduction. An effective compiler with
any useful size bound is a separate objective. In particular a single extra fact can be very
large. Its usefulness for finite saturation remains unmeasured.

## Why an extra fact?

The guarded conclusion alone has no consistency cost. For a finite
list `T` of sentences let `M(G)` be their conjunction evaluated on a
binary relation `G` on the natural numbers. The graph is one set of
numbers. The edge from `x` to `y` is membership of `(x+y)²+x` in this set.
Every binary relation has such a name. [MembershipMeaning](../Hstar/Oracle/MembershipMeaning.lean)
proves the coding and interpretation. [MembershipBinders](../Hstar/Oracle/MembershipBinders.lean)
checks shifting and substitution without changing the graph variable.

Every proof from `T` of a sentence `p` gives a proof in ordinary
second-order arithmetic of

```
∀ G, M(G) → p(G).
```

This works even for inconsistent `T`. To rule out vacuity, add the
translation of exactly one further sentence as a ground fact in the
existing unary proof predicate.

```
∃ G, M(G) ∧ WF(G).
```

Here `WF` means external well-foundedness. It is a single
[second-order induction condition](../Hstar/Oracle/MembershipWellFounded.lean)
over **all** subsets of the vertex domain. It prevents spurious
infinite descent invisible to the graph. Merely requiring `∃ G, M(G)`
also suffices for the [syntactic collapse result](../Hstar/Oracle/WorkModels.lean).
Well-foundedness adds a genuine semantic condition. No term selecting
a graph or deciding well-foundedness is required.

The [relative transfer](../Hstar/Oracle/WorkRelative.lean) works even
for open arithmetic goals. Each additional closed arithmetic assumption
costs one ground proof fact. The assumptions need no truth certificates
for the syntactic translation. Certification is equivalent to truth
in the standard interpretation. A single large term may be extremely
expensive in a finite database. No saturation cost is claimed.

## What the model buys

Lean proves existence of the graph, using its own stronger type theory.
Take all classes of sets in Mathlib's `ZFSet.{0}`. A class belongs to
another if it consists of the elements of a set belonging to the latter.
[ClassDomain](../Hstar/Oracle/ClassDomain.lean) and
[ClassChoice](../Hstar/Oracle/ClassChoice.lean) verify the set operations,
collection and choice. [ClassModel](../Hstar/Oracle/ClassModel.lean)
checks every concrete axiom. Close an infinite sequence of distinct
classes under one witness for each formula and finite tuple. The
[countable elementary substructure](../Hstar/Oracle/MembershipHull.lean)
agrees on all sentences simultaneously and inherits well-foundedness.
Thus a proof of the translated target also implies truth of the source
sentence about the original classes in Lean.

The graph is countable externally. A power set in it contains its
**internal** subsets. No surjection onto the full external third type
is involved. The program declaring existence describes a property
of a model. It does not implement the sets themselves.

## Exporting theorems

Use the same graph throughout a deduction. Given an arithmetic sentence
`q`, supply an arithmetic proof of `q` under the three hypotheses
`WF(G)`, `M(G)`, and `p(G)`. [Founded.exportTo](../Hstar/Oracle/WorkClassTheory.lean)
removes the hypotheses using the one extra fact and a derivation of
`p` from `T`. If both `p` and its negation have derivations, elimination
of contradiction supplies every such consumer. The equality reflection
law then gives every program equation. This is a proof transformation,
without an appeal to the existence of the model.

The target conjoins model existence with validity **in all models** of
`T`. Negation of the target is therefore different from translation
of a negated sentence. This proves a consistency-preserving reduction
in the direction from consistency of the Horn theory to consistency of
the finite source. It leaves actual reflection of program laws open.
In particular the rule that an arithmetic statement about a graph gives
the corresponding native order fact would need its own proof. Neither
the claim of admissibility for arbitrary learned rules nor an
interpretation of the Lean kernel follows here.

## A correction to the final collection argument

Tag each output with the whole input set. In the covering argument
of Theorem 3.21 (page 19), pairs of the form `{x,{x,y}}` do not ensure
that a covering subfamily still covers every first coordinate.
Take `A = {∅,{∅}}` and the two input-output pairs
`(∅,∅)` and `({∅},{{∅}})`. The first pair alone encodes as `A`.
Its singleton family covers `A`, yet the second output is absent
even after taking the union twice.

Instead use the class of `{x,{A,y}}` for related inputs and outputs
with `x ∈ A`. If this class exists by limited comprehension, the
capture axiom supplies a set of such pairs whose union covers `A`.
No `{A,y}` belongs to `A`, since that would be a membership cycle.
Thus every input really does occur in the first position, and two
unions of the covering family bound the required outputs. [Laws.collection](../Hstar/Oracle/ClassCollection.lean)
checks the corrected step given the tagged class. The twenty-six
sentences bypass this argument entirely.

## Relation to realizability

The new assertion concerns structures, without choosing proof
realizers. Krivine's [*On the Structure of Classical Realizability Models
of ZF*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TYPES.2014.146)
starts with a ground model and a realizability algebra. Its separate
proof-like terms and stacks matter. For instance, if all pure programs
are proof-like and success against a stack means that application
vanishes, then the least program succeeds against *every* stack.
That choice of interpretation would realize falsity. Streicher's
[domain construction](https://arxiv.org/abs/1407.1547) exhibits the
importance of the chosen function space. A realizability interpretation
would also need an independent argument for transfer into native
program equations.

## Review

Replay the final bridge and check its imports.

```sh
lake build Hstar.Oracle.WorkSetTheory
lake env leanchecker Hstar.Oracle.WorkSetTheory
```
