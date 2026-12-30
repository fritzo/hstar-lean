# A finite theory of classes via one membership graph

One ground fact adds a well-founded model of a finite class theory to the
[twelve-rule arithmetic core](working-theory.md). A closed proof in
the class calculus translates to an ordinary proof fact. Two opposing
proofs of the same sentence would identify **any two programs**.
[Graph.classTransfer and Graph.classModel](../Hstar/Oracle/WorkClassTheory.lean)
check the translation and its intended-model justification separately.

## Which claim has been proved?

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

The theorem quantifies over proofs from that exact list. It does
not assume an identification with any other formalization. To claim
a fully checked translation from the usual Zermelo–Fraenkel set theory
with choice (ZFC) would also require deriving its axiom schemes
syntactically. Friedman's Theorem 3.21 is an external argument for
the underlying class theory. There is a subtle issue in its last step
discussed below.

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
unions of the covering family bound the required outputs. This
argument corrects the final step. It still requires the preceding
class comprehension theorem.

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
lake build Hstar.Oracle.WorkClassTheory
lake env leanchecker Hstar.Oracle.WorkClassTheory
```
