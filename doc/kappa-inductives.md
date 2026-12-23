# Scott data and inductive predicates in the graph model

All names below are relative to `Hstar.KappaDomain.KappaCard`.
For a regular strong limit cardinal κ, the domain `K.Dom` consists of
subsets of a base of size κ. Inclusion orders graphs, and union is join.
A **small** set has size strictly below κ. A **separated** carrier gives
each member a small subset that distinguishes it from every other member.

## Data

[Scott](../Hstar/KappaDomain/Scott.lean) uses application as elimination.
A dependent pair passes both fields to its handler. A sum passes its
payload to the left or right handler. Neither representation stores a type
name. The proofs of `isKappaSep_sigmaSet` and `isKappaSep_sumSet` pull
observations back through continuous projections using `Detect.pull`.
In a sum the tag can be observed independently of the payload, even for
an empty graph. Small inputs give small outputs by `card_sigmaSet` and
`card_sumSet`.

[Trees](../Hstar/KappaDomain/Trees.lean) represents an indexed well-founded
tree (`Signature.IW`) by the pair of its root label and a function returning
its children. The signature specifies label sets for each result index,
branch sets for each label, and the target index of each branch.
The index is external. Injectivity and separation hold within each fiber.
Ordinary well-founded trees (`wSet`) use one index.

* `Signature.app_node` and `Signature.app_child` compute the handler and child
  observations. `Signature.app_elim` realizes any domain-valued map on a
  fiber by separated extension.
* `Signature.iwSet_unfold` and `Signature.iwSet_least` characterize the
  encoded trees as the least family closed under pairing a label with a
  restricted function into the designated child fibers.
* `Signature.isKappaSep_iwSet` requires separated labels and small separated
  branch sets. `Signature.card_iwSet` additionally requires small index
  and label sets and uncountable κ. It bounds the trees by forgetting
  index constraints and counting ordinary trees. Uncountability matters
  already for natural numbers.

## Propositions

[InductiveProp](../Hstar/KappaDomain/InductiveProp.lean) accepts any
monotone rule operator `F` on subsets of a small separated carrier.
The fixed-point combinator `Y` propagates positive evidence. A set `T`
with `F T ⊆ T` excluding the queried index independently certifies false.
This test quantifies over subsets of the carrier and uses classical logic.
For example, with only the rule that a proposition implies itself, the
empty set certifies false. Failure to find a derivation is insufficient.

`inductive_eq_lfp` identifies the entire resulting graph with the evidence
for the least fixed point. `app_inductive` gives the first selector
(`combK`, true) for members and the second (`combF`, false) otherwise.
These are semantic constructions. They do not supply a finite compiler
for arbitrary rule operators or a decision procedure for Lean propositions.

## Rule boundaries

[Rules](../Hstar/KappaDomain/Rules.lean) gives the `TarskiUniverse` rules
for restriction, equality, universal quantification, choice and quotient
representatives. `app_univOp` looks up a supplied assignment of universe
codes at Scott numerals. `restrict_implication` characterizes implication
between total Boolean predicates as graph inclusion after restriction and
conversion of true to identity and false to the empty graph.

[Combinators](../Hstar/KappaDomain/Combinators.lean) proves
`app_combY_combJ_ne_top`. The least fixed point of the join combinator
`J` misses the least base atom. Use the universal set for `TOP`.
The results concern the powerset graph model. Transport to an extensional
retract requires separate proofs.

Run `lake test` to check the library and the
[pinned statements and axioms](../Test/Headlines/KappaDomain.lean).
