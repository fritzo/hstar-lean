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

## The extensional retract

`ExtDomain` consists of graphs fixed by the closure `E` given by
`app extRetract`. The map `toExt` closes a graph. Closed graphs inherit
application and inclusion. Their join is the closure of the union.
[ExtBasic](../Hstar/KappaDomain/ExtBasic.lean) proves `appE_toExt`, the
key equation for a raw graph `f` and a closed argument `a`.

```text
appE (toExt f) a = toExt (app f a.val)
```

This does not require arbitrary functions to distribute over joins in their
argument. `appE_sup` distributes over the function position.
[ExtJoin](../Hstar/KappaDomain/ExtJoin.lean) gives the derived join laws.
`le_iff_appE` characterizes order by application to every closed argument.
In particular, a function returning the greatest graph on the least input
is greatest, and dually for the least graph on the greatest input.
The reflection lemmas also cover composition, substitution, exchange
and duplication.

### Which stronger rules fail?

Write `BOT` for the empty graph, `TOP` for the full graph, `I` for identity,
`J` for binary join, and `Y` for Curry's least fixed-point operator.
Juxtaposition denotes application in the retract.

* [ExtOrder](../Hstar/KappaDomain/ExtOrder.lean) proves
  `exists_intermediate_fixed`. Take `x = Y J`. For any graph `a`,
  `x a = x ⊔ a`, so `x BOT BOT = x` and `x TOP = TOP`.
  The complement of the least base atom is closed and contains its image
  under `J`. Leastness therefore implies `x ≠ TOP`. Also `x ≠ BOT`
  by its value at `TOP`. Thus even equality in the premise
  `x ≤ x BOT BOT` does not force either extreme.
* [ExtFixed](../Hstar/KappaDomain/ExtFixed.lean) proves
  `exists_other_fixed_operator`. Choose a graph `c` by closing a singleton.
  On input `f`, use seed `c` if `c ≤ f c` and `BOT` otherwise.
  Testing the singleton atom suffices. The least fixed point of
  `a ↦ f a ⊔ seed` is then fixed by `f` itself. This operator differs
  from `Y` on `I`. The equation `y f = f (y f)` for all `f` needs a
  leastness hypothesis to identify `y` with `Y`.

These counterexamples apply to unrestricted variables ranging over closed
graphs. They leave open what additional hypotheses on a sublanguage suffice.

### Typed constructions

* [ExtSeparated](../Hstar/KappaDomain/ExtSeparated.lean) defines
  `IsKappaSepE` by forgetting closedness. `appE_extFunE` realizes every
  table on a separated carrier. `DetectE.pull` uses continuity of the
  observation after closure to extract a small witness.
* [ExtTypes](../Hstar/KappaDomain/ExtTypes.lean) proves exact restriction,
  including `piSetE_empty`. [ExtLogic](../Hstar/KappaDomain/ExtLogic.lean)
  proves the implication equivalence for total predicates.
  [ExtChoice](../Hstar/KappaDomain/ExtChoice.lean) decodes the two closed
  selectors before using the original quantifier and choice operations.
* [ExtScott](../Hstar/KappaDomain/ExtScott.lean) covers numerals, pairs and
  sums. [ExtTrees](../Hstar/KappaDomain/ExtTrees.lean) gives
  `SignatureE.iwSetE_unfold` and `SignatureE.iwSetE_least`.
  The same size assumptions as above apply.
  [ExtInductiveProp](../Hstar/KappaDomain/ExtInductiveProp.lean) proves
  `appE_inductive` using the closed least fixed-point operator.
* [ExtCodes](../Hstar/KappaDomain/ExtCodes.lean) constructs a separated
  family of size κ. At each base index, a stage tests its input on every
  earlier stage. There are fewer than κ earlier indices. The accompanying
  rejection test succeeds on graphs outside the lower set of that stage.
  Pairing the stage and test separates it from both earlier and later pairs.
  No singleton separation assumption is needed. Extensivity alone already
  rules out a nonempty singleton closing to the empty graph.
* [ExtRules](../Hstar/KappaDomain/ExtRules.lean) uses this basis to code
  any small family of small separated carriers. Within that universe,
  `TarskiUniverseE.ofCarriersE_el_inj` and `ofCarriersE_el_image` prove
  unique decoding in both directions. The level lookup `app_univOp`
  takes a supplied assignment of levels to valid codes.

## Verification

The [pinned statements and axioms](../Test/Headlines/KappaDomain.lean)
cover both models. Run the following from the repository root.

```sh
lake build Hstar.KappaDomain
lake env leanchecker Hstar.KappaDomain
lake test
```
