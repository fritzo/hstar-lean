# Larger universes with the same programs

One extra membership sentence in the [callable sets](callable-sets.md)
assertion suffices to transfer proofs from Zermelo–Fraenkel set theory
with Choice (ZFC) extended by that sentence. The Lean development
certifies examples through eight levels. A fixed stronger version
covers every finite depth under an explicit model hypothesis. Both
versions support the [34 native shortcuts](conservative-stages.md).

## What counts as a universe?

[Hierarchy.universeAt](../Hstar/Oracle/UniverseSentence.lean) says
that a set contains an inductive set and is transitive and closed under
pairs, unions, power sets and partial functional images. Transitivity
means every member of a member is a member. The power set ranges over
all subsets in the ambient structure. The graph for an image may be
any ambient set. We only test single-valuedness for inputs in the given
domain and outputs in the universe. We use the [row relation](../Hstar/Oracle/RowTheory.lean)
to read the graph. Ordinary ordered pairs are represented by
`{x, {x, y}}` for input `x` and output `y`. We require no condition on
how the graph behaves elsewhere.

[Hierarchy.above](../Hstar/Oracle/UniverseIteration.lean) wraps a
sentence in a request for a universe in which it holds. All quantifiers
of the inner sentence are restricted to members of that universe.
`tower n` repeats the request to depth `n`, starting with existence of
one universe at depth one. This is a precise closure axiom. We have
not formalized an equivalence with any formulation using cardinals.

## Where the levels come from

[Hierarchy.up](../Hstar/Oracle/SetLift.lean) recursively copies
a Mathlib set into the next Lean universe. Its entire range is a
single transitive set there. It preserves membership in both directions.
[Hierarchy.full](../Hstar/Oracle/SetLiftClosure.lean) pulls even
an arbitrary subset of a copied set back to the smaller universe by
separation. For an external partial function we take the subtype of
the original input set on which an output exists, choose one preimage
of each output and take the range. This proves closure under arbitrary
such images, including all graphs expressible in the sentence.

The theorem `Hierarchy.step` uses one increase in Lean universe level to
validate one more request. The examples are separate finite constructions.
There is no theorem here about one model with infinitely many levels.
The [countable model construction](callable-sets.md) preserves truth of
membership sentences. Its power sets are internal to that model.

## Proof boundary

[Hierarchy.Derivation q p](../Hstar/Oracle/UniverseSource.lean) is
a finite natural deduction of sentence `p` from ordinary ZFC instances
and the additional sentence `q`. In
[Applying.Stronger](../Hstar/Oracle/AppliedUniverse.lean) the translated
claim asserts existence of a staged witness satisfying `q` and truth of
`p` in every callable model satisfying `q`.

* `translate` produces Horn derivability for every source proof.
  `collapse` turns contradictory source proofs into arbitrary program
  equalities. Neither needs to assume the extra sentence true in Lean.
* `sound` and `transfer` use truth of `q` in the specified Mathlib
  universe. They give intended soundness and truth of any translated
  consequence in that universe. `three` discharges this hypothesis
  for three nested universes.
* `conservative` eliminates the same 34 shortcuts even with further
  rules present. It uses the induction part of the witness.

The proof transfer is a lower bound on unbounded deduction. It uses
classical completeness. We have neither a proof compiler for Lean
nor a bound on the number of intermediate programs in a deduction.
The [spelling count](../scripts/row_spelling.lean) for just the
additional shared assertion is 509 distinct applications for staged
ZFC and 810, 1,128 and 1,494 at depths one, two and three. This counts
literal shared subterms before applying any equations. The elementary
program background is excluded.

## Sharing the universe test

[Hierarchy.chain](../Hstar/Oracle/UniverseChain.lean) asks for a set
of universes and a membership path through its members. The closure
test occurs once, at the outermost level. This is slightly more
expensive at depth one and substantially cheaper at larger depths.

| Number of universes | Nested requests | Shared test |
| ---: | ---: | ---: |
| 1 | 810 | 848 |
| 2 | 1,128 | 852 |
| 3 | 1,494 | 863 |
| 4 | | 871 |
| 8 | | 932 |

Two separate theorems justify the change.

1. For the intended model we prove [Strong.lift](../Hstar/Oracle/AbsoluteUniverse.lean).
   Closure under **all** external partial images is preserved when
   copying a universe one level higher. Pull the relation back by
   applying the copy operation to both inputs and outputs. Each new
   level can therefore coexist with all earlier levels, each tested
   in the largest ambient structure. `Stronger.eight` certifies an
   explicit instance with eight levels.
2. In arbitrary structures [chain_tower](../Hstar/Oracle/UniverseRestriction.lean)
   proves the original nested requests by restriction to transitive
   substructures. Membership, the fields of a graph and the tests on
   members of a set restrict correctly. The argument works even when
   membership is externally ill-founded. The reverse implication is
   unnecessary here.

[Stronger.chain_replay](../Hstar/Oracle/AppliedChain.lean) preserves
**every** derivation from nested requests of at most that depth, with
any further rules appended. This includes translated set theorems and
native program claims. `Stronger.conservative` still eliminates all 34
shortcuts. Costs count only literal application subterms of the premise.

## Replace graphs by a test on rows

In a callable model the closure test itself has a simpler equivalent.
Call a set small when it belongs to the proposed universe. Keep
transitivity and the requirement for a small inductive set. Require
two operations.

* **Mixing** sends a small family to a small set of all subsets of
  its union.
* **Collection** takes a small input set and any named table. There
  must be one small set meeting every input row that has a small
  output. Nothing requires a unique output or a least choice of this
  bound.

[Cover.closed](../Hstar/Oracle/UniverseCover.lean) derives the original
test. A constant row puts any small set inside another small set.
Mixing that larger set and using transitivity shows every subset of
a small set is small. This turns loose bounds into exact images.
Two different inputs in the inductive set suffice to bound a pair.
Mixing also bounds unions and powers. Every set graph defines a
named table by the ambient relation algebra.

Conversely, restrict the outputs of the table to the proposed universe
and select one output where possible. The [graph lemma](../Hstar/Oracle/UniverseGraph.lean)
represents this partial function on the input set by an actual set
of ordered pairs. Closure under graph images supplies the bound.
Graph coding has disappeared from the [ground test](../Hstar/Oracle/CoverTest.lean).

[Applying.Local.interchangeable](../Hstar/Oracle/AppliedCover.lean)
gives both directions for every deduction, with arbitrary additional
rules. For one universe we ask directly for one witness. At larger
depths we use the shared test on a family. The distinct application
counts at depths one, two, three, four and eight are now 652, 687,
698, 706 and 782. `Local.transfer` translates proofs using the
original nested requests through any supported depth. `Local.eight`
checks intended soundness at depth eight.

## Put the levels into the existing operations

The shortest presentation so far uses one family of transitive sets
and one inductive set belonging to every level. The original
selection and mixing operations work at all levels simultaneously.
Call a set small at a level when it belongs to that level.

* Mixing a small family gives a small result. In fact the result
  is small at **exactly** the same levels as the family, by
  [Scales.mix_iff](../Hstar/Oracle/LevelSelection.lean).
* On a small input set, a selector's image is small if every output
  in that image is small. The converse follows from transitivity.

To recover collection, restrict a table to outputs in the level.
The image of the resulting selector is then a small set meeting
every required row. In the other direction, any ambient selector
works. A small bound on a single-valued image contains the image,
which is small by closure under subsets. For the shared inductive set,
[common_small](../Hstar/Oracle/CommonInfinity.lean) takes the intersection
of all inductive sets by separation inside one of them.

[Applying.Scales](../Hstar/Oracle/AppliedScales.lean) takes the
number of **edges** between levels. Thus `theory b 7` asks for eight
universes. The counts for one, two, three, four and eight levels
are 612, 616, 624, 637 and 714. The original staged theory costs
509. The difference at three levels is 115 distinct applications.
`interchangeable` preserves all deductions from the shared chain
presentation in either direction, `transfer` handles the nested
requests, `conservative` still eliminates the shortcuts and `eight`
certifies the eight-level instance.

## One assertion for all finite depths, with a stronger hypothesis

The [cofinal version](../Hstar/Oracle/AppliedCofinal.lean) replaces the
finite family of levels by one named table. For a table `c`, an object
`u` is marked when `c u u = BOT`. Every set must belong to some marked
level. The same transitivity, shared inductive set, mixing and selection
conditions apply. No numerical depth occurs anywhere in the assertion.
The result has 620 distinct applications, compared with 850 for the
direct membership sentence. The proof of a proper class below adds
16 distinct applications to the pair of premise and conclusion.

There is a reason to use application here. No set contains every marked
level. Given any proposed bound, take a marked level containing the
bound. Membership in the opposite direction would violate Foundation.
Yet a single object can **act** as the characteristic table of all
universes. The ambient table algebra [names the defining formula](../Hstar/Oracle/CofinalUniverse.lean).
`Cofinal.proper_class` makes this a Horn deduction.

The exact source extension is the [sentence](../Hstar/Oracle/CofinalUniverse.lean)
“every set belongs to a universe” using the closure test above.
`Cofinal.translate` handles this extension. `Cofinal.replay` recovers
every deduction from every finite scale theory, even with further
rules appended. `Cofinal.finite` handles the original nested source
proofs directly. `Cofinal.conservative` eliminates the same shortcuts.

**Soundness is conditional here.** `Cofinal.sound` takes the truth of
the cofinality sentence in an ambient Mathlib universe as an explicit
hypothesis. The eight-level result does not supply it. Recovering every
finite depth from one assertion is different from establishing that
assertion in the intended model.

## What the smaller universe can prove

Each level is a model of ZFC, including every instance of Separation
and Replacement. [Hierarchy.inner_laws](../Hstar/Oracle/LevelRestriction.lean)
proves more. Restrict the ambient tables to inputs and outputs in the
level. This stock again supports selection and mixing. For selection,
restrict possible outputs **before** choosing, then use the small-image
property. Restricting an arbitrary choice after the fact could lose
all outputs of a nonempty row. The names of the restricted tables
can live outside the smaller level.

[UniverseReflection](../Hstar/Oracle/UniverseReflection.lean) and
[AppliedReflection](../Hstar/Oracle/AppliedReflection.lean) give
three versions of proof reflection. Given a particular proof of a
sentence, the translated conclusion says the following.

* `Applying.reflect_proof` says every level satisfying the added
  hypothesis satisfies the conclusion. This needs no request for a
  level to exist.
* `Applying.Scales.reflect_proof` uses one more level than the source
  proof requires. It asserts that some level satisfies the conclusion.
* `Applying.Cofinal.reflect_proof` says that for **any** given set,
  such a level can be found containing that set.

Each of these is a derivability theorem in the Horn calculus.
The quantifier over proofs lives in Lean. The conclusion uses ordinary
relativization of a single formula. We introduce no internal predicate
for truth or for proofs.

## A power set between two levels

The [level correspondence](../Hstar/Oracle/LevelPower.lean) identifies
the named unary predicates on a universe with its subsets in the next
universe. Suppose a universe `U` belongs to a larger universe `V`.
A named predicate means a restriction of an ambient table to `U`
whose result is independent of its second argument.

* From predicate to subset, take the partial identity where the
  table holds and form its image on `U`. The result is a subset of
  `U`, hence an element of `V`.
* From subset to predicate, use the corresponding membership row,
  ignoring one argument. Extensionality and the subset condition
  make the two constructions inverse.

`Cover.correspondence` is a Lean equivalence of the two types.
`Cover.inclusion` identifies inclusion with pointwise implication.
`Cover.joint_denial` sends pointwise joint denial to complement of
the union relative to `U`. All subsets here are computed in the
ambient model. No external power set of all completed programs occurs.

There is a precise limit on indexing. Given any named binary table
`p`, form the set of all `x` in `U` for which `p x x` fails. This
set belongs to `V` and differs from each row with index in `U` on
that index. `Cover.no_table` rules out such an enumeration.
[Applying.Scales.power](../Hstar/Oracle/AppliedPower.lean) gives a
Horn proof of the diagonal set assertion simultaneously for every
table and every nested pair in the chosen family. With two levels
the premise costs 616 distinct applications. Premise and conclusion
together cost 669, sharing identical subterms. The cost of intermediate
proofs remains unknown.
