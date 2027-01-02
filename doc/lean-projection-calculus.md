# Dependent derivations and short program equations

One derivation of addition commutativity now gives two Horn proofs.
`Addition.universal` proves the closed membership interpretation in
`Unified.bundle`. `Addition.replay` proves both logical validity
(`LVALID`) and native equality (`EQUAL`) of the original guarded programs
in `Representation.bundle`. The short statement has 22 distinct
applications when the observation machine is named. The linked premise
`Representation.levels` uses 1,889 distinct applications in its packed query.
The 33 clauses share the [compact arithmetic](lean-projection-arithmetic.md) with higher-order logic.

Names below are relative to
`Hstar.Observation.Completion.Projection.CIC`. The source is a bounded
fragment of the Calculus of Inductive Constructions (CIC). The target
programs use substitution, constant formation and join (SKJ).
The [worked derivation](../Hstar/Projection/Addition.lean) starts with
the zero and successor equations obtained from the recursor. It proves
the corresponding equations in the other argument by induction, then
uses induction once more to commute the arguments. Its only induction
rule is shared with lists.

## Source judgments

[Raw terms](../Hstar/Projection/Syntax.lean) use de Bruijn indices, with
slot zero the newest. `Raw n` has scope of size `n`. A root context has
nine slots for a shared choice function and eight universe levels
numbered zero through seven. Only a strictly higher level can classify
another level. The top level is available as a bound. There is no
universe above it in this syntax.

* `Raw.emit` preserves explicit substitutions as membership formulas.
  `Raw.expand` pushes them down to variables. `Raw.correct` relates the
  translations under arbitrary matching environments, including under
  binders.
* [Derives](../Hstar/Projection/Calculus.lean) is an inductive relation
  on compiled expressions. Its two judgments are typing and conversion.
  `Formed` checks each added binder. `Raw.Typed` checks a term in a
  formed context, `Raw.Convertible` also proves conversion to a second
  term, and `Raw.Proved` checks a proposition and its erased proof.
  `Addition.checked` uses this last interface.
* The expression language also admits terms with independently verified
  membership formulas. Conversion at that layer is untyped. A typed use
  supplies a typing derivation for one side. Consequently the theorem
  concerns these explicit judgments. It gives no decision procedure,
  normalization theorem or equivalence with Lean kernel typing.
* Function application computes by substitution (beta). A section is
  equal to the function applying that section to its argument (eta).
  Recursors on constructors and a quotient lift on a class compute by
  their defining equations (iota). Proof arguments are erased. Equality
  transport preserves the represented value.

The fragment excludes Lean elaboration, universe polymorphism and
mutual or nested inductive declarations. The examples construct
derivations directly. No Lean proof terms are quoted or replayed.

## Interpretation and transfer

The [transfer theorem](../Hstar/Projection/Transfer.lean) universally
closes the context and the judgment together. `statement_iff` identifies
the resulting sentence with truth in every environment satisfying
the context. `valid` proves this by induction on derivations.
`Model.frame_exists` supplies a root environment from a path of eight
nested universes. `consistent` uses the concrete linked model to rule
out a derivation of falsehood in the root context.

| Construction | Interpretation |
| --- | --- |
| [Dependent product](../Hstar/Projection/Binder.lean) | The set of total section graphs with the specified domain and fibers. A description defaults to the empty set unless it has exactly one witness. |
| [Propositions](../Hstar/Projection/Quotient.lean) | Subsets of a singleton. The empty set is the only possible proof. Quantification into propositions is impredicative and equivalent propositions are equal by extensionality. |
| [Natural numbers and lists](../Hstar/Projection/Recursor.lean) | Least sets closed under their constructors. Evaluation histories give the unique recursive result on the inductive domain. Iterating bounds for ordered pairs keeps lists in the element universe. |
| Choice | One graph chooses from every inhabited set in the highest level. Transitivity makes it available below. `Examples.choiceTransfer` applies the identity function to a chosen number. |
| Quotients | Two elements belong to the same class when every map respecting the generating relation agrees on them. Classes contain their representatives. Choosing from a class makes a respecting map compute on that class. `Examples.quotientTransfer` takes a proof of respect as a premise. |

`transfer` uses the original universe premise through `Unified.introduce`.
`linked` instead retains the model and decoders in the linked assertion.
Both rely on first-order completeness. The result is forward transfer
with soundness over arbitrary elements of the observational completion.
There is no converse assertion of Lean provability or bound on finite
saturation.

## Short exports

The short export is automatic for two specified languages of equations.
The size report counts distinct applications with the observation
machine (`MACHINE`) named. These counts describe statements only.

| Statement | Applications | Source proof |
| --- | ---: | --- |
| Addition commutativity | 22 | `Addition.checked` |
| List map composition | 38 | `Maps.checked` |
| Irrationality of the square root of two | 49 | Premise of `Examples.sqrtTwo` |

* [Arithmetic](../Hstar/Projection/Computation.lean) covers two-variable
  polynomial equations and disequations. Addition and multiplication
  are recursive terms. `Model.add_ok` and `Model.mul_ok` show that the
  same internal graphs used by the decoder compute those terms.
  `decodes` proceeds by induction on the polynomial and `arithmetic`
  invokes the [linked exporter](lean-projection-arithmetic.md).
  `Examples.sqrtTwo` gives a conditional export to the 49-application
  irrationality statement. Its existing proof by membership descent is
  separate from a source derivation.
* [List equations](../Hstar/Projection/ListTransfer.lean) compare one
  or two maps, each applying a finite composition of two functions from
  the element type to itself. `Maps.separate` instantiates the element
  type with lists of natural numbers. The functions prefix zero and one.
  Starting with a singleton containing the empty list records the word
  of calls. The linked decoder preserves this word, so equality implies
  identical words. `Maps.reversed` rejects the opposite order.
  `Maps.project` uses trace fusion to produce the two guarded conclusions
  for arbitrary program arguments. `Maps.mapMap` specializes this theorem
  to the original map composition query given a source derivation.
  [`Maps.checked`](../Hstar/Projection/MapProof.lean) supplies that
  derivation by list recursion and conversion. `Maps.universal` transfers
  the closed interpretation and `Maps.replay` exports the short equation.
  Both maps are endomorphisms of one arbitrary element type.

Other judgments still have the general membership translation. The
present construction does not automatically shorten arbitrary recursive
program equations or export unrestricted function equality.

## Reproduction

Run the builds, size report, kernel replay and repository tests from
the repository root.

```sh
lake build Hstar.Projection.Addition Hstar.Projection.MapProof
lake build Hstar.HOL.Retraction Hstar.Projection.Casts Hstar.Projection.Streams
lake env lean --run scripts/projection_sizes.lean
lake env leanchecker --verbose Hstar.Projection
lake test
```
