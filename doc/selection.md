# Set theory from two operations on tables

Eight conditions suffice for the existing translation of
Zermelo–Fraenkel set theory with choice (ZFC). Two of them replace
the five requirements for images of partial functions, Foundation,
Choice, Union and Power Set. The [Lean reduction](../Hstar/Oracle/RowSelection.lean)
uses the same [stock of tables](callback-sets.md) as before.

## The two operations

Read a table as a nondeterministic program from inputs to possible
outputs. A row is **small** if it consists of the elements of some
set. We require the following.

* **Selection.** For every table in the stock, some subtable in the
  stock chooses one output from every nonempty row. No member of
  the chosen output may be in that row. The chosen outputs on every
  set of inputs form a set.
* **Mixing.** Given a family of sets forming a set, we can form the
  set of all sets whose members each belong to some set of the
  family. Different members can come from different sets.

Selection is a nonuniform existence assertion. It gives no program
that takes arbitrary tables to their selectors. In particular, the
choice for a row may depend on which table is being considered.

## What they buy

Apply selection to the membership table, taking a set to its elements.
It gives an element of each nonempty set with no member in the original
set. This is Foundation. For pairwise disjoint nonempty sets, the
image of the family under this selector hits each member exactly once.
This is Choice. For a partial function there is only one possible
selector, the function itself. Thus all the earlier partial image
arguments apply, including the construction of pairs and singletons.

Mixing the singleton family containing a set gives its power set.
For a general family, take the image of the mixed family under the
membership selector. Every output belongs to the desired union.
**Every element of the union occurs** because its singleton is in
the mixed family and the selector is forced to choose that element.
[Selects.unpack](../Hstar/Oracle/RowSelection.lean) proves the relation
identity behind this argument.

The six remaining conditions give extensionality, an inductive set,
the membership table, constant singleton tables, pointwise joint
denial, and the operation comparing two rows for a common element.
The [actual formulas](../Hstar/Oracle/IndexedSelection.lean) use
only equality, membership and table entries before translation to
programs.

## Checks and scope

[Selection.zfc](../Hstar/Oracle/SelectionZFC.lean) sends each source
derivation to a Horn proof and checks consequences against the intended
set domain. The target sentence is unchanged. Its universal part
still covers all models of the earlier eleven laws. The extra
hypothesis applies to the existence witness.
[Selection.stages](../Hstar/Oracle/SelectionZFC.lean) recovers
the original [stage assertion](stage-induction.md) from the staged
version of the eight laws.

[Rows.model_select](../Hstar/Oracle/RowSelectionModel.lean) uses
well-founded membership and choice in Lean to pick one minimal
element from each nonempty class row. The class model contains the
graph. [Selection.presentation](../Hstar/Oracle/SelectionModel.lean)
transfers this extra sentence to a countable elementary structure.
There is no assumption that a selector is definable in the original
set language. The proof gives a sufficient presentation and does
not establish equivalence of the stocks in arbitrary models.

## Sharing formula constructors

Six [closed combinators](../Hstar/Oracle/FormulaKeys.lean) abbreviate
pairing of predicates, equation formation, denial, negation, universal
quantification and implication. Each repeated node can now be an
application of an existing function. This costs more occurrences in
a fully expanded tree but many fewer [distinct subterms](callback-sets.md).
There is no new primitive. [Key.interchangeable](../Hstar/Oracle/FormulaConversion.lean)
proves that either spelling can be used as the extra assertion, with
identical derivability of every claim in any extension of the core.

[CompactSelection](../Hstar/Oracle/CompactSelection.lean) combines
the small spelling and the earlier results. Apply `Presents.zfc` to
`Indexed.Selection.plain` for the single assertion version. Apply
`Presents.full_zfc` and `Presents.conservative` to
`Indexed.Selection.staged` for a single theory with both the lower
bound and [34 conservative shortcuts](conservative-stages.md).
The latter uses the elementary program background and native bridges
in addition to the shared assertion.
