# Set theory by program observation

A single assertion about a stock of program tables suffices for a proof
transfer from Zermelo–Fraenkel set theory with choice (ZFC).
[Indexed.zfc](../Hstar/Oracle/IndexedZFC.lean) proves the transfer.
A [second version](stage-induction.md) uses the same sets to prove an
ordinary equation of recursive programs. Both use the existing unary
proof predicate and the [annihilator core](annihilators.md).

## What is a set?

A point acts on tests by evaluation. Write `[x]` for the program
`p ↦ p x`. Juxtaposition is application, `∘` is composition, `≤` is
observational order, and `⊔` is nondeterministic join. The collection
of points satisfying a predicate is the join of their evaluations.
A **row** is a program equal to the join of the points below it.

On data with an enumerator and an equality test, each point can
recognize its own contribution to the join. Consequently the point
lies below the row exactly when it was included.
[Callbacks.collect_iff](../Hstar/Oracle/CallbackRows.lean) proves this
for arbitrary external subsets. Completed programs admit these joins.
The proof does not give each join a finite program spelling.

A table `f` sends each point `x` to a row `[x] ∘ f`. A special table
`E` gives a set its members. This yields a dictionary.

| Set operation or assertion | Program observation |
| --- | --- |
| The members of `a` | `[a] ∘ E` |
| `x` belongs to `a` | `[x] ≤ [a] ∘ E` |
| `a` is included in `b` | `[a] ∘ E ≤ [b] ∘ E` |
| Union of the members of `a` | `[a] ∘ E ∘ E` |
| Direct image of `a` along a table `f` | `[a] ∘ E ∘ f` |
| A row `p` is small | For some data point `a`, `p = [a] ∘ E` |
| The power set of `a` has name `b` | For all points `x`, `[x] ≤ [b] ∘ E` iff `[x] ∘ E ≤ [a] ∘ E` |

Here “iff” means “if and only if.” Composition has the required
semantics because joins of evaluations distribute in function position.
There is no assumption that arbitrary programs preserve joins in their
arguments. Power sets range over represented sets. No external power
set of an uncountable domain has been enumerated.

[Callbacks.World.zfc](../Hstar/Oracle/CallbackUniverse.lean) proves a
semantic version with actual rows, tables and external well-foundedness.
The latter is uniqueness of the fixed point of `P ∘ E ∘ P`, where `P`
is the predicate projection on the data.
[Callbacks.realized](../Hstar/Oracle/CallbackModel.lean) works on any
countably infinite such datatype, up to reindexing. Membership and a
stock of tables are carried by two completed programs.

## What goes in the Horn theory?

The executable [indexed language](../Hstar/Oracle/IndexedLanguage.lean)
uses a weaker specification. It needs the membership and table
comparisons on points. It need not recognize genuine rows throughout
an arbitrary model. Four fields of one existential witness specify
`E`, an observer `C` taking an index to a table, a recognizer `d` and
an initial point. Points are the solutions of `d x = [x]`.
[Direct.recognize_at](../Hstar/Oracle/GraphRepresentation.lean)
constructs a recognizer from data. No new symbol for any witness is
added to the signature.

The [eleven laws](../Hstar/Oracle/IndexedTheory.lean) are ordinary
first-order statements about these comparisons. Six are extensionality,
union, power set, infinity, foundation and choice. The other five say
the following about the stock of relations read from `C i`.

1. The stock includes the membership table from sets to their members.
2. It includes the constant singleton table for every point.
3. It admits the complement of a union of two relations.
4. For tables `f,g` it admits the relation connecting two inputs
   whenever they have a common output.
5. The image of a set along any single-valued partial table is small.

The index ranges over the same data as sets. Lookup is external to
the stock. Closing the stock under a universal lookup relation would
raise a diagonal problem. No such closure is used.

[Relations.Universe.zfc](../Hstar/Oracle/RowZFC.lean) recovers pairing,
separation and replacement for every formula with parameters. It uses
[partial images](../Hstar/Oracle/SmallImages.lean). For example, a
partial identity selects a subset, while a partial map on two distinct
members of an inductive set produces an arbitrary pair.
[Relations.Basis.eq](../Hstar/Oracle/SmallRelations.lean) obtains the
diagonal itself by extensionality, comparing membership rows both ways.

## Where does the strength enter?

The extra fact is `FirstOrder.fact Indexed.premise`. It asserts existence
of a structure satisfying the laws. A translated theorem asserts both
existence and validity of the original sentence on **every** such structure.
Sets are already the domain of quantification.

* [Indexed.translate](../Hstar/Oracle/IndexedTransfer.lean) takes a
  [source derivation](../Hstar/Oracle/ZFCSource.lean) to a
  `Work.Proves` judgment. Opposing source proofs imply equality of any
  two programs by `Indexed.collapse`.
* [Indexed.intended](../Hstar/Oracle/IndexedZFC.lean) realizes one
  witness that agrees on all sentences with the set part of the Lean
  class model. This uses a countable elementary substructure.
  `Indexed.sound` certifies the whole extension. The other direction
  of `Indexed.zfc` gives truth in that intended model from a target proof.
* [FirstOrder.deduce](../Hstar/Oracle/FirstOrderHorn.lean) justifies
  using semantic first-order implications in this syntactic proof.
  If a sequent fails, [a chain of contexts](../Hstar/Oracle/SequentChain.lean)
  introduces fresh counterexamples to universal statements. The
  [quotient of names](../Hstar/Oracle/SequentQuotient.lean) by eventual
  provable equality carries application. The
  [truth lemma](../Hstar/Oracle/FirstOrderComplete.lean) then supplies a
  countermodel. This is a classical existence proof of derivations.
  It gives no fast procedure for finding the derivations.

The indexed premise asks for internal Foundation. The original
[arithmetic version](zfc-transfer.md) additionally requires external
well-foundedness. We retain the same source lower bound. We have
not established equivalence of the extensions on arbitrary programs,
a proof translation for Lean, or conservativity of every sound speedup.

## Why keep the image as a row?

Program composition computes an image even when choosing a discrete
name for the result cannot be continuous. The distinction is sharp.

For the normalized [relation representation](../Hstar/Oracle/RelationPrograms.lean),
write `R` for a table and `R'` for its converse. Single-valuedness is
`R' ∘ R ≤ P`. Totality is `P ≤ R ∘ R'`. In this representation
[DataPrograms.lift_iff](../Hstar/Oracle/ProgramImages.lean) identifies
small partial images with existence of a total named map `F` satisfying

```
F ∘ E = E ∘ R.
```

Extensionality gives uniqueness. Yet
[DataPrograms.no_total_lift](../Hstar/Oracle/ImageLimit.lean)
excludes a program sending each such `R` to the corresponding `F`,
even when the inputs are restricted to named total functions in an
externally well-founded universe. Approximate the identity by finite
pieces. Each piece extends to a total function diverting every other
input to a fixed infinite set. This changes the image of that set at
every finite stage. Continuity precludes the discrete answer required
at the limit. The obstruction concerns this representation and this
uniform operation.

[Selection and mixing](selection.md) reduce the eleven conditions to eight.

## Structural cost

Counting distinct application subterms suggests which definitions to
change first. Run `lake env lean scripts/row_spelling.lean`. The counts
cover the additional closed proof payloads after expansion to the
substitution, constant and join combinators. They exclude the common
core and the proof of a particular goal.

| Extra assertion | Application occurrences | Distinct applications |
| --- | ---: | ---: |
| Original 26 class sentences, external well-foundedness | 14,240,932 | 7,787 |
| [Eleven row sentences](../Hstar/Oracle/WorkRows.lean), same external requirement | 5,122,455 | 3,999 |
| [Direct membership compiler](../Hstar/Oracle/GraphZFC.lean), internal Foundation | 1,630,495 | 3,585 |
| Indexed tables | 559,311 | 2,092 |
| Indexed tables with stages | 655,161 | 2,465 |
| [Eight selection laws](selection.md) | 444,187 | 1,660 |
| Eight selection laws with stages | 540,037 | 2,021 |
| Eight laws with shared constructors | 558,989 | 491 |
| Eight laws with stages and shared constructors | 679,971 | 598 |
| [Callable sets](callable-sets.md) | 290,781 | 1,515 |
| Callable sets with shared constructors | 398,141 | 437 |
| Callable sets with stages and shared constructors | 461,541 | 509 |
| Stages and elementary program laws together | 676,813 | 2,647 |

The first reduction keeps the arithmetic compiler and changes the
theory. The direct compiler still reads table entries by inspecting
pair codes. The indexed compiler removes that work.
[Direct.certified_iff](../Hstar/Oracle/GraphReduction.lean) gives a useful
control for arbitrary finite membership theories. Certification of
the direct extension is equivalent to syntactic consistency of the
input list, and `Direct.exact` identifies its translated consequences.

These are structural counts before equation merging. They do not
measure memory, running time, graph occupancy or theorem discovery
under saturation. In particular a single large ground assertion can
still consume many classes and be difficult to use.
