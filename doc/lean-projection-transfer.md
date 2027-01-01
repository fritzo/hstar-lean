# Bounded graph proofs and short observations

The [bounded calculus](../Hstar/Projection/Core.lean) transfers two kinds
of derivations to the same 33 Horn rules. A proof about sets yields a
closed logical formula. A proof about observed programs yields the short
guarded equation and its native equality. A checked counterexample shows
why the first output alone cannot justify the second by first-order logic.

All theorem names below are relative to
`Hstar.Observation.Completion.Projection`. The underlying programs use
substitution, constant formation and join (SKJ). The rules are interpreted
on the full observational completion.

## Source and scope

The source is a relational fragment of the Calculus of Inductive
Constructions (CIC). It has a natural deduction language and a smaller
typed term language. Their common representation uses membership for
typing and ordered pairs for graphs.

* `Core.Derivation n p` is a natural deduction of formula `p` from a list
  checked by `Core.Principle n`. The number `n` ranges from zero to eight
  and bounds the length of the universe path available as an assumption.
  The free variable of `p` is the family of levels. This bounds access to
  a path, without asserting that the model has exactly that many levels.
* `Core.interpret` verifies each principle in an arbitrary family satisfying
  `Hierarchy.Scales` with a path of eight levels. `Core.transfer` passes the
  same path through `Unified.introduceWithPath` to the conclusion. The
  proof uses first-order completeness and gives no search bound.
* `Core.Typed.Typing` checks variables, abstraction and application to named
  arguments. A context is a formula on the current variables, numbered
  from zero with the newest first. A set, a dependent product or one
  fiber can classify a term. `Core.Typed.transfer` closes the context and
  transfers the resulting typing judgment. `Core.Typed.beta` sends any
  result of an application on the domain to a result of the body.
* `Core.Typed.replay` constructs the identity section whenever the fiber
  over each input contains that input. `Core.Typed.useIdentity` checks
  application of the section. `Core.identity_replay` independently derives
  existence of an identity graph by applying choice to equality.

The fragment omits a general conversion judgment, arbitrary nested
products as term syntax, recursive term elaboration and an automatic
translation from Lean declarations. The following constructions are
available as internal formulas, with proofs of their interpretations.

| Construction | Checked meaning |
| --- | --- |
| Propositions and equality | Natural deduction has equality substitution and quantification. Separation forms predicates including subsets of a singleton. Extensionality identifies equivalent predicates as sets. Quantification over predicates ranges over internal sets. |
| Universes | Membership in a higher level gives cumulativity by transitivity. The path uses one family throughout. |
| Dependent product | For small domain and common output bound in one level, a relation specifies the permitted outputs at each input. `piModel` forms the set of exactly the section graphs in that level. Totality gives an inhabitant. |
| Choice | `dependentChoice` selects a single-valued graph for any total formula with parameters. A functional body forces the selected value. No name for every external function is assumed. |
| Natural numbers and finite indices | `natModel` gives one least inductive set in every level. Its successor adjoins the preceding number. `finModel` splits elimination over that successor into the old indices and the last index. |
| Lists | `listModel` intersects closed predicates inside a level containing the element type. The empty set and ordered pairing give the constructors. Leastness proves induction for internal predicates. |
| Quotients | `mkClass` constructs the class of each point by separation. `edgeClass` relates endpoints of every generating edge. `soundClass` identifies equality of classes with agreement on every invariant predicate, even for a generating relation that is not an equivalence. |

These are graph and predicate principles. General dependent recursion
equations and a term elaborator for quotient elimination remain open.

## Export and a counterexample

[Shortening](../Hstar/Projection/Export.lean) preserves Horn derivability
in both directions. For guarded observations `x` and `y`, the test says
that for every program `f` and value `w`, if `f x = w` then `f y = w`.
`Unified.shorten` instantiates the test at identity and removes the constant
wrappers by computation. The reverse direction uses equality substitution.
`native_eq`, `native_le` and `native_nle` exchange validity with equality,
observational order and failure of order. Failure of order requires the
constant wrappers inside negation. The equality remains guarded at the
domain boundary.

`Core.Applied` combines graph proofs and finite trace deductions using
conjunction and first-order consequence. `Core.project` exports every
derivation concluding with a test. `Core.sum_project` uses the addition
trace and returns the 24-application goal with the machine named.
`Core.projectWith` permits a graph proof and a separate proof connecting
its assertion to a test. The [arithmetic extension](lean-projection-arithmetic.md)
supplies this link automatically for two-variable polynomial identities via
`Representation.Identity.fromCore`. General computable tests remain open.

`Unified.sum_independent` explains the missing hypothesis. A membership
assertion uses only the bottom constant, together with unary actions and
application. Keep those operations and bottom fixed, and interpret the
two distinct syntactic names for the addition observations as different
selectors. Every membership assertion keeps its truth value, while the
identity test distinguishes the selectors. This is a counterexample in
the first-order signature with independent constants. Both observations
still agree in the completion and the Horn theory proves their equality.

## Local arithmetic obligations

[The descent reduction](../Hstar/Projection/Descent.lean) leaves exactly
four sufficient inputs to `Descent.reduce`. All four hold semantically.
In the extended theory, `Arithmetic.cases_proved` derives the three
parity identities and `Arithmetic.split_replay` uses the remaining closed
certificate. `Representation.irrational_replay` independently discharges
the goal by membership descent.

Write `T(m,n)` for the Boolean test of whether the square of the numerator
`m` equals twice the square of the positive denominator `n+1`. Write `F`
for the false selector. The three equations below are guarded by traces
on both arguments. Counts use distinct applications with `MACHINE` named.

| Input | Reason | Applications |
| --- | --- | ---: |
| `splitLaw.certificate` | For any two programs, agreement in the first two cases and invariance of both programs in the third imply agreement everywhere. The denominator decreases. | 121 |
| `T(2m+1,n) = F` | An odd square is odd. | 65 |
| `T(2m,2n) = F` | Cancelling a factor of two would make an odd square even. | 64 |
| `T(2m,2n+1) = T(m,n)` | Divide both squares by four. | 61 |

`sound` proves the descent implication over arbitrary completed programs.
`parity` checks its premises for this test independently of the earlier
irrationality proof. `unchanged` discharges the corresponding equation for
the constant program in the Horn theory. The four obligations and the
original 61-application goal together use 178 distinct named applications.

## Binary presentation

The [printer](../scripts/projection_rules.lean) emits 48 candidate rows
and separately expands the two nullaries to finite programs. Each line
uses prefix application (`APP`) and composition (`COMP`). A comma joins
premises and `|-` precedes a conclusion. Uppercase words denote fixed
symbols and lowercase letters denote variables.

| Rows | Operation |
| --- | --- |
| 1–9 | Closed equations, equality reflection and computation |
| 10–11 | Binary transitivity and pairing, both sparse three-variable exceptions |
| 12–13 | Substitution and an application sequent |
| 14 | Sparse three-variable pullback with both targets guarded |
| 15–21 | Projections, rejection, fixed-point respect, comprehension and separation |
| 22 | Validity of the named premise |
| 23–28 | Native equality, order and failure of order in both directions |
| 29–31 | Two closed trace certificates and output relabeling |
| 32–33 | Exchange between validity and entailment from truth |
| 34–37 | Mutual entailment for the short zero and negation tags |
| 38–41 | Separation of the premise before and after its environment |
| 42–48 | Machine separation through two arguments and reflection of transition order |

The added vocabulary consists of three positive relations and two
nullaries. `LVALID` is unary validity. `LSEQ` is binary entailment in the
five-tag interpretation. Only derived positive sequents need storage.
`LFORM` supplies the original formula domain as a unary guard. The
candidate expects formation facts for the relevant original formulas,
including both substitution targets. Their availability and the occupancy
of the three joins need measurement. The unary proof predicate is absent.

`LEVELS` names the eight-level formula. `Handoff.bounds` and
`Handoff.applied` prove separation from greatest and least behavior on
both sides of its environment argument. `MACHINE` records a trace.
`Unified.three` also proves separation at three arguments. The printer
omits those two three-variable failure-of-order rows to retain the width
restriction. `Unified.fourth` proves exact results when the fourth argument
is either bound.

[The equivalence](../Hstar/Projection/Handoff.lean) is semantic.
`Handoff.equivalent` and `Handoff.sound` cover all 33 original clauses
on every completed assignment. `unpack` requires reconstruction of the
pointwise pair before replacing an arbitrary unary proof by projections.
`extended` handles a genuine pair in the five-tag semantics. `zero` and
`shortNeg` prove mutual entailment with the right injection (`INR`) for
zero and the left injection (`INL`) for negation. `sparse` checks the three
exceptional joins. Rows 17 and 19 retain explicit original-domain guards.
The printed variant has no theorem of equivalent finite proof search.
The previous [certificate migration](lean-projection-coherence.md)
establishes one-way derivability for the trace replacement.

## Review

These commands rebuild the checked modules and reproduce the inventory
and counts.

```sh
lake build Hstar.Projection.Core Hstar.Projection.Descent Hstar.Projection.Handoff Hstar.Projection.Casts
lake build Hstar.Projection.Streams Hstar.Projection.Polynomial
lake env lean --run scripts/projection_rules.lean
lake env lean --run scripts/projection_rules.lean --definitions
lake env lean --run scripts/projection_sizes.lean
lake env leanchecker --verbose Hstar.Projection
lake test
```
