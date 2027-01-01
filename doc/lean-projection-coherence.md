# Generated equations and callable sets

One 33-rule Horn theory now proves both [generated program equations](lean-projection-sprint.md)
and a logical substitution principle in [eight callable universes](program-foundations.md).
The main coherence theorem relates the observed outputs of two operations
to membership in every named subset of a larger universe. For binary
numerical operations the construction supplies the required representations.

## What agrees

The [coherence theorems](../Hstar/Projection/Coherence.lean) compare two
ways of testing equality. All names below are in
`Hstar.Observation.Completion.Projection.Unified` unless qualified.

Let `U` belong to the next level `V`. Write `e x y` for membership of
`x` in `y`. A predicate on `U` is named if its restriction is represented
by a callable table. For elements `x,y` of `U`, define `respects` by

```text
∀ p, e p V → (∀ z, e z p → e z U) → e x p → e y p.
```

`restricted` identifies this condition with substitution into every
named predicate on `U`. The predicate of equality to `x` has a table.
Its representing subset in `V` separates `x` from every other element.
Consequently `substitution` proves equivalence with Leibniz equality,
`∀ P, P x → P y`, even when the model omits external subsets.

`substitution_replay` derives the universally quantified equivalence as
a closed validity claim. Its formula binds both levels in the same family,
both elements and the predicate. It retains the membership path witnessing
eight levels. `introduce` transfers any conclusion of the indexed language
proved uniformly for families satisfying the level conditions. This uses
the existing first-order completeness theorem. It provides a finite Horn
derivation without a bound on search or an enumerated list of steps.

For an output type, let `b` be its Scott encoding and `a` its set encoding
in `U`. `Related b a` means they identify exactly the same pairs.
For operations `p,q` implementing functions `f,g` with these outputs,

* `evaluate` compares the raw computations at each supplied input. It
  suffices for valid vector positions, even when lookup tables say more.
* `coherent` proves that projected equality is valid if and only if
  `respects` holds for the two names `a (f x)` and `a (g x)` at every
  input `x`, provided the supplied inputs cover the observation domain.
  `callable` writes membership directly as application of the membership
  program to the set and the element, with result `BOT`, the least behavior.
* `number_coverage` proves coverage for pairs of natural numbers.
  `list_coverage` covers lists with arbitrary completed elements.
  Restrictions to smaller element types and dependent positions need
  their own coverage argument for the reverse implication.
* `nested` extracts two adjacent levels from the checked existence
  assertion. `numeral_names` iterates set successor inside an inductive
  set and uses asymmetry of membership to prove injectivity.
  `numeric_model` chooses the same names for every pair of binary numerical
  operations. These are semantic witnesses. Finite programs implementing
  all the chosen names have not been constructed.

`tests_replay` takes any trace deduction and proves substitution under
two logical binders. For the two guarded programs `l,r` it derives
`∀ p w, p l = w → p r = w`. `tests_iff` proves exact agreement by testing
with the identity. `sum_tests` applies this to addition and `sum_membership`
transfers the result to every represented subset of one common model.

## Rule inventory

[The draft](../Hstar/Projection/Logic.lean) shares its eight computation
laws with the logical core. The list below follows `draft` in order.
`exact` identifies its specialization with `bundle`, `sound` checks every
assignment in the full completion, and `allowed` checks the variable limit.

| Positions | Contents |
| --- | --- |
| 1–6 | Six closed combinator equations |
| 7 | Export equality from a sequent with true antecedent |
| 8–9 | Substitution and constant application |
| 10–11 | Sequent transitivity and conjunction introduction |
| 12–14 | Substitution, initial equality test, pullback |
| 15–18 | Left and right projection, rejection introduction and elimination |
| 19–21 | Fixed-point respect, annihilator comprehension, separation |
| 22 | A closed assertion of callable sets, stages and eight nested universes |
| 23–28 | Import and export equality, order and failure of order |
| 29–31 | Trace transport, argument exchange and output relabeling |
| 32–33 | Convert between validity and a sequent with true antecedent |

`local_in` preserves the first sprint's deductions. `no_false` excludes
projected falsehood. Neither theory adds an axiom to Lean.

## Representation costs

The [alternative presentation](../Hstar/Projection/Certificates.lean)
replaces positions 29 and 30 by closed assertions of the same laws on
independent variables. `state_valid` and `swap_valid` prove the underlying
three- and four-variable implications over the completion. Only the
closed certificates enter the rule list. `migrate` transfers every
deduction of the first presentation to the second, including signed
inferences. Logical specialization can still construct tuples internally.
The theorem establishes one direction of transfer.

Both versions use finite terms over substitution, constant formation
and join (SKJ). The following inventory is relative to the existing
combinator vocabulary.

| Symbol | Status and justification |
| --- | --- |
| `LVALID` | Positive unary predicate from the first sprint, represented by `Work.truth` |
| `LPROOF` | Positive unary predicate for a sequent, represented by the existing `Work.Tag.proof`. Its argument pairs two formulas pointwise. |
| `MACHINE` | Proposed nullary abbreviation for `TraceTest.machine`. Its three arguments are transition, output and state. The fourth selects from a pair. |
| `LSEQ` | Positive binary view used by the [linked presentation](lean-projection-handoff.md). Keep only proved implications between formed formulas. `Flat.Exchange.push_iff` gives its exact meaning. Occupancy and join costs remain unmeasured. |

There are no new binary functions or binary relations in the checked
lists. The binary view can bypass constructing antecedent and
consequent pairs. Its candidate three-variable joins are positive
transitivity and pairing, and pullback with both targets guarded by
formula formation. Their performance would need separate measurement.

`NLESS` means failure of observational order. `machine_bounds`, `one_arg`,
`two_args` and `three` prove both `NLESS TOP t` and `NLESS t BOT` for
each partial application `t` through three arbitrary arguments. Here
`TOP` is the greatest behavior. `fourth` proves exact results on both
bounds at the fourth argument. `machine_order` reflects the order of
transitions after one argument. No extra semantic constant is needed.

## Measurements

Naming the machine saves 14 distinct applications in each local goal.
The [measurement script](../scripts/projection_sizes.lean) compares
exact subterms before any equational merging, using the same function
parameters as in the first sprint. The [linked inventory](lean-projection-handoff.md)
adds the arithmetic and list representation assertions.

| Goal | Applications before / after naming | Conversions | Conditional equation steps | Distinct pair roots | Extra applications for those roots |
| --- | ---: | ---: | ---: | ---: | ---: |
| List composition | 52 / 38 | 16 | 2 | 1 | 4 |
| Vector lookup after two maps | 48 / 34 | 15 | 2 | 1 | 2 |
| Addition | 36 / 22 | 73 | 7 | 5 | 19 |
| Square root of two | 69 / 55 | — | — | — | — |

Pair roots count distinct arguments of the form `PAIR x y` in the two
slots of conditional equation steps. Extra applications include their
fields and exclude subterms already in the goal. Conversions are certified
open equations counted once each in the 103, 87 or 371 high-level steps.

| Logical payload | Existing names | With machine named | Fully expanded |
| --- | ---: | ---: | ---: |
| Both alternative trace certificates together | 91 | 77 | 147 |
| Unlinked eight-level premise | 656 | 656 | 714 |
| Substitution conclusion | 630 | 630 | 673 |
| Premise and conclusion together | 704 | 704 | 762 |
| Addition under arbitrary tests | 70 | 58 | 128 |

The substitution goal adds 48 distinct applications beyond the premise.
The cost of discovering the proof by finite saturation remains open.

## Review

Run these checks from the repository root.

```sh
lake build Hstar.Projection.Casts Hstar.Projection.Coherence Hstar.Projection.Certificates
lake build Hstar.Projection.Streams Hstar.Projection.Polynomial
lake env lean --run scripts/projection_sizes.lean
lake env leanchecker --verbose Hstar.Projection
lake test
```

The [bounded transfer results](lean-projection-transfer.md) extend this
presentation with typed graph derivations, a binary rule inventory and
a reduction of the square root of two problem to four Horn obligations.
The [linked arithmetic premise](lean-projection-arithmetic.md) gives
automatic export for two-variable polynomial identities. Discovery costs
at fixed carrier sizes remain open.
