# From internal arithmetic to guarded programs

One fixed representation of arithmetic now exports proofs of universal
two-variable polynomial equations and disequations. Addition commutativity
and irrationality of the square root of two use the shared compact programs,
with 22 and 49 distinct applications respectively. Both yield logical
validity (`LVALID`) and native equality (`EQUAL`) of the guarded programs.

The [higher-order logic layer](hol-projection.md) derives the same two
statements from a shared premise without nested universes.
The [dependent calculus](lean-projection-calculus.md) now derives addition
commutativity by induction and uses this same export.

The Lean names below are relative to
`Hstar.Observation.Completion.Projection`. The programs use substitution,
constant formation and join (SKJ). All free program variables in the
soundness theorem range over the full observational completion.

## How to use the transfer

The [polynomial translator](../Hstar/Projection/Polynomial.lean) takes one
syntax tree for each side. For example, the following declaration expresses
that the square of a natural number never equals twice the square of a
positive natural number.

```lean
open Hstar.Observation.Completion.Projection
open Representation

def exampleGoal : Identity := ⟨false, .square .x, .twice (.square (.succ .y))⟩

example : exampleGoal.query = irrational := rfl
example : Arithmetic.Projects levels exampleGoal.query :=
  exampleGoal.project internal_root
```

Here `false` requests disequality and `true` requests equality. The input
slots `x` and `y` are universally quantified natural numbers. The expression
language also supplies zero, addition and multiplication. The translator
keeps unary programs separate until both arguments are needed. It compiles
disequality by comparing the Boolean equality test to the false selector.

For the eight-level premise and identity `p`, these three entry points produce
`Arithmetic.Projects levels p.query`.

| Theorem in `Representation.Identity` | Input |
| --- | --- |
| `transfer` | A membership derivation of `p.sentence` with a tower of at most eight universes |
| `fromCore` | A bounded [graph calculus](lean-projection-transfer.md) derivation of `p.sentence.shift`. The extra slot names the family of universes |
| `project` | A Horn proof of `assertion p.sentence`, which retains a model and decoder satisfying the fixed representation |

The sentence uses membership and equality only. `Poly.graph_iff` proves
agreement by structural induction. `Identity.sentence_iff` transports the
universal claim through the decoder. None of these entry points asks for a
theorem-specific implication to a program test. The supported fragment
lies in the first universal arithmetic class (Π₁⁰), whose predicates have
a computable test under universal number quantifiers. General computable
predicates, arbitrary arity and automatic extraction from Lean declarations
remain outside this translator.

## What the premise says

[The linked premise](../Hstar/Projection/Representation.lean) retains the
eight universes and recursion stages on the same data vertices. It adds
program actions, elementary arithmetic and two decoders. `extends_levels`
recovers the earlier universe assertion. This strengthening matters because
`Unified.sum_independent` permits independent interpretations of program
names in the earlier signature.

`linked` uses the same two decoders with just the callable set laws
and elementary arithmetic. `forget_levels` removes the eight levels and
recursion stages while retaining the witness. `Identity.InternalAt`
indexes the proof by its premise. The assertion being proved keeps the
decoder and membership witness and can discard the universe chain.
The arithmetic actions now include duplication, `W f x = f x x`. Square
duplicates the argument to iterative multiplication and doubling duplicates
it to addition. The equation with multiplication by two requires a numeral.

* `Arithmetic.Number` tests whether every pair of programs agreeing under
  the numerical trace agrees at the proposed input. `number_iff` identifies
  exactly the finite Scott numerals. Zero is the constant selector `K`.
  Successor is the right injection `INR`. The trace uses the shared
  observation machine `MACHINE`.
* `Link` decodes the least inductive set bijectively onto this domain.
  It relates membership to strict decrease and identifies successor,
  addition and multiplication with their internal graphs. In
  [the ordinal construction](../Hstar/Projection/Ordinals.lean), iteration
  tests every graph closed under the step up to the input ordinal.
  A finite table witnesses uniqueness at each standard index.
  `Applying.wellFoundedModel` preserves well-foundedness from the countable
  model construction. Only the realization proof needs external
  well-foundedness.
* `Lists.Link` sends the empty set to Scott nil and the ordered pair
  `{a, {a, t}}` to cons with head supplied by a function on the vertex
  `a` and tail decoded from `t`. The list trace agrees exactly with tests
  over all vertices and all such functions. The proof assigns distinct
  vertices to list positions, so it covers arbitrary completed elements.
  It specifies the constructors and observations. It makes no claim of a
  bijection between all vertices and lists.
* `Arithmetic.Tree.reflect` removes the logical wrappers by induction on
  application trees. Only the selected leaves are literals. The negative
  check `distinct` rules out a proof that the two argument projections
  agree, using the numerals zero and one.

`Representation.exact_rules`, `allowed` and `holds_all` check the 33
clauses and their variable bound. The only change is the closed premise.
There are no additional nullary symbols or relations. The [binary presentation](lean-projection-handoff.md)
names this linked assertion `LEVELS`. `Handoff.bounds` and `Handoff.applied`
separate it from both order extremes before and after application.

## Two routes through descent

The global argument uses separation and foundation on a membership formula.
`Identity.counter` says that some first argument violates the identity at
the given second argument. `Identity.decreases` requires another violation
at a member of that second argument. `Identity.foundation` separates the
bad second arguments from the least inductive set. A nonempty result has
a membership-minimal element, contradicting decrease. This inference uses
only Zermelo–Fraenkel set theory with choice.

For irrationality, write `m` for the numerator and `n+1` for the denominator.
An odd numerator is impossible by parity. With numerator `2u`, an even
`n` would give an odd square equal to an even number after cancellation.
For `n = 2v+1`, cancel four to obtain the same violation at `u,v`.
`descent_step` proves this decrease in the linked model.
`internal_root` applies foundation and `irrational_replay` projects the
result. Addition uses the same inference with a predecessor in `sum_step`.
The premise supplies addition's zero and successor equations. It does
not assume commutativity of addition.

These are internal Horn proofs built using the linked arithmetic laws and
first-order completeness. A separate natural deduction object of type
`Hierarchy.Derivation` for irrationality has not been constructed.

The [local comparison](../Hstar/Projection/Arithmetic.lean) omits universes.
`elementary_irrational` uses least successful second arguments for arbitrary
binary programs. Independently, `cases_proved` proves the three parity
equations of `Descent.reduceIn` from the elementary equations alone.
`split_replay` supplies the fourth input as a closed certificate for arbitrary
programs, certified by `Descent.sound`. The original 33 clauses alone have
no such derivation here. Neither comparison gives a constructive enumeration
of all primitive Horn steps or a bound on finite search.

## Measurements and checks

The statements stay small even as the shared premise grows. These are
syntactic counts with the observation machine named, before equational
merging. They measure neither probabilistic code length nor proof depth.

| Formula or program | Named leaves | Distinct applications |
| --- | ---: | ---: |
| Earlier universe premise | 13,388 | 656 |
| Elementary actions and arithmetic | 5,705 | 380 |
| Least successful argument principle alone | 1,951 | 129 |
| Combined local premise | 7,648 | 430 |
| Shared premise in the packed sequent | 66,730 | 1,721 |
| Eight-level premise in the packed sequent | 71,972 | 1,889 |
| Linked formula named by `LEVELS` | 71,960 | 1,882 |
| Linked assertion of irrationality | 106,271 | 2,197 |
| Projected addition commutativity | 42 | 22 |
| Projected irrationality | 86 | 49 |

Run the checks from the repository root.

```sh
lake build Hstar.HOL.Retraction Hstar.Projection.Casts Hstar.Projection.Streams
lake env lean --run scripts/projection_sizes.lean
lake env leanchecker --verbose Hstar.Projection
lake test
```
