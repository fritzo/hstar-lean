# Reflection by retaining counterexamples

A single witness principle links the [ranked proof calculus](ranked-calculus.md)
to comprehension. Whenever a ranked exclusion fails in the completion,
retain one input witnessing failure. This principle has a countable model
correct at every finite rank. No uniform choice program is needed.

## The principle

A collection of programs can evaluate the same judgments with all
quantifiers restricted to itself. Fix a collection `M` containing the
embedded finite behaviors and closed under application. For a natural
number `n` and a program `e`, write `H(n,e)` for `Reflection.Holds n e`.
At zero the two projections of the program agree. At the successor rank
every input fails the preceding judgment. `Internal M n e` repeats that
recursion, restricting inputs to the collection.

* `AccurateAt M n` means that internal and external judgments agree for
  every program in the collection at rank `n`.
* `ReflectsAt M n` means that for every `e` in the collection, if any
  input `x` satisfies `H(n,e x)`, some such input belongs to the collection.
  Here `e x` denotes application.

[LocalReflection](../Hstar/Oracle/LocalReflection.lean) proves
`accurate_step`. Given accuracy at rank `n`, accuracy at the next rank
is equivalent to retaining the witnesses at rank `n`. Rank zero is
automatically accurate. Thus the full hierarchy needs only one form
of witness rule. It is an external closure condition on a collection.
The universal satisfiability premise is not a forward search procedure.

## What the witnesses buy

Keeping rank-one witnesses suffices for every arithmetic table.
Take a generated datatype with its seed, constructor and case decoder
in the collection. Normalize a program's result to the least behavior
if it is least, and the greatest behavior otherwise. Two programs
complement each other precisely when their normalized results differ
on all generated data. A counterexample supplies a datum, its selector
and equality of the normalized results. Thus a single rank-one test
checks a proposed complement (`complementCheck_at`).
`reflects_tables` uses the unary complementation characterization.

At any rank `n`, retaining rank `n+1` witnesses suffices for collecting
the query's extension on generated data. The query body and the
environment must belong to the collection. The proof of
`reflected_collection` first uses existence in the whole completion,
then retains one witness satisfying the agreement test. All quantified
inputs of the external test range over the completion.

The same rank-one witness condition supplies [least solutions of program
comparisons](rule-induction.md), including systems with several
alternative rules for a goal.

## Reducing the rank

A universal binder can reuse the input of an existing exclusion.
Give the exclusion a pair consisting of the new input and the old
challenge. At rank zero promote the equation once. Restricting the
binder to a generated datatype adds a selector check of rank zero.
The test uses one shared input throughout. No special behavior of
malformed pairs is assumed.

| Operation on a query of rank n | Existing expansion | Alternative expansion |
| --- | --- | --- |
| Universal binding over programs | n + 2 | maximum of 1 and n |
| Universal binding over generated data | n + 2 | maximum of 1 and n |
| Agreement of a proposed name with the query | n + 3 | n + 1 |
| Existence of a name | n + 7 | n + 3 |

[Query.fused_at](../Hstar/Oracle/FusedQuantifier.lean) proves the
binder semantics. [Query.collectOver_at](../Hstar/Oracle/ReflectedCollection.lean)
checks the optimized existence assertion against the original rule.
The outputs agree in truth. Their program bodies and ranks differ.
The original proof compiler continues to target the original body.
`ClosedPrograms` gives the same closure proofs for finite terms and for
collections with non-finite parameters. Rank counts quantifier levels.
Measuring the actual cost of the two bodies in saturated search remains open.

## How many programs are needed

Countably many suffice even when there are names for all internal queries.
`small_tables` closes any countable list of parameters under finite constants,
application and one externally chosen complement operation.
`small_reflecting` instead closes under one external witness choice per rank.
Each element has a finite construction history over countably many choices.
The choices themselves need not be computable.

`small_collection` combines accuracy at every rank with internal collection
for every query whose program body and environment belong to the collection.
A diagonal predicate on the generated data still has no name there.
Thus missing external subsets is compatible with complete accuracy for
this language. This is a construction inside Lean using full external
semantics and classical choice. It does not prove that the arithmetic
policy is strictly weaker, nor does it derive the witness principle in a
weaker foundational theory. The unrestricted proof rules allow parameters
outside a chosen collection.

## Review

The following commands check the two uses of reflection and the model.

```sh
lake build Hstar.Oracle.ExclusionCollection Hstar.Oracle.ReflectedCollection
lake env leanchecker Hstar.Oracle.ReflectedCollection
lake test
```

## Retention and existence

The [bisimulation example](matching.md#one-pair-versus-all-pairs) separates
a rank-zero witness for one observation from a rank-one witness for a
whole relation. Both use an independent ambient existence argument.
