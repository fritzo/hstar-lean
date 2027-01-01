# Proof-erased Lean projection, first sprint

Three universal equations have checked Horn deductions in
`Hstar.Observation.Completion`, the completed order of observable program
behaviors. All four measured statements shrink when we keep Scott programs
raw and guard equality at the boundary. Irrationality of the square root of
two has a checked interpretation and descent proof. The later
[arithmetic extension](lean-projection-arithmetic.md) supplies a Horn deduction.

This page records the original encodings and measurements. See the
[linked inventory](lean-projection-handoff.md) for current results.

## What the translator accepts

The input is a typed fragment embedded in Lean. A
[realizer](../Hstar/Projection/Programs.lean) supplies a finite program
and a proof that it implements a Lean function on specified encodings.
[Operation.compare](../Hstar/Projection/Translation.lean) compares two
operations on the same inputs and output encoding. `Query.project` produces
one closed formula. Only programs and domains enter that formula.
`Operation.conclude` recovers pointwise equality from a deduction and an
injective output encoding. A general reader for elaborated Lean expressions
is outside this fragment.

For example, `binaryNat` takes a Lean binary operation, its program and
a correctness theorem. This code uses the namespace
`Hstar.Observation.Completion.Projection`.

```lean
def additionGoal : Query :=
  let p := binaryNat (· + ·) addition read_add
  p.compare p.flip
```

The replays use arbitrary finite programs for the function parameters.
To read them at Lean types, take types `α, β, γ`, functions `f : α → β`,
`g : β → γ`, realizers for those functions and an injective encoding of the
final element type. Write `∘` for composition.

| Statement and quantified inputs | Horn deduction | Lean interpretation |
| --- | --- | --- |
| `(xs.map f).map g = xs.map (g ∘ f)` for `xs : List α` | `maps_replay` | `list_result` |
| `m + n = n + m` for natural numbers `m, n` | `sums_replay` | `sums_meaning`, `sum_result` |
| `(v.map f).get i = f (v.get i)` for lengths `n`, vectors `v : Vector α n` and positions `i : Fin n` | `vectors_replay` | `vector_result` |
| `q ≠ 0 → p*p ≠ 2*(q*q)` for natural numbers `p, q` | `Representation.irrational_replay` in the extended theory | `irrational_meaning`, `irrational_valid` |

The [replays](../Hstar/Projection/Replays.lean) have no initial facts.
List composition and vector lookup share fold fusion. A vector becomes a
Scott list and lookup builds a table of results. The deduction compares
whole tables. `Position` pairs the vector with a position of the same length,
so `Realizer.get` reads only valid entries, and there is no position at
length zero. Addition derives zero and successor in the opposite argument
and compares nested traces. For irrationality, the program enumerates
positive denominators by successor. The semantic proof sends a putative
solution `(p,q)` to `(q,p/2)` with smaller sum. Translating that argument
requires a deduction of the arithmetic identities and descent invariant.

## What can be exported

Typed equality becomes a program equation only on a justified domain.
For a Scott closure `a` (an extensive idempotent program), any output
program `b` and arbitrary completed programs `f, g`,
[arrow_eq_iff](../Hstar/Projection/Validity.lean) gives the following
criterion. Juxtaposition is application and `ARROW a b f x = b (f (a x))`.

```text
ARROW a b f = ARROW a b g   ↔   ∀ x, a x = x → b (f x) = b (g x)
```

Result casts disappear on fixed outputs. A smaller domain needs its own
guard. `Domain.exact` characterizes the guard by every finite sequence of
transitions from a seed. `numbers_iff` and `lists_iff` identify precisely
the Scott numerals and finite lists of completed elements. In
`singleton_test`, identity and constant identity agree on the singleton
containing identity, yet the theory cannot prove their raw equality.

## The 17 open rules

[Schema.sound](../Hstar/Projection/Induction.lean) quantifies over every
assignment of completed elements. `Schema.exact` identifies its finite
specialization with the bundle used by `Deduction.proves`.
`Schema.allowed` checks the two-variable limit on conditional rules and
negative conclusions. There are no sparse exceptions.

| Count | Rules | Variables and justification |
| --- | --- | --- |
| 6 | [Closed combinator equations](../Hstar/Oracle/ShortBasis.lean) | None. `Audit.Short.law` and `certified` |
| 2 | Substitution and constant application | Three and two respectively. Unconditional equations by `subs_apply` and `k_apply` |
| 6 | Import and export equality, order and failure of order | Two each. `Schema.literal_sound` |
| 1 | Transport a trace along a function commuting with transitions | Two. `TraceTest.natural` |
| 1 | Exchange the observed argument with the next argument | Two. `transpose_law` |
| 1 | Apply a function to every output of a trace | Three. Unconditional equation by `relabel_law` |

The two conditional trace rules project fields from arbitrary inputs.
At use sites the first takes a pair of transitions and a function, the
second takes a transition with its seed and a pair of functions.
`inductionStep` derives equality on every generated input from equality
at the seed and two proofs of commutation with the same output transition.
Datatypes supply terms only. The two three-variable equations admit
bracket abstraction.

The existing combinator vocabulary gains **one positive unary relation**
`LVALID`, represented by `Work.truth`. There are no new binary functions,
binary relations or nullary symbols, hence no new arity boundaries needing
`NLESS` (failure of observational order) separation. `EQUAL` denotes
program equality and `LESS` the observational order. Every term expands
to substitution (`S`), constant formation (`K`), join (`J`) and application,
abbreviated SKJ.

`LVALID` requires an existing annihilator formula true at every
environment. `compatible` proves agreement with the extended callable-set
interpretation on the original formula domain. `equal_iff`, `order_iff`
and `failure_iff` give both directions of the literal bridges. Negation
of order first makes both arguments constant in the environment.
`false_invalid` and `false_underivable` exclude projected falsehood.

## Measurements

Guarding at comparison saves 11 to 21 distinct named applications per
statement. Addition needs the fewest applications for its statement
and the most intermediate applications in its deduction.

| Goal | Named | Named with casts | Expanded | Expanded with casts | Steps | Extra applications |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| List composition | 102 / 56 | 207 / 69 | 6818 / 115 | 15725 / 155 | 107 | 56 |
| Vector lookup | 94 / 57 | 189 / 78 | 6160 / 118 | 16079 / 167 | 107 | 56 |
| Addition | 112 / 38 | 176 / 49 | 7746 / 96 | 15646 / 134 | 371 | 204 |
| Square root of two | 183 / 75 | 328 / 92 | 11068 / 132 | 28867 / 176 | — | — |

Each pair gives leaf occurrences / distinct applications before any
equational merges. The [script](../scripts/projection_sizes.lean) uses
the left and right injections as concrete function parameters and counts
exact matches to its list of existing names as leaves. Expanded terms use
only SKJ. The [comparison](../Hstar/Projection/Casts.lean) adds arrow
casts to the operations while retaining the same guards. For tables the
cast version follows from the raw one and agrees at every valid position.

Steps count the conclusions in `Deduction.steps`, including repetitions,
reflexivity, congruence and one step per certified open conversion.
Extra applications count distinct subterms of those conclusions absent
from the goal, equal here under both naming conventions. Internal reduction
steps of conversions and discovery costs under finite saturation are unmeasured.

## Reproduction and follow-up

Run the following commands from the repository root. The
[headline checks](../Test/Headlines/Projection.lean) pin statements and axioms.

```sh
lake build Hstar.Projection.Casts Hstar.Projection.Streams Hstar.Projection.Polynomial
lake env lean --run scripts/projection_sizes.lean
lake env leanchecker --verbose Hstar.Projection
lake test
```

The [second sprint](lean-projection-coherence.md) establishes coherence
for represented outputs on covered domains, including a common model
for binary numerical operations. Forward proof transfer from the full
Calculus of Inductive Constructions at fixed finite universe depth
remains open.
