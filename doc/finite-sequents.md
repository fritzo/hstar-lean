# Finite conditional reflection

[FiniteSpine](../Hstar/Oracle/FiniteSpine.lean) proves a finite
translation of full second-order arithmetic through the
[sixteen clauses](sequent-algebra.md). Both sides of an inference
are ranks and finite program expressions modulo a generated
congruence. Neither completed equality nor source formula shape
is a premise. Quantification in the model still ranges over all
completed behaviors.

Lean names below are relative to
`Hstar.Observation.Completion.Reflection.Finite`.

## Statement and scope

The theorem `finite_translation` accepts a derivation in
`Power.Deriv .full` and a valid alphabet. It supplies a finite
conclusion derivable under the context guard, together with agreement
with the original formula for every matching parameter environment.
The theorem `translated` also relates this implementation to the
old ranked compiler on arbitrary environments. The two programs
can differ in both syntax and rank.

* [`full`](../Hstar/Oracle/FiniteSequent.lean) proves derivability.
  Its proof uses only the chosen equations. The term indices are
  quotients of finite expressions. The theorem `code_eq` identifies
  equality of represented indices exactly with finite conversion.
* [`sound`](../Hstar/Oracle/FiniteSemantics.lean) validates **all**
  derivations at a split presentation, including derivations outside
  the compiler image. In particular `consistent` rules out deriving the
  false equation from the true equation.
* [`exact_output`](../Hstar/Oracle/FiniteAdequacy.lean) validates
  the conclusion separately. It is essential that the semantics of
  every translated formula, including one containing parameters, is
  checked independently of the proof transformer.

These results establish a lower bound by proof translation. They give
neither a completeness theorem nor an upper bound on strength. The
derivability relation lives in Lean's proposition sort. Extracting
an optimized proof trace from it is a separate task.

## Equation budget

An [alphabet](../Hstar/Oracle/FiniteAlphabet.lean) supplies three
finite programs, a seed, a unary constructor and a decoder. Validity
requires two equations. On the seed the decoder returns the first
branch selector. Composed with the constructor it returns the second
injection. A family of tree spines with an arbitrary leaf and fixed
side tree satisfies these equations (`spine_valid`). The programs
need no built-in arithmetic operations.

[Conversion](../Hstar/Oracle/FiniteEquations.lean) reuses the
[original congruence](../Hstar/Oracle/FiniteConversion.lean). It adds
two equations for abstracting a paired argument and six for the data
presentation. Together with the ten original equation schemes this
gives eighteen, in addition to congruence. The six data equations
give the two tag cases, cancellation, the
predecessor step and the two fold laws. `Converts.sound` validates
each of these equations on the actual finite programs. Allowing the
constructor constantly equal to the seed gives a contradiction
(`constant_failure`). A uniform rule family must carry the split
premises, or specialize to a verified instance.

## Verification

The three commands below rebuild the dependency chain, replay the
last module and check the library.

```sh
lake build Hstar.Oracle.FiniteSpine
lake env leanchecker Hstar.Oracle.FiniteSpine
lake test
```

The [binary presentation](binary-reflection.md) eliminates the
external ranks from the inference rules.

## A guard with no quantifiers

A split orbit can be recognized by a single equation. More generally,
let `E` enumerate a domain, meaning that `E f` is the join of the
results of `f` on its elements. Suppose `u x y` returns identity for
equal data and the least behavior for unequal data. Write `box x`
for the program sending a callback to its result at `x`. Write
`select E p` for the program sending a callback `f` to
`E (fun y => p y (f y))`. Then

```
x is a datum  <=>  select E (u x) = box x
```

[`recognize`](../Hstar/Oracle/DiagonalGuard.lean) proves this without
any assumption on the comparison outside the domain. The forward
direction uses the diagonal on the domain. Conversely the earlier
selection theorem applies to *any* selector giving the indicated box.
On a split orbit the diagonal is a single fold constructing successive
point probes. This yields the rank-zero instance `guard_rank`.

The [executable compiler](../Hstar/Oracle/SequentSpelling.lean)
outputs actual terms on both sides. `Spelling.full` proves binary
derivability and `Spelling.meaning` gives the exact denotation on
matching environments. The generated congruence also permits a
background relation `Alphabet.extra`, empty by default. Validity
requires that all those equations preserve denotation. Even taking
all such equations at once preserves consistency
([`extensional_consistent`](../Hstar/Oracle/GuardComparison.lean)).
This last interpretation is a stress test, with no effective
enumeration claim for semantic equality.
