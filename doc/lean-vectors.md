# Lean vectors as programs

A single program equation characterizes the implementations of a
length-preserving family of functions on Lean vectors. A second equation
compares implementations exactly on their typed inputs. Passing the
whole family as an input to another function changes the problem.
There need no longer be a program that performs this restriction.

## The first dependent arrow

The index and the vector are ordinary arguments. In
`Hstar.Observation.Completion.ScottData.LeanVec`, write

```text
Arrow α β = (n : ℕ) → Vector α n → Vector β n
Runs e d f F = ∀ n x, f (size n) (name e x) = name d (F n x)
```

Here `α` and `β` are Lean types, `n` is a natural number, `x` has length
`n`, and `e` and `d` encode elements as completed programs. The program
`size n` is the list of `n` identities. The name of a vector is the
[Scott list](observed-lists.md) of its element names. No term describing
a Lean declaration occurs in these arguments.

* `image` identifies the vector domain at each index with exactly the
  range of names. `faithful` transfers injectivity of element names.
* `checked` says the equation on a completed program `f` holds exactly
  when some Lean family `F` satisfies `Runs e d f F`. It assumes a
  [presentation](dependent-presentations.md) of the input elements
  and an equation for the output elements. The reverse engineering of
  a Lean function from names uses choice.
* `reflect` says two such programs agree after observation exactly when
  their Lean families are equal, given injective output names.
  `map_vector` produces a finite implementation of Lean's `Vector.map`
  at every length from a finite element implementation.

These statements concern the mathematical operations in Lean.
They leave compilation of arbitrary kernel derivations open.

## One more argument

Even finite fibers can encode a whole binary stream. Take both element
types to be Boolean. Given a sequence `s` of bits, `repeats s` ignores
the input vector of length `n+1` and fills the output with bit `s n`.
At length zero there is just the empty vector. Two fixed finite programs
suffice in opposite directions.

* `inflate` turns a sequence indexed by `size n` into the vector operation.
* `project` supplies a vector of true bits and takes the first output.
  It recovers the sequence from **every** implementation.

Hence `relative` equates representability of these two objects in any
class closed under finite program postprocessing. In the completion
every sequence occurs. By the [binary obstruction](binary-search.md),
`no_check` rules out a single comparison testing whether a supplied
function returns the greatest element on **all** such operators.
`no_observer` rules out an order observer even with arbitrary completed
coefficients. This is consistent with `reflect`, which quantifies over
the inputs to an operator, one type level lower.

## What an oracle buys

A fixed completed parameter leaves some semantic families out of reach.
For every parameter `o`, `escapes` constructs a family `relativeFamily o`
missed by every finite term applied to `o`. The definition enumerates
finite behaviors and uses classical equality to contradict the proposed
bit at its own index. The family depends on the oracle. There is no claim
that it is computable or that it defeats a proof translator.

Three positive results delimit this obstruction.

1. `at_vector` compiles any one Boolean length into a finite decision tree.
   `bounded` compiles any bounded initial segment to one **total** term
   using the identity at all remaining lengths.
2. `growing`, `limit` and `realizes` give every family a completed
   implementation as a supremum of increasing finite partial tables.
   The equality to the lookup program holds even on malformed inputs.
   There is no effectivity assumption on the sequence of terms.
3. `rigid` says comparable total implementations must compute the same
   family. Thus for the escaping family **every** finite stage below
   its realization must be partial on the specified type
   (`partial_necessary`). The total extensions in the first result
   cannot serve as these approximations.

For further search, try to compile the shared operation across lengths.
Use finite tables as a control. Retain an explicit quantifier when the
domain of that quantifier is itself the space of all these operators.
