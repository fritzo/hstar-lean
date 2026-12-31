# A projection onto causal vector operations

One finite program turns a [Lean Boolean vector operation](lean-vectors.md)
into one that can emit each bit immediately on reading the corresponding
input. Its fixed points, up to typed equality, are exactly the operations
that preserve prefixes. They are closed under composition and admit
a single membership equation. Even this smaller type has **no** order
observer in the completion.

## Programs as machine states

The state after reading a prefix can itself be a program awaiting the rest
of the input. Consider a function `f` on finite binary words returning a
word of the same length. Write `++` for concatenation, `[b]` for the word
containing just bit `b`, and `drop n` for removing the first `n` bits.
The residual after a word `u` is the function

```text
residual f u v = drop (length u) (f (u ++ v)).
```

Causality means `f (u ++ v) = f u ++ residual f u v` for every pair
of words. A Mealy machine takes one step per input bit and outputs
one bit at each step. Take the initial state to be `f` and use these
two operations on the current program `q`.

```text
output     b q   = head (q [b])
derivative b q v = tail (q ([b] ++ v))
```

Here `head` selects the first bit and `tail` removes it.
[MealyOnline](../Hstar/Oracle/MealyOnline.lean) implements both operations
by ordinary application and composition. For each prefix the machine
emits the last bit of the answer on **that prefix**. Earlier output
is never revised. In particular, feeding it reversal would repeat
the first input bit. This example also illustrates what information
the projection forgets.

[MealyCompile](../Hstar/Oracle/MealyCompile.lean) implements a general
machine as one fold returning a function of the state. The fold on an
empty word ignores the state and returns the empty word. On a nonempty
word it prepends the emitted bit to the result of applying the folded
tail to the next state. This works for infinite state spaces whenever
the transitions and outputs have finite implementations on state names.

## Equations for search

Three finite terms suffice to state a composition law. Write application
by juxtaposition. For a program `f` taking a length and a vector, let
`P` be `onlineProgram`, which supplies the length by counting the input
cells and runs the machine above. Let `R` be `inspect`, the observer of
all pairs consisting of a length and a vector of that length. Finally
let `pipe f g n x = f n (g n x)` be composition at a shared length
`n` and input `x`. The term for `pipe` is `S ∘ (B B)`, where `∘` denotes
composition, `B f g x = f (g x)` and `S f g x = f x (g x)`.

Write `Typed f` for the vector family equation and `Online f` for its
conjunction with `R (P f) = R f`. Pairing bundles the latter two
equations into one, called `guard`. Both judgments are abbreviations.

```text
Typed f                 implies Online (P f)
Typed f                 implies R (P (P f)) = R (P f)
Online f and Online g   imply   Online (pipe f g)
Typed f and Online g    imply   R (P (pipe f g)) = R (pipe (P f) g)
```

The last law characterizes the allowable first stage `g` among typed
programs. If the equation holds for every typed `f`, take the identity
family to deduce `Online g`. In the forward direction, after reading
a prefix `u`, the residual of the composition is the residual of `f`
after `g u` composed with the residual of `g` after `u`.
See [MealyFusion](../Hstar/Oracle/MealyFusion.lean),
[MealyRetract](../Hstar/Oracle/MealyRetract.lean) and
[MealyLaws](../Hstar/Oracle/MealyLaws.lean). These are intended-model
proofs. Idempotence here is observed on typed inputs. There is no
claim that `P ∘ P = P` on all completed programs or that all four
rules can already be eliminated in the foundational Horn calculus.

## Two tests of the design

The state count characterizes finite memory. It can greatly overstate
the program size.

* [The theorem `characterization`](../Hstar/Oracle/MealyCanonical.lean)
  in the namespace `ScottData.LeanVec.Mealy` identifies finite-state
  behavior with causality and finitely many residual functions.
  Every reached state fixes a residual, and the residuals themselves
  form a machine. [MealyFinite](../Hstar/Oracle/MealyFinite.lean)
  compiles such a machine with one table indexed by state for each
  transition and output. This is an existence proof given finiteness.
  It supplies no general procedure for detecting finiteness.
* [MealyCounter](../Hstar/Oracle/MealyCounter.lean) starts at zero,
  reports whether the current count is zero, then increments on true
  or decrements on false, stopping at zero on underflow. All counts
  are reachable. Repeated false bits distinguish any two counts.
  Hence no finite-state machine suffices. Yet the state is simply a
  list of identities. Pushing, popping and testing emptiness give
  one finite implementation for every vector length. It uses
  [228 distinct applications](vector-cost.md), compared with 1,404
  for the table compiler at length eight alone.

The quantifier boundary persists even for causal programs.
A clock state can output bit `n` of an arbitrary fixed sequence at
step `n`, starting from zero. Every such operation has a completed
implementation. Iterating the derivative on true and reading the next
output extracts these bits. [MealyLimit](../Hstar/Oracle/MealyLimit.lean)
therefore rules out one comparison testing whether an arbitrary program
returns the greatest element on **all** causal operators. This uses
[the binary reading obstruction](binary-search.md). A membership
equation for a type does not license removing the next universal binder.
