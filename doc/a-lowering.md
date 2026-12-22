# Lowering A and certifying when to stop

A finite table bounds the number of visible changes. It says nothing
about the time between changes. For A, even one change can come later
than any total computable prediction from the callback's source code.

There are three ways to proceed in the checked implementation.

* **Direct elimination** recognizes a fragment of two-variable callbacks
  and removes the binder, before bracket abstraction.
* **A clock** bounds the gap between changes until stabilization. Together
  with a finite table it gives a depth by arithmetic.
* **Per-test evidence** supplies a finite failure witness or an induction
  invariant for each comparison. The maximum failure depth is sufficient.
  First failure depths give the least cutoff.

The two latter approaches compile a finite prefix of the recursive
definition of A. All three preserve the concrete contextual H* meaning
of the result. The terms supplied as inputs may themselves diverge or
contain other occurrences of A.

## Direct elimination

Write p = (r,s), with r ∘ s ≤ I. The following equations apply inside
a single A callback built from constants, application and these calls.

```text
r (s x)             ↦ x
r (s x y₁ ... yₘ)   ↦ TOP       when m ≥ 1
```

For the first rule, recursively lower x. In the second, x and all yᵢ
can mention r and s freely. For example, for any closed H and X,

```text
A (λr s. H (r (s X)) (r (s s r)) (r (s X r s)))
  = H X TOP TOP.
```

The outer H need not preserve joins. One exact pair achieves all three
arguments simultaneously. Individual admissible pairs need only give
an upper-bounded result. Applying the rules to an arbitrary free pair
would be unsound.

[StackLowering](../Hstar/A/StackLowering.lean) uses de Bruijn index 1
for r and 0 for s. The recognizer reconstructs the source from a plan
and checks equality before replacing it. Unsupported bodies retain the
original A binder.

```lean
import Hstar.A.StackLowering
open Hstar Hstar.AStopping

def call : Body := .app (.var 1) (.app (.app (.var 0) (.var 0)) (.var 1))
#guard lowerBody call = Term.top

example : (Algebra.denote (lowerBody call) : Observation.Behavior) =
    Observation.Behavior.app Observation.Behavior.aConstructor
      (Algebra.denote call.bindAll) :=
  lowerBody_correct call
```

### Why the same witness works

Let U₀ = BOT and Uᵢ₊₁ = Φ Uᵢ for the [identity-seeded operator](a-simple.md)

```text
Φ a = ⟨I,I⟩ ⊔ a (widen a).
```

A is the least fixed point of Φ. [StagePairs](../Hstar/A/StagePairs.lean)
proves that Uᵢ represents exactly i pairs in head observations, one for
each width w < i. Each has section idSec w and an exact decoder.
Forwarding checks at successive layers use decreasing remaining depths.
This is a different construction from a single [bounded trial](sampling-a.md).

At width m, applying the section to x and m more arguments constructs
a nested pair. The decoder probes it with TOP and returns TOP. At
greater widths the first extra argument gets packed with x, and a TOP
is appended to the pending arguments. Induction reduces the width to
m. This proves `stack_wide`. With zero extra arguments `decoder_exact`
returns x instead. Consequently the maximum stack length w over the
recognized calls gives a common witness at depth w+1. This proves
`Calls.stage_eq` and `Calls.correct`. The syntactic pass can emit the
simplified result directly, without building even that finite witness.

## Generic stopping certificates

Let g be a closed context taking A as an argument. It may duplicate
that argument. Write yᵢ = g Uᵢ. The sequence increases in observational
order. Finite observation continuity gives

```text
g A ≤ z   iff   ∀ i, yᵢ ≤ z.
```

Thus the goal `Exact g d` is equality of y_d and g A. Neither equality
of the entire U_d with A nor a decision procedure for convergence is
required.

### Clocks and auxiliary state

[Stopping](../Hstar/A/Stopping.lean) samples at depths a + bi, b > 0.
Suppose an increasing state at those ticks is measured by n order tests
as in [finite closure lowering](intersection-lowering.md). Supply two
proofs about adjacent ticks.

1. If the state is unchanged, it is unchanged again at the next tick.
2. If the state is unchanged, the observed result is also unchanged.

Then depth **a + bn** suffices. Every strict increase removes a test.
An equal pair of successive states forces equality forever by induction.
Positive stride makes the sampled depths cofinal.

In [ALowering](../Hstar/Pomagma/ALowering.lean), `Certified.stop_cast`
uses the output itself as state. `Certified.stop` permits richer
auxiliary state. For instance, a deterministic recurrence on the
auxiliary state would imply the first condition, and a readout function
would imply the second. These are proof obligations about the dynamics.
A trace of a few equal samples does not discharge them.

### A necessary and sufficient per-test condition

[ObservationCut](../Hstar/A/ObservationCut.lean) uses a finite family
of predicates Q on approximants, ordered like upper comparisons.

```text
yᵢ ≤ yⱼ   iff   ∀ Q in the table, Q(Uⱼ) → Q(Uᵢ).
```

An existing finite closure certificate covering every yᵢ supplies such
a table via `Certified.exists_table`. In particular, taking g to be
a finite cast after an arbitrary observation gives eventual attainment.
The tests need only separate finite-stage results.

`Table.exact_iff` says a proposed cutoff d is correct **iff every test
still true at d admits an invariant**. For each survivor supply a
predicate Inv with

```text
Inv(BOT)
Inv(x) → Inv(Φ x)
Inv(x) → Q(x).
```

Sufficiency follows by induction and the comparison rule above.
For necessity, the set of all reachable stages is itself an invariant
when the cutoff is correct. This semantic characterization does not
guarantee that an invariant has a finite description in any chosen
proof language.

For computation, `Evidence.keep` carries an invariant proof.
`Evidence.drop j` carries the number j and a proof that Q(Uⱼ) fails.
The generated depth is the maximum j, defaulting to zero.
`Table.exact_cutoff` verifies it. With proofs that each j is the first
failure, `Table.cutoff_le_iff` proves minimality. The program
`lowerTable` emits g applied to a binary numeral iterating Φ from BOT.
The compiler consumes the supplied evidence and does not execute the
semantic predicates. Classical existence of evidence in
`Table.exists_exact` cannot be used as a certificate discovery algorithm.

## Why no universal budget works

For n > 0 consider this closed callback with n extra BOT arguments.

```text
Wₙ r s = r ((s BOT) BOT ... BOT)
U_d Wₙ = BOT    if d ≤ n
U_d Wₙ = TOP    if d > n
A Wₙ   = TOP
```

Widths below n run out of fields and a BOT selector kills the result.
Width n succeeds by the matching-width calculation above. One question,
whether the output is BOT, separates the entire sequence.
`delay_minimal` proves that the minimum depth is exactly n+1.

[StoppingComplexity](../Hstar/A/StoppingComplexity.lean) strengthens this
to a computability obstruction. Given any total computable b on callback
codes, `diagonal_widthProbe` constructs a closed callback t denoting
W at index b(code(t))+1. A fixed SKJ wrapper runs the encoded program
on its own index, then builds a stack from its numerical result. Choose
the program that computes b on the encoding of that wrapper applied
to the given index. This uses the verified partial recursive compiler.

* `no_computable_depth` gives BOT at every stage through the proposed
  bound even though A returns TOP.
* `no_computable_div_depth` keeps the same two-output cast DIV for
  every callback.
* `no_computable_width` defeats every trial width through the proposed
  bound, **at every forwarding depth**.

[CheckingDepth](../Hstar/A/CheckingDepth.lean) asks whether
DIV (U_d t) = DIV (A t) for a fixed d. The positive instances are not
recursively enumerable at any d. Gate W at width d+1 on a program
halting. Divergence returns a bottom callback and makes stopping correct.
Halting exposes the late change. For d > 0 the negative instances are
also not recursively enumerable. Join that late callback with a branch
returning TOP on halting and BOT otherwise. Now halting makes the early
answer correct. These are `depth_not_re` and `depth_complement_not_re`.

These limits concern uniform approximation bounds and certification of
a given cutoff. They do not prohibit exact algebraic elimination on
a fragment, a partial compiler, or other representations of A.

## Review

Run [the executable checks](../Test/ALowering.lean) and replay the proofs.

```sh
lake build
lake env lean Test/ALowering.lean
lake test
for m in A.Stopping A.ObservationCut A.StagePairs A.StackLowering A.StoppingComplexity A.CheckingDepth Pomagma.ALowering
do
  LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.$m
done
```
