# Lowering intersection to finite SKJ

The [finite closure laws](finite-closures.md) give a bound on the number
of iterations needed to compute P C F. The compiler uses that bound to
replace even **partially applied** P C by a finite iterator. F can arrive
later, with no static information about its behavior.

## Running the pass

```lean
import Hstar.Pomagma.IntersectionPass

open Hstar Hstar.Pomagma.Completed.Lowering

def base : Term := .app (.app .typeArrow .div) .div
def input : Term := .app .intersection base
def output : Term := lower 2 [divPlan] input

#eval (input.appCount, output.appCount)  -- (1497, 1340)

example : sem output = sem input := lower_correct 2 [divPlan] input
```

The arguments of `lower` are an analysis budget, a list of certified
subtrees and a closed SKJ term. The pass recognizes explicit applications
of the intersection and arrow combinators by syntactic equality. It can
descend through an arbitrary application context. It does no reduction
to expose a hidden combinator. A recognized plan lowers its certified
children. In a one-sided intersection an unrecognized right operand is
copied verbatim. The pass can leave residual P occurrences.

Register another leaf with `leaf t k hc hs`, where hc proves that the
completed denotation of t is a finite closure and hs bounds its range
cardinality by k. A proof of a sharper table bound can instead be
supplied to `Plan.atom`. One can also register an entire plan. The first
exact source match takes precedence.

[IntersectionPass](../Hstar/Pomagma/IntersectionPass.lean) separates
recognition from checking. A proposal has to carry its leaf proofs,
and `checked` compares its reconstructed source with the input. The
theorem `checked_sound` is independent of how the proposal was found.
For every budget, registry and raw term, `lower_correct` proves equality
on completed observations and `lower_denote` proves equality in the
concrete H* quotient. A rejected proposal can still have optimizable
subterms. No completeness of recognition is assumed.

## What gets computed

[ObservationBounds](../Hstar/Pomagma/ObservationBounds.lean) gives a
certificate `Certified c k n` with two separate upper bounds. There are
at most k outputs and at most n tests. For any two outputs u and v,

```text
u ≤ v  iff  every test true of v is true of u.
```

The tests can be semantic predicates. The compiler only needs the
numbers, so no runtime comparison of completed observations is required.

Write K and N for the output and test bounds.
[IntersectionLowering](../Hstar/Pomagma/IntersectionLowering.lean)
computes the following quantities and proves them sound in `Plan.certified`.

| Expression | K | N | Rounds for this P |
|---|---|---|---|
| Leaf with range bound k | k | k − 1 | |
| D → E | K(E)^K(D) | K(D) × N(E) | |
| P C | 2^(K(C) − 1) | K(C) − 1 | N(C) |
| P C F with arbitrary F | K(C) | N(C) | N(C) |
| P C D with certified C and D | min(K(C), K(D)) | min(N(C), N(D)) | min(N(C), N(D)) |

For arrows, combine each domain output with each **existing result
test**. The proof of the output bound independently injects the arrow
outputs into functions between the two finite ranges. For P C the tests
ask which non-TOP outputs of C are fixed. For P C F, the new closure
lies above C, so its range is a subset of C's range. All the old tests
can be reused. For two certified operands we can take the smaller
cardinality and the smaller table independently. Symmetry of P permits
iteration from either side.

The budget bounds requested intermediate numbers. For example, forming
P C needs N(C). It need not compute K(C) unless a surrounding expression
needs the output or test count of P C. `Plan.fits` checks the children
before asking for a power. This is a conservative guard. It may skip a
plan even if the final minimum is small. The direct `Plan.lower` API
assumes the caller is comfortable computing the necessary bounds.
Neither interface bounds time spent evaluating the resulting SKJ.

## Binary iteration

[IntersectionPower](../Hstar/Pomagma/IntersectionPower.lean) builds a
Church numeral by repeated squaring. The recursive numeral occurs once
per binary digit. The kernel computes

```text
kernel n C F x = (C ∘ (I ⊔ F))^n (C x).
```

The proof `kernel_apply` allows arbitrary completed operands. The theorem
`Certified.kernel_eq` then identifies `kernel n C` with P C. A bound
larger than the actual table is safe since further rounds preserve
the fixed point. The compiler passes C and F as arguments once each.

For n < 2^d, `kernel_size` bounds the kernel by 64 + 17d raw application
nodes. The implementation uses compact expressions for B and C, proved
equal to the standard combinators. The size bound concerns syntax. It
does not assert that normalization takes logarithmic time.

## Example and checks

Let D be DIV, X = D → D, Y = X → X and Z = Y → X. The inferred
(K, N) bounds for X and Y are (4, 2) and (256, 8). Thus Z needs
256 × 2 = 512 tests, even though its cardinality bound is 4^256.

| Expression | Source applications | Lowered applications |
|---|---:|---:|
| P X | 1,497 | 1,340 |
| P Z | 5,601 | 5,540 |

The 512-round kernel alone has 189 applications. The source P has 250.
Larger kernels can exceed the source size. These counts provide no
runtime speedup guarantee.

[Executable checks](../Test/IntersectionLowering.lean) cover both
operand orders, an unknown operand, a mismatched proposal, descent
under a consumer, insufficient budget, and the higher-order example.

```sh
lake build Hstar.Pomagma.IntersectionPass
lake env lean Test/IntersectionLowering.lean
lake test
for m in ObservationBounds IntersectionPower IntersectionLowering IntersectionPass
do
  LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Pomagma.$m
done
```
