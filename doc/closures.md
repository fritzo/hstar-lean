# Corrected closure construction

The Lean proofs in `Hstar/Closure.lean` use Mathlib's `OrderHom`,
`ClosureOperator`, and least fixed points. They require a complete lattice D
and a monotone map f : D → D, without binary-join preservation.

Define

```text
Vf(x) = μy. x ⊔ f(y).
```

The key characterization is that Vf(x) is the least y such that

```text
x ≤ y  and  f(y) ≤ y.
```

The proofs establish:

- x ≤ Vf(x), f(Vf(x)) ≤ Vf(x), and f(x) ≤ Vf(x).
- Vf(x) = x iff f(x) ≤ x.
- Vf is monotone, extensive, and idempotent: a closure operator on D.
- Vf is the least closure operator pointwise above f.
- The assignment f ↦ Vf is itself a closure operator on monotone endomaps.
- Vf = μg. id ⊔ f ∘ g in the complete lattice of monotone endomaps.
- If f is Scott-continuous, Vf(x) is the supremum of the finite iterates of
  y ↦ x ⊔ f(y), starting at bottom.

For the intersection construction P(f,g) = V(f ⊔ g), the fixed-point
characterization is

```text
P(f,g)(x) = x  iff  f(x) ≤ x and g(x) ≤ x.
```

When f and g are closures, this says exactly that their intersection has
their common fixed points as inhabitants. P is commutative and associative,
and P(f,f) = Vf. None of these proofs distributes f over a binary join.

## Why the fixed-point orientation matters

The correct iteration retains x before applying f again. This can expose
behavior requiring several pieces of information at once. Replacing
`μg. id ⊔ f ∘ g` with `μg. id ⊔ g ∘ f` cannot be justified merely by
monotonicity or continuity: the latter accumulates separate powers of f.

For example, consider subsets of {a,b,c} and the monotone map

```text
f(X) = {b | a ∈ X} ∪ {c | a ∈ X and b ∈ X}.
```

Starting from {a}, the separate powers give {a}, {b}, ∅, ∅, ... . Their
union is {a,b}. Saturation instead reaches {a,b,c}: after accumulating b,
the input to f contains both a and b. Since this lattice is finite, directed
continuity does not remove the distinction.

This counterexample is proved in `Hstar/ClosureCounterexample.lean`, including
the map's Scott continuity, the exact reversed least fixed point, and the
distinguishing observation c. It rules out the reversed formula as a general
order-theoretic identity; it does not by itself realize this finite lattice
as an SKJ model or exhibit an SKJ counterexample.

## Remaining connection to the calculus

These results do not yet define a model of the lambda-join calculus. In
particular, the following are separate obligations:

1. Choose the intended observational order and its semantic presentation.
2. Relate term application and abstraction to semantic functions.
3. Prove that the finite fixed-point combinator denotes the appropriate
   least fixed point. Syntactic unfolding alone is insufficient.
4. Prove the continuity needed for finite approximation.
5. Establish the relevant adequacy or order-reflection theorem for H*.

The argument here is compatible with investigating a D∞ presentation, but
does not identify all elements of D∞ with definable behaviors. In particular,
the proposed DIV probe approach needs a theorem saying which observations
separate which elements. Enumerating closed probes alone cannot establish
agreement on the whole model.

For the next definability waypoint, seek an independent finite term SEMI
and a proof that it is a closure with fixed points exactly BOT, I, and TOP.
Using A to define SEMI and then SEMI to justify A would be circular. Infinite
joins at every node of join-calculus Böhm trees must be handled explicitly.
