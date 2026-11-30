# Corrected closure construction

The Lean proofs in `Hstar/ForMathlib/Closure.lean` use Mathlib's `OrderHom`,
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

This counterexample is proved in `Hstar/Counterexamples/ReversedClosure.lean`, including
the map's Scott continuity, the exact reversed least fixed point, and the
distinguishing observation c. It rules out the reversed formula as a general
order-theoretic identity; it does not by itself realize this finite lattice
as an SKJ model or exhibit an SKJ counterexample.

## Concrete calculus results

`Hstar/LeastFixedPoint.lean` proves operational leastness in the concrete H*
observation quotient. `Hstar/DefinableClosure.lean` implements the corrected
V as a finite SKJ term and proves unfolding, leastness, and idempotence.
`Hstar/Div.lean` and `Hstar/Semi.lean` supply the exact DIV and SEMI
classifications. SEMI was proved independently of A completeness.

The abstract complete-lattice results above remain a separate presentation:
the concrete quotient is not assumed to be a complete lattice. Concrete
proofs use operational leastness and finite observations directly. A
comparison with a specified Scott/D∞ model remains open; see
[completed-observations.md](completed-observations.md).

The next concrete interface is P and its prefixed-point characterization,
for use in disambiguated algebraic types; see the [active plan](proof-plan.md).
