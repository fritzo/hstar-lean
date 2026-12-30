# Induction at an arbitrary projection

The rotation, squaring, simulation, path closure and sufficient strategy
rules of [modal induction](modal-induction.md) and [rule induction](rule-induction.md)
work at every idempotent program. They need no enumeration, choice of
numerals or representation of sets. Lean names below are relative to
`Hstar.Observation.Completion`.

See [predicate projections for branching data](data-projections.md) for the
finite construction on products, sums and binary trees.

## The algebra

An object is a program `P` with the equation `P (P x) = P x` for every
program `x`. Its image is called a retract. Write `Q` and `R` for other
such programs, `I` for identity, `BOT` for the least behavior, `≤` for
observational order and `∘` for composition. For a program `f` taking
inputs from `Q` to outputs in `P`, define its normalization `D(P,Q,f)`.
The product `f *Q g` passes the output of `g` through the intermediate
projection `Q` before applying `f`.

```text
D(P,Q,f) = P ∘ f ∘ Q
f *Q g   = f ∘ Q ∘ g

D(P,P,I)        = P
D(P,R,f *Q g)   = D(P,Q,f) ∘ D(Q,R,g)
(f *P g) *Q h   = f *P (g *Q h)
```

These are literal equalities on all inputs. For the rest of this section
write `F = D(P,P,f)`. The judgment `Total(P,f)` says that for every `x`,
if `P x ≤ F x` then `P x ≤ P BOT`. Equivalently, every postfixed point
of `F` lies below the bottom of the retract (`Projection.Total.bound`).
This definition is meaningful even for the identity projection and for
every closure from the universal closure combinator.

[ProjectionAlgebra](../Hstar/Oracle/ProjectionAlgebra.lean) gives the
basic rules. To see why checking the square suffices, a postfixed point
of the square together with its first iterate has a join postfixed for
the original operator. Monotonicity suffices for that step. Rotation
allows the two factors to cross between different retracts. Its strictness
premise brings the bottom of one retract back to the bottom of the other.

## Path closure

Universal closure `V` sends `F` and `x` to the least upper bound of `x`
closed under `F`, in the sense of the least `y` satisfying `x ≤ y` and
`F y ≤ y`. Normalize the result at both ends.

```text
paths(P,f)      = V F
saturation(P,f) = D(P,P,paths(P,f))
positive(P,f)   = f *P paths(P,f)
```

[ProjectionClosure](../Hstar/Oracle/ProjectionClosure.lean) proves that
saturation is itself a projection. It is the least invariant extension
in the retract, and `Total(P,positive(P,f))` is equivalent to `Total(P,f)`.
For the hard direction put `y = V F (P x)`. If `P x ≤ F y`, then `F y`
already extends `P x` and is invariant by monotonicity. Minimality yields
`y ≤ F y`, so totality finishes the argument.

## Two independent projections

Rules and goals can have different types. Let `P` describe goals, `Q`
describe rules, `a` test premises and `b` test conclusions. A program `x`
is closed if `D(Q,P,b) x ≤ D(Q,P,a) x`. The judgment
`Generates(P,Q,a,b,p)` says that every closed `x` satisfies `P x ≤ P p`.
It is a single exclusion judgment by `Projection.generates_iff`.

[ProjectionRules](../Hstar/Oracle/ProjectionRules.lean) proves a rule for
a routing program `l` whose normalized form is `D(P,Q,l)`.

```text
P ≤ D(P,P,l *Q b)       Total(P,l *Q a)
---------------------------------------
          Generates(P,Q,a,b,BOT)
```

[ScottProjection](../Hstar/Oracle/ScottProjection.lean) recovers the
previous normalized programs by definitional equality and both earlier
judgments by logical equivalence.

## A boundary at binary join

Even a projection with two possible outputs can invalidate termination
of a commuting union. The extra law for joining representatives is

```text
P (P x ⊔ P y) = P (x ⊔ y)
```

Here `⊔` is program join. [ProjectionJoin](../Hstar/Oracle/ProjectionJoin.lean)
proves this law equivalent to the requirement that equality after
projection be a congruence for join. Every extensive projection satisfies
it. It is weaker in form than requiring that the projection distribute
over joins.

The counterexample tests whether self-application gives a nonzero result,
returning the greatest behavior if so and the least otherwise. This is
idempotent. Two constant programs return separate probes, each of which
fails on itself. Their normalized forms are identical and terminate.
Their normalized composites commute. The joined probe succeeds through
cross-application, so the joined program fails totality.
`Projection.commuting_counterexample` checks the construction. Join
compatibility alone has not been shown sufficient for the full union rule.

## Review

The following commands build the algebra and replay its boundary example.

```sh
lake build Hstar.Oracle.ScottProjection
lake env leanchecker Hstar.Oracle.ProjectionJoin
lake test
```
