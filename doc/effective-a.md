# Effective reasoning about A

Can a checker use the type constructor A without deciding contextual
equality? Yes. Two first-order rules prove a family of closure laws.
Even for the resulting Church numeral type, full membership on arbitrary
closed programs is as hard as program totality.

## A finite interface

Work in an [ordered combinatory algebra](../Hstar/Algebra.lean) with
application written by juxtaposition, identity I, composition
`(f ∘ g) x = f (g x)`, order ≤ and binary join ⊔. Application is monotone
in both arguments, distributes over join in function position and reflects
pointwise order. SKJ means substitution S, constant function K and join J,
with application. All the lambdas below abbreviate combinatory terms.

Write `Adm(r,s)` for `r ∘ s ≤ I` and `Add(h)` for the equation
`h (x ⊔ y) = h x ⊔ h y` at all x and y. Take A to be the finite SKJ term
of [the recursive construction](a-simple.md). Use these two laws.

```text
Adm(r,s)  ⇒  f r s ≤ A f

Add(h)
∀ r s, Adm(r,s) ⇒ Add(r) ⇒ h (f r s) ≤ z
------------------------------------------
h (A f) ≤ z
```

[EffectiveA.Rules](../Hstar/A/FiniteRules.lean) states these hypotheses.
The second rule calls for one proof with fresh variables r,s under local
hypotheses. It is first-order because functions are algebra elements.
It has a quantified premise, beyond a ground Horn rule. Proofs in this
finite theory are effectively enumerable, hence provability is Σ⁰₁
(existence of a finite, checkable certificate). This is a metamathematical
argument. We have not implemented a proof parser for the theory.

`EffectiveA.sound` verifies the laws in H*, the concrete order given by
preservation of convergence in every context. Each successful observation
has a single admissible witness with an additive retraction. Additivity
of h combines the finite demands made by one observation. Neither
additivity of every admissible r nor arbitrary movement of A into an
argument is sound. This interface uses consequences of the semantic
construction. No claim of deriving it from the paper's three Horn clauses
in arbitrary algebras is needed.

## Reusable typing proofs

A closure c satisfies `I ≤ c` and `c ∘ c = c`. Membership `x : c` means
`c x = x`. For a generator g let `g[p] = g r s` at `p = (r,s)`.
For `q = (t,u)` put `p q = (r ∘ t,u ∘ s)`. Sufficient conditions are

* `I ≤ g[I,I]`,
* `Add(r) ⇒ Add(g[p])` for admissible p,
* `g[p] ∘ g[q] ≤ g[p q]` for admissible p and q.

`EffectiveA.closure_of_generator` proves that `c = A g` is a closure.
The first condition proves extensivity by the lower rule. Bound the square
using the upper rule first with `h f = f ∘ c`, then with
`h f = g[p] ∘ f`. The second condition licenses the latter use.
Composition of admissible pairs and the third condition finish the bound.
[Structural generator rules](../Hstar/Hereditary/FunctorialClosure.lean)
give reusable sufficient conditions.

For Church numerals N use the generator
`g r s m h x = r (m (s ∘ h ∘ r) (s x))`. Define successor by
`succ m h x = h (m h x)`. In the abstract interface
`numeral_closure` and `numeral_successor` give closure and the rule
`m : N ⇒ succ m : N`. The concrete instance `church_successor` uses the
[compiled terms](../Hstar/Church/NumeralCast.lean).

One may add fixed-point unfolding `Y f = f (Y f)` and leastness
`f x ≤ x ⇒ Y f ≤ x`, proved in [LeastFixedPoint](../Hstar/LeastFixedPoint.lean).
Then the [least closure](closures.md) `V a x = Y (λy. x ⊔ a y)` gives
`x : V a` exactly when `a x ≤ x`. Intersection `P a b = V (a ⊔ b)`
requires both inequalities. These laws are separate from the A interface.

For Horn propagation and pruning inside a callback, the [scoped order](a-scoped-order.md)
keeps the pair available in a single closed comparison.

## Deferral and the limit of proof search

Return a proof from verified facts and a finite set of outstanding
premises. For example, checking two successors of an unknown m can leave
one premise `m : N`. Keep this dependency on every derived equality.
Never merge conditional equalities into unconditional equivalence classes.
A proof under a local pair assumption must retain that scope on deferral.

[Forward.deferred_eventually](../Hstar/Oracle/Deferred.lean) proves that
a conditional finite derivation becomes available in a fair run once
each pending premise has a derivation from verified inputs alone. Fairness
means retaining established facts, eventually inserting supplied facts,
and eventually firing each enabled finite rule instance. Circular support
alone supplies no such derivation.

For a closed comparison `t ≤ u`, enumerate finite argument lists and
convergence certificates for t on them. Each certificate creates a request
for any convergence certificate for u on the same list. Give each search
time in turn. [PartrecCompiler.compare_iff](../Hstar/A/Membership.lean)
proves this exact characterization. Neither a slow response nor an empty
queue at a finite stage decides the comparison.

This is a Π⁰₂ condition (for all challenges there exists a response,
with decidable checking). Equality is two comparisons. Conversely, fix
any cast T that sends some d other than TOP, the greatest behavior, to TOP.
For a numbered partial program e take the [totality probe](a-generator-closure.md)
p that equals TOP exactly when e halts on every input. Set `x = d ⊔ p`.
Monotonicity gives `T x = TOP`. Two non-TOP values have a non-TOP join
since each is killed by a finite list of BOT arguments, and concatenating
the lists kills both. BOT denotes the least behavior. Thus `x : T` holds
exactly when e is total. `PartrecCompiler.totality_manyOne_member` proves
the computable reduction, specialized to the two-valued convergence cast DIV
and Church numerals. Full H* membership is Π⁰₂-complete for these fixed
types. Sound enumerable provability is therefore strictly weaker.

Even DIV outputs denoting BOT occupy [infinitely many unmerged classes](proof-complexity.md)
in every sound enumerable equality theory. Finite elimination
rules can still compare functions on a type, as in
[boolCast_comp_le_iff](../Hstar/Bool.lean). Membership allows error.
Adding a cast to a program always gives an inhabitant of the closure
and may change the program.

## Review

```sh
lake build Hstar.A.FiniteRules Hstar.A.Membership Hstar.Oracle.Deferred
lake env leanchecker Hstar.A.FiniteRules
lake env leanchecker Hstar.A.Membership
lake env leanchecker Hstar.Oracle.Deferred
```
