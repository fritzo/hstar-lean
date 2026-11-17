# A uniquely characterized by the current algebraic rules

**Pomagma's current A rules characterize leastness and uniquely determine
the type constructor A in the concrete observational algebra.** A finite
subset already suffices: `Hstar/ALeastness.lean` proves that every candidate
satisfying those clauses equals the explicit finite implementation and
represents the specified completed pair supremum. This is the algebraic
member of [A's three equivalent characterizations](a-characterizations.md).

The specification is finite and universal Horn: equations, inequalities,
and universally quantified implications from atomic premises to an atomic
conclusion. The characterization theorem concerns A itself; the behavior
of a particular automated inference procedure is a separate matter.

## Exact hypotheses

Write `x ⊑ y` for observational order, `x ⊔ y` for binary join, `⊥` for
bottom, and `⊤` for top. Application associates left. Identity is `I x = x`,
composition is `(r ∘ s) x = r (s x)`, and the composition combinator satisfies
`B r s = r ∘ s`. The Church pair is `⟨r,s⟩ = λf. f r s`, with constructor
`PAIR r s = ⟨r,s⟩`. A pair is **admissible** when `r ∘ s ⊑ I`.
`DIV` is the greatest strict function: a function is strict when it sends
bottom to bottom. A callback is a function supplied with the two pair fields.

For an arbitrary concrete behavior `a`, assume:

```text
a f ⊑ f DIV ⊤                                  for every f
a B ⊑ I
a (λr s. g (f r s)) ⊑ g (a f)                  for every g and f
```

These are the callback bound, the weaker direction of the composition test,
and the argument-position inequality already in `a.theory`. Its binder
`ABIND r s. body` means `a (λr s. body)` when testing the candidate a.
No head-context equation, join equation, composition closure, or projection
equation is needed for this implication.

`le_aConstructor_of_aTheory` proves `a ⊑ aConstructor`, where `aConstructor`
is the verified finite implementation of the specified A. Adding the existing
rule `r ∘ s ⊑ I → ⟨r,s⟩ ⊑ a` gives
`eq_aConstructor_of_aTheory : a = aConstructor` and
`embed_eq_A_of_aTheory : Completion.embed a = Completion.A`.
Here `Completion.embed` embeds a concrete behavior into the completed
observation order, and `Completion.A` is its specified pair supremum.
Thus the conclusion is stronger than leastness among definable bounds alone.

## Dependence of the Horn clauses

`aTheory_bound_of_comp_natural` proves that the composition test (H2)
and product naturality (H3) imply the callback bound (H1). Naturality
makes the candidate a fixed point of the raw product cast. Outside the
product envelope that cast returns TOP, which fails the composition
test. The product rounding theorem now applies.

`ALeastnessExample.composition_clause_independent` uses the pair
`⟨DIV, TOP⟩` for H2, and `inclusion_clause_independent` uses BOT for H4.
The strict enlargement below witnesses independence of H3.

## Why the implication holds

1. The callback bound puts a below `⟨⊤,⊤⟩`, the product envelope.
2. The argument-position inequality is exactly `ProodNatural a`, the existing
   naturality condition for Church products. It makes a a fixed point of
   `rawProod`, the already verified raw product closure defined using the
   intended A.
3. `Polynomial.Cast.le_of_constructor_joins` reduces a bound on that fixed
   point to bounds on finite joins of actual Church pairs below it. This is
   the substantive observational ingredient, proved by finite normal
   approximation and constructor rounding. It does not reconstruct a pair
   from independently chosen projections.
4. Each individual pair `⟨r,s⟩ ⊑ a` obeys
   `r ∘ s = ⟨r,s⟩ B ⊑ a B ⊑ I`, so it is admissible and lies below A.
   Their finite joins lie below A as well.

The argument applies to the concrete `Behavior` domain, whose elements have
finite closed representatives. It does not quantify over arbitrary functions
or application on arbitrary completed elements. The proof uses the previously
established semantics of the intended A; it is a uniqueness theorem for a
separate candidate a, not a new independent proof of A definability.

## An informative failed enlargement

`ALeastnessExamples.lean` checks the finite terms

```text
K x y = x
E x = x ⊥
P f = f E (K ⊔ f ⊥ ⊤)
U = A ⊔ P.
```

The explicit syntax for P is `pTerm`; the syntax
`Term.join Term.aConstructor pTerm` represents U by the proved join law.

They satisfy `U B = I`, `U f ⊑ f DIV ⊤` for every f, and `A < U`, where
`<` means strict observational order. Thus the two core conditions alone
do not imply leastness, even with the strengthened strict-retraction bound.

For the distinguishing calculation, put `Z = K (K I)` and
`c r s = Z ⊔ (r ∘ s)`. Then

```text
(A c) ⊥ ⊤ ⊥ = ⊥
(P c) ⊥ ⊤ ⊥ = ⊤.
```

This callback is already of the form `g (r ∘ s)` with `g h = Z ⊔ h`, so
the current composition-callback equation rejects U. The leastness theorem
also proves `¬ ProodNatural U`. This is not an example satisfying the full
current theory; the semantic uniqueness theorem rules such examples out.

## The equation A PAIR = A

The existing trailing-argument rule says

```text
(a f) x = a (λr s. (f r s) x).
```

Taking `f = PAIR` makes its right callback `λr s. x r s`, which equals x
by extensionality. Therefore `(a PAIR) x = a x` for every x, hence
`a PAIR = a`. `apply_pair_eq_of_head_rule` checks this short implication.
The proposed equation is consequently redundant with the current head rule.
Whether that equation together with the basic bound and composition test
would suffice *without* the argument-position inequality is not proved here.

In the ordered-algebra language the rules are first-order universal Horn
clauses. Expanding their observational meaning on finite term codes gives
`Π⁰₂` atomic comparisons and a general `Π⁰₃` upper bound for the universally
closed Horn presentation. The characterized candidate property also has a
`Π⁰₂` definition through equality with the explicit finite witness. See
[the quantifier calculation](a-characterizations.md#arithmetical-complexity-of-the-presentation)
for definitions and the distinction between a presentation and its meaning.

## Review commands

```sh
lake build Hstar.ALeastness
lake build Hstar.ALeastnessExamples
lake build
lake env leanchecker Hstar.ALeastness
lake env leanchecker Hstar.ALeastnessExamples
lake env leanchecker --fresh Hstar.ALeastness
lake env leanchecker --fresh Hstar.ALeastnessExamples
lake env lean --stdin <<'LEAN'
import Hstar.ALeastness
#print axioms Hstar.Observation.Behavior.le_aConstructor_of_aTheory
#print axioms Hstar.Observation.Behavior.eq_aConstructor_of_aTheory
#print axioms Hstar.Observation.Behavior.embed_eq_A_of_aTheory
#print axioms Hstar.Observation.Behavior.apply_pair_eq_of_head_rule
LEAN
```

The replay tool uses Lean's kernel; it is not an implementation-independent
verifier. Axiom audits of the main leastness/equality theorems and the
counterexample report only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`. The pair-equation consequence uses only `propext` and
`Quot.sound`.

Verification: the full `lake build` (918 jobs), ordinary and fresh replay of
both new modules, and the listed axiom audits passed. Warnings remain errors;
there are no placeholder proofs or added calculus axioms.
