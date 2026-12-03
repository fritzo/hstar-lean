# A uniquely characterized by the current algebraic rules

**Pomagma's current A rules characterize leastness and uniquely determine
the type constructor A in the concrete observational algebra.** A finite
subset already suffices: `Hstar/A/Leastness.lean` proves that every candidate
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

The three clauses in `Behavior.ASpec` all appear in `a.theory`. Its
binder `ABIND r s. body` means `a (λr s. body)` for candidate a.

```text
a B ⊑ I                                        (Comp)
a (λr s. g (f r s)) ⊑ g (a f)                  (Nat), for every g and f
r ∘ s ⊑ I  ⇒  ⟨r,s⟩ ⊑ a                       (Pair), for every r and s
```

`le_aConstructor_of_comp_natural` proves `a ⊑ aConstructor` from
(Comp) and (Nat). Pair inclusion gives the reverse bound, so
`eq_aConstructor_of_aSpec` identifies a with the finite implementation.
`Behavior.a_tfae` also identifies `Completion.embed a` with
`Completion.A`, the specified pair supremum in the completed order.

## Derived callback bound and independence

`aTheory_bound_of_comp_natural` proves `a f ⊑ f DIV ⊤` from (Comp) and
(Nat). The head rule bounds `A f` by `f DIV ⊤` because every admissible
retraction is strict.

`ALeastnessExample.composition_clause_independent` uses `⟨DIV, TOP⟩` for
(Comp), and `inclusion_clause_independent` uses BOT for (Pair). The strict
enlargement below witnesses independence of (Nat) in
`naturality_clause_independent`.

## Why the implication holds

1. The argument-position inequality is `ProodNatural a`. It makes a a
   fixed point of `rawProod`, the raw product closure defined using the
   intended A.
2. The raw product closure sends anything outside the product envelope
   `⟨⊤,⊤⟩` to TOP. The composition test excludes TOP, so a lies below the
   product envelope.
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

`Counterexamples/ALeastnessEnlargement.lean` checks the finite terms

```text
K x y = x
E x = x ⊥
P f = f E (K ⊔ f ⊥ ⊤)
U = A ⊔ P.
```

The explicit syntax for P is `pTerm`; the syntax
`Term.join Term.aConstructor pTerm` represents U by the proved join law.

They satisfy `U B = I`, `U f ⊑ f DIV ⊤` for every f, and `A < U`, where
`<` means strict observational order. Thus the composition test and callback bound alone do not imply leastness.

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

## Independence of the fixed-point specification

`Behavior.ASpecFix` replaces the pair-inclusion clause by the clause
`F a ⊑ a` with no hypothesis, where `F a = ⟨I, I⟩ ⊔ a (widen a)` and
`A = Y F`. `Counterexamples/AFixIndependence.lean` checks that each of
Comp, Nat and Fix is independent of the other two.

- `fix_clause_independent`: bottom satisfies Comp and Nat and fails Fix,
  since `F ⊥ = ⟨I, I⟩`.
- `fix_comp_independent`: `⟨DIV, TOP⟩` satisfies Nat and Fix and fails
  Comp. Its widened retraction `λu. DIV (u TOP) K ⊔ ⟨DIV, TOP⟩ (...)` is
  strict, so the widened pair stays below `⟨DIV, TOP⟩`.
- `fix_nat_independent`: `A ⊔ q` with `q f = f ⊥ ⊥ z` and `z x = x TOP`
  satisfies Comp and Fix and fails Nat. Widening with `A ⊔ q` adds to the
  retraction only `λu. r (u ⊥) (K ⊥) z`, whose composite with the widened
  section is bottom, so every widened pair is admissible and lies below A;
  `q (widen (A ⊔ q))` is bottom. The callback `λr s. K I (⊥ r s)` gives
  `q` the value z, which is not below `K I (a ⊥) = I`.

The third case does not use the enlargement `A ⊔ P` of the previous
section; whether that enlargement satisfies Fix is not checked.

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
lake build Hstar.A.Leastness
lake build Hstar.Counterexamples.ALeastnessEnlargement
lake build Hstar.Counterexamples.AFixIndependence
lake build
lake env leanchecker Hstar.A.Leastness
lake env leanchecker Hstar.Counterexamples.ALeastnessEnlargement
lake env leanchecker --fresh Hstar.A.Leastness
lake env leanchecker --fresh Hstar.Counterexamples.ALeastnessEnlargement
lake env lean --stdin <<'LEAN'
import Hstar.A.Leastness
#print axioms Hstar.Observation.Behavior.le_aConstructor_of_comp_natural
#print axioms Hstar.Observation.Behavior.eq_aConstructor_of_aSpec
#print axioms Hstar.Observation.Behavior.a_tfae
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
