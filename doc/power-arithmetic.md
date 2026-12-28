# Induction by naming numerical predicates

The finite proof calculus `Hstar.Power.Inc` interprets full second-order
arithmetic (Z₂) in the presentation defined in [PowerArithmetic](../Hstar/Oracle/PowerArithmetic.lean).
Its key operation turns a predicate with one distinguished number variable
into a set term. The same operation yields induction for formulas and least
fixed points for positive definitions at every finite stage. This is a
two-sorted extension of the predicate-order approach. The earlier
[relational calculus](proof-discovery-and-strength.md) has no such set sort.

## What buys the strength?

Write `p ≤ q` for a derivation of inclusion between predicates in a shared
context. The context can contain numbers and sets of numbers. Universal
quantification is right adjoint to weakening in either sort. For a formula
`p(n)` with parameters, `name p` binds the number variable. The two
membership rules in [PowerOrder](../Hstar/Oracle/PowerOrder.lean) say

```text
n ∈ name p ≤ p(n)              p(n) ≤ n ∈ name p.
```

The crucial interaction is that a set quantifier can be specialized at a
name. In particular, `Inc.comprehend` takes the name as a witness and
derives the ordinary existential statement “there exists a set X such
that for every n, n belongs to X exactly when p(n).” The fresh X does
not occur in p. The renaming and substitution lemma `at_under` checks
this under the number binder. Applying the single set induction law to
the same name gives formula induction (`numerical`).

With arithmetical membership rules, p may have free set parameters and
quantify over numbers. With full rules, p may also quantify over all sets,
including the very set it defines. The latter is impredicative comprehension.
The source calculus `Hilbert` uses classical logic, arithmetic equations,
and an explicit parameter for additional axioms. Both translations recurse
on finite source derivations. Neither requires a test of semantic truth.

| Source presentation | Checked translation | Target |
| --- | --- | --- |
| Peano arithmetic (PA), number formulas at stage zero | `interpretStage` at zero | Full inclusion calculus |
| Arithmetical comprehension with set induction (ACA₀) | `interpretACA` | Arithmetical inclusion calculus |
| n levels of positive inductive definitions (IDₙ) | `interpretStage` for arbitrary natural n | Full inclusion calculus |
| Full comprehension with set induction (Z₂) | `interpretZ2` | Full inclusion calculus |

These are lower bounds. The shared expression grammar includes names,
and the arithmetical scope restricts membership reduction. No elimination
of all names from arithmetical proofs or strict separation of these systems
is claimed.

## One intersection for every stage

For an operator F taking a set of numbers to a set of numbers, form

```text
least F = {n | ∀ X, (F(X) ⊆ X) → n ∈ X}.
```

Every pre-fixed point contains this intersection (`leastInduct`).
If F is monotone, applying F to the intersection gives another lower
bound on all pre-fixed points, proving closure (`leastClosed`).
[PowerMeet](../Hstar/Oracle/PowerMeet.lean) derives both inclusions in
the calculus. [PowerPositive](../Hstar/Oracle/PowerPositive.lean) builds
the monotonicity proof from a positive body, including disjunction and
existential quantification.

In [PowerTower](../Hstar/Oracle/PowerTower.lean), `Body n` admits arbitrary
`Level n` tests, so earlier fixed points may occur negatively. The new
recursive predicate occurs only positively. `compileClosure` and
`compileLeast` derive the two stage axioms. The comparison predicate in
leastness may use the entire current language. `unfoldBody` substitutes it
through nested binders. Stage predicates abbreviate the displayed set
terms. The result concerns this stratified presentation with positive
bodies in normal form.

## Semantic boundary

`Inc.sound` interprets sets as all subsets of the natural numbers in Lean.
With parameters fixed, `Inc.section_le` gives a Scott inequality between
the corresponding numerical classifiers in `Completion`.
[PowerBridge](../Hstar/Oracle/PowerBridge.lean) proves that universal
quantification has the meet property against numerical sections
(`section_le_all_iff`) and that the classifier of the intersection equals
the earlier `PosInd.lfpClass` (`least_section`).

The set quantifier still ranges over subsets externally. No enumeration of
all subsets, internal combinator for set quantification, or compilation to
untyped forward rules follows from this interpretation. A useful next test
is whether the naming and specialization laws admit a small representation
with explicit substitution and shared contexts.

## Verification

```sh
lake build Hstar.Oracle.PowerTower Hstar.Oracle.PowerBridge
lake env leanchecker Hstar.Oracle.PowerTower
lake env leanchecker Hstar.Oracle.PowerBridge
lake test
```
