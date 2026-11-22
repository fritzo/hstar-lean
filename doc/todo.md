# Remaining proof tasks

Please move proofs / refutations out of this file once resolved.
This file should contain only remaining tasks.
Never change these directions.

## Generic pair obligations from the paper

These support Section `sec:generic` of `papers/acombinator/main.tex`.
Checked results are in the [generic-pair audit](generic-abind-audit.md)
and the [reducer contracts](a-reduction-conjectures.md). Statements use
`GenericABind.Less` (written ⊑ν), which quantifies over all closing
contexts, including contexts that mention live names.

**N4 (open unit law).** Prove or refute the open contextual comparison

```text
Less (n := 1) (.var 0) (s_a (r_a (.var 0)))       -- I ⊑ν s ∘ r
```

The next obligation is a first-use decomposition of a successful run
with the marker interpreted as identity. Locate an inspecting operand
with a nonempty marker stack, and replay the enclosing continuation
after removing that one marked call. Preserve the source observation
with strictly fewer forced marked calls and retain the shared assignment
through the enclosing inspected operand. If the law fails, give the
separating context. See the [marked-call lemmas](generic-abind-audit.md#scoped-readback-of-a-marked-call).

An equivalent target, `contextual_open_unit_iff_finite_observers`, asks
for a new admissible pair for every finite Böhm observer that succeeds
on `r, s, I`. The observer must succeed on `r', s', s' ∘ r'`, with both
fields and the composition using the same new pair.

## Generic pair reducer obligations from Pomagma

**N7 (recursive scoped matching readback).** A finite join of inspected
responses is insufficient in general, even with no ambient head or local
pair openings. An exact recursive readback would need to retain the
unbounded alternatives and their scopes. See
[open inspection](a-reduction-conjectures.md#inspection-of-open-operands-n7).

## Reduction laws for Pomagma

Exact statements, proof routes, and scope boundaries are in
[reduction laws](reduction-laws.md).

**RL1 (recursion).** Prove seeded Kleene stabilization, the static-argument
equation for `fixed`, the V instance, and finite-observation completeness of
unfolding.

**RL2 (closed convergence).** Prove that closed head search, with `TOP`
substituted for exposed binders, decides convergence of closed terms.

**RL3 (three-pair squeeze).** Prove `A f = f DIV TOP` when the instances at
`(I,I)`, `(DIV,BOT)`, and `(BOT,TOP)` attain that bound, including the scoped
form with ambient variables and live names.

**RL4 (closed retraction operands).** Prove `r M = DIV M` for closed
name-free `M`, and its scoped extension to operands whose variables are bound
outside the pair's binder.

## Types and polymorphism

**T3.4 (multi-atom prenex closure and typed output coverage).** Prove
closure and typed output coverage for prenex casts with multiple atoms.
For each finite Böhm source, seek one admissible assignment that attains
the cast and whose retractions reject the other atoms' sections. For
coverage, obtain one finite typed witness for the whole observation
context. See [prenex binding](hereditary-casts.md#prenex-binding).

**T4.1 (mixed composition).** Give structural criteria or counterexamples
for composing arrow and polynomial codes and for composing recursive μ
codes. Use `IsClosure.comp_isClosure_iff_preserves_fixed` to reduce the
closure condition to preservation of the inner cast's fixed points.

**T4.2 (typing soundness).** Specify a cast-inserting term translation for
System F through V, and prove
`Γ ⊢ a : A ⇒ ⟦A⟧ ⟦a⟧ = ⟦a⟧`, including its environment and substitution
contracts.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior p in the concrete contextual quotient satisfying

```text
p p = p
∀ x, p x ∘ p x = p x
∀ x, x ∘ x = x → p x = x.
```

## Search soundness premises

See the [search soundness audit](search-soundness.md) for the checked
contracts and their connection to Pomagma's lambda-join search design.

**S2.2 (Pomagma annotation correspondence).** Emit or infer binding,
observer, and scoped-occurrence certificates for the actual Sudoku
program encoding. Prove that erasure and certified paths correspond to
the reducer terms. Reuse the checked ten-argument peer shape and
nested continuation certificates.

**S3 (refutation by closed head regions).** Relate head transitions on
closed `LambdaKappa` search terms to the atom-free fragment of
`GenericABind.Exposes`, using `extended_adequacy` and
`LambdaKappa.denote_compile` for the convergence bridge. Prove that a
region closed under all head successors, including all join alternatives,
certifies divergence if it contains no successful head. Prove backward
propagation when all alternatives are refuted.

**S4 (structural characterization beyond Church pairs).** Characterize
`UniversallyAdditive` pairs structurally through conjunctions of
distinguishing observations across copies. Seek a necessary and
sufficient condition relating mixed-choice tests to uniform killability.
The checked starting points are `not_universallyAdditive_iff` and
`pair_universallyAdditive_iff`.
