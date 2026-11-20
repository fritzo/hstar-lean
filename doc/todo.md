# Remaining proof tasks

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

**N5 (characterizing ⊑ν with names).** Long term. Give a bisimulation or
a nominal trace characterization of `Less` on terms with live names that
agrees with the contextual order. Candidates include normal-form
bisimulation with names (Lassen, Lassen and Levy 2008) and environmental
bisimulation (Sumii and Pierce).

## Generic pair reducer obligations from Pomagma

**N7 (scoped matching readback).** Extract a complete scoped readback
from general nominal inspection of open operands whose alternatives match
the section and never suspend at an ambient head. Preserve the pair scopes
introduced during inspection, and prove contextual equality of the
readback and the retraction. See the [open inspection contracts](a-reduction-conjectures.md#inspection-of-open-operands-n7).

**N8 (rigid variables as fresh sections).** Substitute `uᵢ BOT` for `zᵢ`
in `B`, with fresh pairs `(tᵢ, uᵢ)`. If the reducer returns
`s X N₁…Nₙ`, prove or refute that `r (λz₁…zₙ. B)` equals
`ABIND t₁ u₁ … tₙ uₙ. (X ⊔ t₁ N₁ ⊔ … ⊔ tₙ Nₙ)` contextually.
For arity rejection, formulate and prove or refute a test that counts the
lambdas exposed during reduction as well as the initially replaced
binders. See the [fresh-section contracts](a-reduction-conjectures.md#fresh-sections-and-residual-lambdas-n8).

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
