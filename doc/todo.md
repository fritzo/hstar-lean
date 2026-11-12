# Remaining proof tasks

Please move proofs / refutations out of this file once resolved.
This file should contain only remaining tasks.

## Generic pair: obligations from the paper

These support Section `sec:generic` of `papers/acombinator/main.tex`.
Checked results are in the [generic-pair audit](generic-abind-audit.md)
and the [reducer contracts](a-reduction-conjectures.md). Statements use
`GenericABind.Less` (written ⊑ν), which quantifies over all closing
contexts, including contexts that mention live names.

**N1 (operational arm of the TFAE).** Prove, downstream of
`Behavior.a_tfae`, that for every behavior a

```text
a = A  ↔  ∀ xs : List Term, applyList a (xs.map denote) ≠ ⊥ ↔ Observes (A xs)
```

where `A xs` is the constant `genericA` applied to the codes of xs, and
xs may be empty. Expected route: `closed_adequacy` for the program
`A xs`, then injectivity of traces (`Completion.embed_le_iff`). Add the
theorem to `scripts/headlines.py`; the paper cites it for (d).

**N2 (exact pairs suffice).** Prove in `Completion` that A is the
supremum of the pairs with `r ∘ s = I`, from `callback_adequacy` and
`callback_exact_approximation`. Consequence to check: (H1)–(H4) still
have the unique solution A when the premise of (H4) is strengthened to
`r ∘ s = I`. The paper states this as Corollary `cor:exact`.

**N3 (pointwise Galois insertion).** For closed m and x (`Expr 0`, names
allowed) and any name index a, prove

```text
Less (r_a m) x  ↔  Less m (s_a x)
Less m (s_a (r_a m))
```

Expected route: the case split of `retractionInfimum`. Use
`contextual_le_bot_of_diverges` for a divergent m, `top_le_of_exposes`
with `contextual_section_top` for the TOP case, and
`contextual_retraction_unit_of_balanced` for balanced inputs. The
backward direction of the first line is `contextual_retraction_lower_bound`.

**N4 (closed-instance lemma, and the open unit law).** `Less.closing_subst`
gives `Less t u → Less (t.subst σ) (u.subst σ)`. Prove or refute the
converse for the nominal calculus: if `Less (t.subst σ) (u.subst σ)` for
every closing σ : Fin n → Expr 0 (names allowed), then `Less t u`. The
target instance is the open unit law

```text
Less (n := 1) (.var 0) (s_a (r_a (.var 0)))       -- I ⊑ν s ∘ r
```

which N3 gives only pointwise. A direct proof of this instance is enough
for the paper. Remark: the applicative context lemma fails with live
names (`local_context_lemma_false`), so the converse cannot go through
applicative contexts alone. If the law fails, give the separating context.

**N5 (characterizing ⊑ν with names).** Long term. Give a bisimulation or
a nominal trace characterization of `Less` on terms with live names that
agrees with the contextual order. Candidates are normal-form bisimulation
with names (Lassen; Lassen and Levy 2008) and environmental bisimulation
(Sumii and Pierce). The statement for atom-free terms is
`closed_context_lemma`.

## Generic pair: reducer obligations from Pomagma

These extend the stable retraction rules of the
[reducer contracts](a-reduction-conjectures.md) for the AffineStore design
in `../pomagma-private/doc/type_constructor_design.md`. Throughout, r is
the retraction of a live pair (r, s), terms may contain other live names,
and ≃ is `Less` in both directions after every closing substitution of
the ambient de Bruijn variables, as in `Rewrite.close`.

**N6 (bound head).** Prove or refute `contextual_retract_boundHead`: for
every ambient depth, every 1 ≤ i ≤ n, and all argument programs,

```text
r (λz₁…zₙ. zᵢ N₁…N_k) ≃ TOP
```

Extend `matchRetraction` to return TOP on this literal spine. Heads bound
outside the operand stay neutral. Pomagma's `app_semi` already uses this
rejection for SEMI.

**N7 (inspection of open operands).** Let M have free ambient variables.
Run nominal inspection of M with an empty stack and the lambda variables
of M rigid, suspending at every spine headed by an ambient variable.
Prove or refute that its results are stable under closing substitution:

```text
some alternative is rejected            ⇒  r M ≃ TOP
every alternative exposes λz₁…zₙ. s Xⱼ Nⱼ₁…Nⱼₙ, and none suspends
                                        ⇒  r M ≃ ⊔ⱼ (Xⱼ[TOP/z₁…zₙ] ⊔ Oⱼ₁ ⊔ … ⊔ Oⱼₙ)
```

For M without ambient variables this is `retractionInfimum`. Expected
route: a run that never inspects an ambient head commutes with
substitution for the ambient variables, which gives every closed
instance; then N4, or a direct argument if N4 fails.

**N8 (rigid variables as fresh sections).** Generalize
`fresh_section_test_iff` from the forwarding test to the whole
inspection. Let (t₁, u₁), …, (tₙ, uₙ) be fresh pairs and
`B′ = B[uᵢ BOT/zᵢ]`. Write `B′ ⇒ P` when the reusable steps of
`ReducerState.reduce` rewrite B′ to P. Prove or refute:

```text
B′ ⇒ s X N₁…Nₙ    ⇒  r (λz₁…zₙ. B) ≃ ABIND t₁ u₁ … tₙ uₙ. (X ⊔ t₁ N₁ ⊔ … ⊔ tₙ Nₙ)
B′ ⇒ TOP, or a spine headed by some uᵢ, by another live section,
     or by s with other than n + 1 arguments
                  ⇒  r (λz₁…zₙ. B) ≃ TOP
```

In the first line the binder distributes over the join, and the
greatest-section discharge sends each `uⱼ BOT` whose tⱼ is unused to
TOP. This should give `X[TOP/z₁…zₙ]` and the obligations Oᵢ. If N8
holds, inspection needs no rigid mode, and its intermediate steps are
contextual equations on terms with the fresh names. A refutation should
give a body B whose behavior at `uᵢ BOT` differs from its behavior at a
rigid zᵢ.

## Types and polymorphism

**T3.4 (general typed output coverage).** Prove or refute
`Hereditary.TypedOutputCover τ` beyond the Church instance. Preserve a
shared finite typed witness through the whole observation context.
See [hereditary casts](hereditary-casts.md).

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
