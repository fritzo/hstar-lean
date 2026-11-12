# Remaining proof tasks

Please move proofs / refutations out of this file once complete.
This file should contain only remaining tasks.

## Operational semantics of A in Pomagma

Start with scoped step readback, substitution-stable retraction rules, and
bounded scheduling. The [ABIND conjectures](a-reduction-conjectures.md)
state these contracts and the live section-of-TOP question. The
[operational task audit](operational-task-audit.md) tracks the type-specific
results below.

**T1.3 (generic repaired candidate).** Extend `Cast.repairTerm_spec`
from finite Böhm trees to head normal forms with arbitrary program
payloads. Give an explicit finite syntactic repair satisfying

```text
Tσ x = candσ x ⊔ SEMI (Eσ x) BOT.
```

Here `Tσ` is the raw polynomial cast and `Eσ` is its erasure.

**Raw closure criteria.** Find sufficient conditions on a generator g
for `IsClosure (A g)` beyond the checked polynomial and hereditary
families. Use `a_badGenerator_not_closure` to test proposed conditions.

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
