# Conjectures for implementing ABIND

The [generic-pair head semantics](a-reduction.md) uses a beta-first
machine with fresh pair names. Its adequacy and the checked retraction
laws are recorded in the [generic-pair audit](generic-abind-audit.md).
The targets below concern an executable model of Pomagma's reducer and
the exact equations it can publish. See the
[AffineStore design](../../pomagma-private/doc/type_constructor_design.md).

## Scoped steps and readback

Define a small executable machine refining `GenericABind.Exposes` and
`BadForward` with a pending argument stack, scoped pair names, and
temporary rigid names for lambda inspection. For every step that returns
a reusable term, prove `GenericABind.Less` in both directions between the
source and capture-avoiding readback of the result with its continuation.
This is the contract for an equality memo edge.

Readback must keep all surviving pair names in scope. Use
`r (ABIND t u. s X)` with a payload X that mentions t and u, and
`λy. ABIND r s. ABIND t u. y r s t u` with two surviving pairs.
Check that repeated openings of a copied binder are independent and
references to an already-open pair retain their identity. Reuse
`contextual_bind_apply`, `strict_pair_sharing`, and
`converges_rebase_iff`.

## Substitution-stable retraction fast paths

Prove the contextual equality for a syntactically matching spine,
uniformly in the ambient free variables and live pairs:

```text
r (λz₁…zₙ. s X N₁…Nₙ) ≃ X[TOP/z₁…zₙ] ⊔ O₁ ⊔ … ⊔ Oₙ
Oᵢ = SEMI (λzᵢ. Nᵢ[TOP/zⱼ for j ≠ i]) BOT
```

Only the operand's lambda variables are rounded. Use
`forwarding_context_iff` and `semiTest_eq_rawSemi` to connect the
obligations to the structural defect test. Give a computable sufficient
criterion for `r M ≃ TOP` that survives every closing substitution of
the ambient variables. The rigid inspection of `r z` under λ fails that
contract: applying `λz. r z` to `s BOT` yields BOT. For either fast
path, state the hypotheses on the actual matcher input and prove
contextual equality for the returned term.

## Bounded scheduling

For well-scoped configurations, prove soundness of reported head
exposures and forwarding defects against `Exposes` and `BadForward`.
Prove that a finite witness can be found with sufficient fuel and
complexity allowance, including when a sibling join branch diverges.
Exhaustion leaves a suspended configuration. When resuming or reusing a
completed step, preserve scope and continuation and account for the
recorded fuel.

## Section of TOP

Prove `sᵢ TOP ≃ TOP` in the full contextual order with a live pair i, or
give a closing context that separates them. This is the remaining section
shortcut from the indexed word rules. T2.4 proves the upper-bound reading
of that system. Use `local_context_lemma_false` to check that any proposed
proof handles argument-position observations.

## Resolved conjectures

The original IDs are retained for references from Pomagma. The audit has
the full statements, scope, and review commands.

| ID | Resolution |
| --- | --- |
| E1 | [Bounded search and its exact witness](generic-abind-audit.md#e1-and-g8) |
| G0.1, G0.3 | SKJ bridge, rebasing, and contextual precongruence |
| G0.2 | Applicative context lemma for atom-free terms, refuted with live pairs |
| G0.4 | Contextual retraction infimum and forwarding comparison |
| G1–G2 | Conservativity and unused-name discharge |
| G3–G5 | Dominance, exact finite approximation, and adequacy of the structural machine |
| G6 | Contextual Horn clauses and a finite SKJ representative |
| G7 | Unrestricted mismatch and the single-pair head grammar refuted |
| G8 | Exact boxes, failure of box-family coverage, and decidable adaptive coverage |

The original C1–C6 claims are in the [A reduction audit](a-reduction-audit.md).
