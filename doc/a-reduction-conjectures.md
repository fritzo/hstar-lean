# Checked reducer contracts for ABIND

These results answer the Lean proof obligations for scoped ABIND reduction
in the [AffineStore design](../../pomagma-private/doc/type_constructor_design.md).
They use the [generic-pair head semantics](a-reduction.md) and its
[contextual adequacy](generic-abind-audit.md).

## Scoped steps and readback

`ReducerState.step` and `ReducerState.reduce` return a `ReducerStep` whose
`forward` and `backward` fields prove `GenericABind.Less` between the
source and result readbacks. The machine carries pending arguments and
typed lambda and pair frames. It takes beta before entering a lambda with
an argument. De Bruijn variables remain substitutable in reusable terms.
Opening a pair frame shifts the pending stack before placing it inside
the binder. `contextual_bind_stack` extends `contextual_bind_apply` to the
full continuation.

`contextual_retract_bind` floats an operand binder through a live
retraction. Its proof uses the join preservation of realized retractions.
`scopedPayloadExample_cancels` checks that reducing
`r (ABIND t u. s (t u))` returns `ABIND t u. t u`.
`nestedPairHead_readback` checks the full readback of
`λy. ABIND r s. ABIND t u. y r s t u`.
`scopedReducer_pair_sharing` executes beta in two examples and checks
that copying the unopened binder opens independent pairs, while copying
references inside an already-open scope shares its pair.

`ReducerState.inspect` starts nominal inspection from the whole readback.
The reusable steps cover beta, application decomposition, opening scoped
frames, and the checked literal retraction rules. Nominal inspection also
handles primitive combinators, choices, and computations needed to
discover a head. A single join branch or a mismatch obtained using a
temporary rigid name is a head witness.

## Substitution-stable retraction fast paths

`contextual_retract_sectionSpine` proves both contextual inequalities for

```text
r (λz₁…zₙ. s X N₁…Nₙ) ≃ X[TOP/z₁…zₙ] ⊔ O₁ ⊔ … ⊔ Oₙ
Oᵢ = SEMI (λzᵢ. Nᵢ[TOP/zⱼ for j ≠ i]) BOT
```

The syntax and theorem are indexed by arbitrary ambient de Bruijn depth.
Only the operand's lambda variables are rounded. For a closed ambient
instance, `forwardObligation_closed` connects the emitted SEMI expression
to `semiTest`. `forwarding_context_iff` and `semiTest_contextual_cases`
give its exact finite defect interpretation. The lower inequality uses
safe field selectors that can all be added to the one exact retraction
used throughout a closing observation.

`matchRetraction` checks the actual input spine. Literal TOP yields TOP.
A literal section with another live name or with a number of arguments
different from the number of lambdas plus one also yields TOP. These
criteria use `contextual_retract_topSpine` and
`contextual_retract_literalMismatch`, uniformly in the ambient variables
and the argument programs. `Rewrite.close` gives the returned equality
after any closing substitution. Heads that are variables remain neutral in the
matcher. `lambda_mismatch_contextual_rewrite_unsound` separates the
unrestricted rewrite using the application of `λz. r z` to `s BOT`.

## Bounded scheduling

`searchExposures` and `searchDefects` return typed witnesses of
`Exposes` and `BadForward`. `Exposes.search_complete` and
`BadForward.search_complete` give bounds above which each finite witness
is returned, including its final name supply. Each branch has a depth
allowance and each configuration has a syntax-size allowance.
`search_diverging_sibling` checks a join whose BOT branch diverges and
whose TOP branch witnesses both a head exposure and a forwarding defect.

`HeadSearch.resume` retains the original scoped term and pending
continuation and increases the recorded allowances.
`HeadSearch.resume_complete` and
`HeadSearch.resume_forwarding_complete` give eventual discovery after a
retry. The executable model restarts bounded search from the retained
configuration. Its depth and size limits are distinct from a shared
step-count limit across the entire search. `HeadSearch.attempt` records
suspension or returns a witness. A `HeadSearch.Memo` retains
the successful attempt's bounds and the witness for that exact
configuration. `HeadSearch.Memo.reuse` charges those recorded bounds. An empty bounded result leaves the query available for
a later attempt.

## Section of TOP

`contextual_section_top` proves `sᵢ TOP ≃ TOP` in arbitrary closing
contexts with a live pair. Its simulation transfers successful
derivations from TOP to its section. If a retraction recognizes that
section as a matching head, the payload is TOP, so the run can continue.
The simulation includes argument-position and forwarding observations.

```sh
lake build
lake env leanchecker --fresh Hstar.GenericABindReducer
lake env leanchecker --fresh Hstar.GenericABindSectionTop
lake build Headlines
```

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
