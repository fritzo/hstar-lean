# Remaining proof tasks

Please move proofs / refutations out of this file once resolved.
This file should contain only remaining tasks.
Never change these directions.

## Extensional quotation and comparison

See the [sequent programme](quotation-sequents.md) for the target
language, candidate laws and cost criteria.

- **Q4. Partial quotation.** Find local guards ensuring that a comparison
  at a partial table respects all known E-class merges. Determine which
  [quotation rules](quotation-sequents.md#what-the-laws-determine)
  can be implemented using only unary handles and existing lookups.
- **Q5. Comparison fusion.** Identify [elimination laws](quotation-sequents.md#fusion-candidates-for-qless)
  that remain valid under open reduction and shared substitutions.
  Establish the verdict hypotheses by syntactic or type rules.
- **Q7. Independence.** Does order reflection plus the saturated
  application bound force the evaluation bound in
  [`QuotationLaws`](../Hstar/Oracle/QuotationCharacterization.lean)?
  Seek a countermodel or derive the missing clause without assuming
  that a candidate already contains a correct spelling.

## Implicit observability

Follow the [research programme](implicit-observability.md#research-programme)
for proof sketches and references.

- **O1. Diagonal argument.** Rule out a hyperarithmetical universal
  positive test for a language deciding every hyperarithmetical set.
- **O2. Implicit definition.** Characterize hyperarithmetical sets by
  agreement of arithmetical solutions on one component. Instantiate
  this with closed comparison tables and total Boolean programs.
- **O3. Support.** For each total Boolean program find a hyperarithmetical
  subtable preserving its exact denotation simultaneously on all inputs.
- **O4. Boundedness.** Bound the stages needed by one total experiment
  by a single computable ordinal.
- **O5. Minimality.** Isolate comparison laws forcing uniform induction
  over computable trees and hence coanalytic hardness.
- **O6. Learning.** Characterize the power of explicit learning protocols
  and derive sound finite inference and reduction rules.

## A simpler recursive definition of A

**AS3 (field test by projection).** `ASimpleIdentity.term_eq_A` proves the
identity-seeded definition in [a-simple.md](a-simple.md). Prove or refute
the `simple` variant, which checks a field by `r' (snd (r (u (s' BOT))))`
instead of passing `K r'` as the selector.

**AS4 (TOP in the decoder).** The decoder `r (u TOP) K` rejects a head
with a narrower selector by placing TOP in its selector slot. Prove that
this TOP is necessary, for example by refuting the variant with `BOT` (or
with a fresh marker) in its place, or find a smaller term without it.

**AS6 (deriving soundness from Horn rules).** The soundness half
`Afp ⊑ A` uses only the pair projections, the head rule, strictness, and
fixed-point induction. Check that the `a.theory` Horn rules derive it from
the widening law and the `⟨I, I⟩` instance.

## Generic pair reducer obligations

**N7 (recursive scoped matching readback).** A finite join of inspected
responses is insufficient in general (`Counterexamples/GenericABindInspectionLimit.lean`),
even with no ambient head or local pair openings. Characterize an exact
recursive readback retaining unbounded alternatives and their scopes.

## Types and polymorphism

**T4.1 (mixed composition).** Give structural criteria or counterexamples
for composing arrow and polynomial codes and for composing recursive μ
codes. `IsClosure.comp_isClosure_iff_finite` reduces the remaining checks
to finite Böhm trees; for inner casts with exact readback,
`CodeReadback.comp_isClosure_iff_typed` reduces them to closed typed terms.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior `p` in the concrete contextual quotient satisfying
`p p = p`, `∀ x, p x ∘ p x = p x`, and `∀ x, x ∘ x = x → p x = x`.

## Search soundness premises

See [search-soundness.md](search-soundness.md) for the checked contracts.

**S2.2 (annotation correspondence).** Emit or infer binding, observer, and
scoped-occurrence certificates for concrete search encodings and prove that
erasure and certified paths correspond to the reducer terms.

**S4 (structural characterization beyond Church pairs).** Characterize
`UniversallyAdditive` pairs structurally through conjunctions of
distinguishing observations across copies (`not_universallyAdditive_iff`,
`pair_universallyAdditive_iff`).

## Eager affine reduction

Prove totality for general affinity-preserving eager construction,
upper bounds under capped copying, and well-founded progress for
zero-charge fueled steps. Relate binary step plans and certificates to
canonical flat joins and recursive rebuilding. See the checked contracts
and counterexamples in [Eager affine reduction](eager-affine.md).

## Countable contextual diffusion

**Term-clock gap.** Determine whether `GrammarWeights.contextualGap`
with `MutationClock.perTerm` is zero for the contextual quotient of the
probabilistic context-free grammar throughout its normalizable range.
A sequence of rare classes with vanishing exit conductance per unit
stationary mass would suffice for a zero-gap result. The checked weak
Poincaré inequality uses a size cutoff, and the clock comparison gives
a uniform positive bound when each leaf rings at rate one.
[Countable clock bounds](product-search.md#shared-context-conductance-and-mean-leaf-count)

## Separate open questions

- **Original generated candidates:** Equality of `Term.generatedPairs` or
  `Term.extendedPairs` with `A` remains open (both are proved below `A`).
- **Semantic extensions:** SKJ laws on arbitrary completed elements,
  comparison with a specified Scott/D∞ model, and equality of `A` with the
  dissertation's `Simple` construction remain separate questions.
