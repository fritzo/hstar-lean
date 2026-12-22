# Remaining proof tasks

Please move proofs / refutations out of this file once resolved.
This file should contain only remaining tasks.
Never change these directions.

## Genericity of A

See [genericity of A](a-genericity.md) for checked results.

* Find an infinite-range SKJ closure satisfying the
  [reverse well-quasi-order criterion](finite-closures.md#sampling-with-a-reverse-well-quasi-order),
  or show why definability precludes it.
* Find a sufficient condition for closure transfer covering infinite
  sampled images without attainment. It must exclude the duplicated
  pair counterexample in `Hstar.Counterexamples.AClosureTransfer`.
* Compare the generic point in the sobrification of the admissible
  pair space with the operational semantics of one live pair.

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

## Affine data

Prioritize an intrinsic characterization by application and observation
(A1), and a maximality theorem for peak size under eager reduction and
sharing (A9). See [open questions](data-as-affine-terms.md#open-questions)
for the proposed copier extraction, separation and canonical forms
(A2–A3), and the classification of programs on Scott data (A4–A8).

## Eager affine reduction

Prove totality for general affinity-preserving eager construction,
upper bounds under capped copying, and well-founded progress for
zero-charge fueled steps. Relate binary step plans and certificates to
canonical flat joins and recursive rebuilding. See the checked contracts
and counterexamples in [Eager affine reduction](eager-affine.md).

## Countable contextual diffusion

**Term-clock gap.** At criticality (`4 * G.app * G.leafWeight = 1`),
`GrammarWeights.critical_perTerm_contextualGap_eq_zero` in
[TermClockConductance.lean](../Hstar/Diffusion/TermClockConductance.lean)
proves `GrammarWeights.contextualGap .perTerm = 0` (via uniform collapse of
singleton normalized term-clock exit conductance on high-complexity classes,
in sharp contrast to `GrammarWeights.perLeaf_gap_lower`). It remains open
whether `GrammarWeights.contextualGap .perTerm` is positive or zero in the
strictly subcritical regime `4 * G.app * G.leafWeight < 1`.
[Countable clock bounds](product-search.md#shared-context-conductance-and-mean-leaf-count) ·
[Fiber entropy and mixing conjectures](fiber-entropy-conjectures.md)

**Fiber entropy and criticality gaps.** Theorems A and B (`FiberEntropy.lean`)
and the main constructions for Conjectures C1--C4 (`LevinCoding.lean`,
`TermClockConductance.lean`, `QuotientZeta.lean`, `NonBacktracking.lean`,
`NonBacktrackingRefresh.lean`) are formalized in
[fiber-entropy-conjectures.md](fiber-entropy-conjectures.md). Remaining open
questions: exact minimal-leafCount multiplicity growth and uniform upper bounds
on $R(c)$ (C1); subcritical term-clock gap ($4a\ell < 1$) and general
minimal-term sensitivity floor (C2); boundary divergence and computability of
$\beta_c^{\mathcal{H}^*}$ (C3); and conditions for global spectral-gap or
mixing-time improvement on irregular weighted quotients, including the
effect of hubs, dangling trees and residual reversals on eigenmodes (C4).

## Separate open questions

- **Original generated candidates:** Equality of `Term.generatedPairs` or
  `Term.extendedPairs` with `A` remains open (both are proved below `A`).
- **Semantic extensions:** Comparison with a specified Scott/D∞ model and
  equality of `A` with the dissertation's `Simple` construction remain open.
  The [completed SKJ laws](completed-observations.md#application-and-completed-pairs)
  now hold for arbitrary completed elements.
