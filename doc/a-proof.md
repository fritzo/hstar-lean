# Completed proof of SKJ-definability of A

This guide records the certificate-based implementation present at
`a96feb6`. Use that revision for its file paths and reproduction commands.
The current witness is described in the [A review guide](a-review.md).

Current status, 2026-10-30: **A, DIV, SEMI, and the four raw algebraic casts are proved.** The main A
proof is commit `f88067c`. The explicit witness is `Term.aConstructor`;
`Observation.Completion.aConstructor_eq_A` proves its equality with A, and
`a_definable` closes the original target. See the [review guide](a-review.md)
for exact statements, dependencies, checks, and semantic scope.

## Objective and conventions

```text
Completion.embed ⟦aConstructor⟧ = Completion.A,
A = ⨆ { ⟨r,s⟩ | r ∘ s ≤ I }.
```

Pairs are retraction first. No equality `r ∘ s = I` or condition on `s ∘ r`
is imposed. The witness expands to finite syntax with only S, K, J, and
application. Corrected V and P follow the private Pomagma theory.

## Completed proof chain

| Step | Result and main module |
| --- | --- |
| Concrete semantics | H* context lemma, extensionality, finite SKJ representatives: `Solvability`, `Constants` |
| Operational suprema | Fixed-point unfolding and union completion: `LeastFixedPoint`, `ObservationCompletion` |
| Independent waypoints | Corrected V, DIV, and SEMI: `DefinableClosure`, `Div`, `Semi` |
| Finite approximation | Successful contexts have finite normal component witnesses: `BohmCover`, `PairApproximation` |
| Mask density | Sufficient rank retains a whole pair observation with one shared mask: `MaskDensity` |
| Computed masked composites | Arbitrary-rank normalization with certificates: `AdaptiveMasks`, `AdaptivePairNormal` |
| Effective exact family | Boolean-accepted finite SKJ pairs have supremum A: `AdaptiveDensity` |
| Sound, covering certificate checker | Finite input encodes closed r,s, a projection chain, and a normalization proof: `CheckedPair` |
| Concrete finite implementation | All-input parser, normalizer, weight and comparison execution: `CheckedPairTreeProgram`, `NormalizationExecutionTreeProgram`, `EtaCompareTreeProgram`, `CheckedDescriptorTreeProgram` |
| Finite interpretation and enumeration | Direct Scott-quoted de Bruijn/kappa interpreter and coherent quote enumeration: `QuotedProgramEvaluation`, `QuotedPairDescriptor`, `QuotedTreeEnumeration` |
| Main theorem | Explicit finite term and exact completed denotation: `ADefinable` |

Runtime enumerates finite certificates instead of implementing the adaptive
synthesis algorithm. Validation plus normalization and finite identity
comparison ensure soundness. Adaptive synthesis supplies the certificates
needed for coverage. Every raw input has a checked finite execution,
including rejection of malformed data. No assumption that a host function
has a finite SKJ realizer remains.

The compiler uses verified K/B/C/S bracket abstraction, with B and C derived
in SKJ. The interpreter consumes de Bruijn/kappa programs directly, indexes
environments with Scott numerals, and returns compact pair descriptors.
Executable normalization data retain projection operands; lazy substitution
stores binder lifts and shifts replacements at variable lookup. See the
[implementation guide](quoted-enumerator.md).

## Earlier approaches and independent results

The original `Term.generatedPairs` and `Term.extendedPairs` are finite
sound candidates. Their equality with A is still open, and is not needed
by the completed proof. Callback reconstruction was reduced to
`ResidualRetractionStep`; separate reconstruction cases and join
obstructions remain documented in [callback reconstruction](callback-reconstruction.md)
and [pair decomposition](pair-decomposition.md).

SEMI was proved independently at `b6733c1`. It has range and fixed points
exactly BOT, I, and TOP, and also gives the maximal evaluation-at-I section.
See [SEMI separation](semi-separation.md) and its
[review checkpoint](review-checkpoint.md). Earlier development is summarized
in [the archived history](proof-history.md).

## Completed concrete type closures

Raw BOOOL, MAAYBE, SUUM, and PROOD are extensive, idempotent, and preserve
binary joins. Their outer V wrappers are redundant. `Boool.lean` gives the
Boolean range proof; `AlgebraicTypes.lean` specializes the shared polynomial
rounding/naturality theorem to the three payload-bearing casts. Exact
statements, proof dependencies, and review commands are in
[the concrete type proof notes](polymorphic-types.md).

## Separate future questions

- Identify the observation completion with a specified Scott/D∞ model,
  and study application on arbitrary completed elements.
- Compare `aConstructor` with the dissertation's `Simple` and the original
  generated-family candidates.
- Optimize or minimize the finite witness, and measure execution cost.

These do not remain premises of `a_definable`. The proof is in the concrete
H* observation quotient and its union completion, as specified by the
repository's original `Completion.ADefinable` target.
