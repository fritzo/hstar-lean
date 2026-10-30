# Proof of SKJ-definability of A

Current status, 2026-10-30: **A, DIV, SEMI, and raw BOOOL are proved.** The main A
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

## Current concrete type obligation

Raw BOOOL is a closure, with exactly BOT, K, F, J, TOP as fixed points.
For raw MAAYBE, SUUM, and PROOD, rejection outside the proper envelopes,
envelope preservation, and fixed points for finite constructor joins are
proved. The next obligation is a payload range/naturality theorem inside
each envelope; this is sufficient for raw idempotence and removal of V.
See [the concrete type proof notes](polymorphic-types.md).

## Separate future questions

- Identify the observation completion with a specified Scott/D∞ model,
  and study application on arbitrary completed elements.
- Compare `aConstructor` with the dissertation's `Simple` and the original
  generated-family candidates.
- Optimize or minimize the finite witness, and measure execution cost.

These do not remain premises of `a_definable`. The proof is in the concrete
H* observation quotient and its union completion, as specified by the
repository's original `Completion.ADefinable` target.
