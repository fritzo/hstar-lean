# Eta masks and the effective family for A

**A is proved SKJ-definable.** Adaptive masks supply the density and
normalization argument; the verified finite certificate checker and quoted
interpreter complete the construction at `f88067c`. See the
[A review guide](a-review.md) and [implementation](quoted-enumerator.md).
The [adaptive proof](adaptive-masks.md) states the induction and its
certificate invariant.

## Checked observation density

`MaskRank` records finite hereditary observation depth. Rank zero means a
map is below I and preserves TOP; arrows raise rank, composition preserves a
common rank, and deeper masks have every shallower rank.

`MaskObservation.lean` proves that three layers per source head step retain
a finite success, including masked pending arguments and duplication.
`MaskDensity.lean::rankedMask_pair_context` therefore retains every entire
Church-pair observation under every mask of sufficiently high rank. Both
fields use the same mask. Masking preserves admissibility by lowering the
source components.

`ProjectionNormalForms.lean` computes the action of any finite projection
built from BOT, I, joins, and arrows on a finite normal tree. Its
`EtaProjection.compile` supplies a finite SKJ implementation. This theorem
normalizes individual components; their composition needs a separate
argument.

## Arbitrary-rank composition and Boolean admission

`AdaptiveMasks.lean` now supplies that argument for adaptively chosen
projections. It alternates rank induction for head applications with
structural induction on finite computation certificates for substitution.
Shared projection chains retain certificates already obtained for siblings
and join branches. Larger generated syntax is handled only at lower rank.

`AdaptivePairNormal.lean::normalPairMask d r s` computes a finite mask of
rank d+1 and a finite normal tree for the whole masked composite of any
closed finite normal r,s. The construction needs no source admissibility
premise. `adaptivePairAdmissible` is a total Boolean test, with an exact
admissibility equivalence and acceptance for every admissible source.

Combining this construction with normal component approximation and the
ranked observation theorem gives

```text
AdaptiveDensity.lean::A_eq_sSup_adaptivePairs
```

Its indexing family consists only of finite syntax, a natural number, and
Boolean acceptance. Each accepted member is the finite SKJ term
`Term.adaptivePair d r s`. Semantic admissibility is absent from the family
definition. The finite term realizing this supremum is supplied by
`ADefinable.lean::aConstructor_eq_A`, using checked certificate enumeration.

## Certificate support

`NormalComputation` gives complete finite normal-order certificates for the
original lambda-kappa syntax. `NormalErasure` transports them through
syntactic BOT erasure and returns new operational certificates.
`EtaCutNormal` computes normal representatives after arbitrary finite
projection decorations, with semantic equality uniform over environments;
it does not return original-language target certificates.

The adaptive construction uses `CutNormalization` instead. This retains
projection nodes as finite syntax and has an explicit `project` rule for
repeated refinement. Its checked interpreter computes finite normal trees,
including after arbitrary further cut-program decorations. `CutProgram`
compiles all such syntax to finite SKJ. `CutNeutralApplication` supplies the
fresh-variable and BOT-probe certificate operations needed by rank induction.

## Fixed-width results and their limits

The earlier `WideMasks.lean` and `SecondLayerMasks.lean` results remain
independent checks for

```text
m_N f x₁ … x_N = f BOT … BOT,
p₁ = m_N → m_N,
p₂ = p₁ → p₁.
```

A section root-binder bound suffices for depth one. At depth two, width must
also exceed the weight of the retraction applied to a fresh variable. Both
cases compute finite normal composites and exact Boolean admission tests.

The need to inspect the retraction is real. With δ z = z z,

```text
r q = q (K δ),
s x y = y BOT δ δ,
```

a bounded calculation gives a depth-two loop at width one, although the
source composite is BOT. The assertion of nonnormalization for that
particular term is experimental, not a Lean theorem. The checked depth-two
width bound excludes it.

`RigidDepth`, `RigidifyingHeads`, and `HeadNormalForms` separate source
bounds from generated descriptor size for those results. A general
fixed-width normalization theorem, or a theorem for the original qₙ
sequence at arbitrarily many n, has not been proved. Neither is required
by the adaptive density theorem.

## Finite SKJ assembly

`CheckedPair` replaces adaptive synthesis at runtime with finite certificate
validation. Its accepted outputs are sound and cover the adaptive family.
`CheckedDescriptorTreeProgram` implements this checker on every raw tree,
including malformed inputs, and proves its exact finite executions.
`QuotedPairDescriptor` interprets the compact result; `QuotedTreeEnumeration`
joins its outputs over all finite input trees. `ADefinable.lean` proves that
this single finite term has denotation exactly A. See [the implementation](quoted-enumerator.md).
