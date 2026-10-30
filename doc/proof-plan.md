# Proof plan for SKJ-definability of A

Current status, 2026-10-30: **A is open; DIV and SEMI are proved.** The
[archived history](proof-history.md) records the work through SEMI. This
file describes the current proof frontier, following
[the advice at 3e100c1](advice.md#2026-10-29-commit-3e100c1).

## Objective and conventions

Find a finite closed SKJ term t such that

```text
Completion.embed ⟦t⟧ = Completion.A,
A = ⨆ { ⟨r,s⟩ | r ∘ s ≤ I }.
```

Pairs are retraction first. No equality `r ∘ s = I` or condition on `s ∘ r`
is imposed. The witness has no primitive A, infinitary join, or semantic
oracle. Corrected V and P follow the private Pomagma theory. The semantics
is the concrete H* observation quotient and its union completion; a
specified Scott/D∞ comparison remains a separate task.

## Completed foundations

| Result | Main entry point |
| --- | --- |
| Finite SKJ syntax, abstraction, and lambda-kappa compilation | `Abstraction.lean`, `LambdaKappa.lean` |
| Concrete context lemma, extensionality, algebra, and SKJ representatives | `Solvability.lean`, `Constants.lean` |
| Operational fixed points and corrected V | `LeastFixedPoint.lean`, `DefinableClosure.lean` |
| DIV with range and fixed points BOT/TOP | `Div.lean` |
| Finite normal Böhm witnesses for every context observation | `BohmCover.lean` |
| Completed observation order and finite unfolding suprema | `ObservationCompletion.lean` |
| Independent SEMI with range and fixed points BOT/I/TOP (`b6733c1`) | `Semi.lean` |

SEMI uses one exact generated assignment chosen before all environments,
retaining shared variable identities. See [the proof](semi-separation.md),
[the extraction invariant](semi-extraction.md), and
[review reproduction](review-checkpoint.md).

## Finite candidates and exact missing theorem

The original `Term.generatedPairs` closes these seeds under post, pre,
and composition:

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C), (lower,K), (push,pull).
post(r,s) = (B r, B s)
pre(r,s) = (CB s, CB r)
compose(p,q) = (p.r ∘ q.r, q.s ∘ p.s).
```

The new `Term.extendedPairs` adds two adjunctions:

```text
(K,push),
(E_I,T),       E_I q = q I,       T x f = x ⊔ SEMI f x.
```

These address the unused-binder and evaluation constructors encountered
in reconstruction. No refutation of the original candidate is claimed.
The extension still preserves binary joins in both components.
`PairClosure.lean` proves exact finite SKJ enumeration for any finite seed
list, including against arbitrary completed upper bounds.
`ExtendedPairs.lean` proves the new candidate is below A and contains the
old one. SEMI in the new seed is the already proved original finite term;
there is no circular A assumption.

The current sufficient main obligation is

```text
∀ r s, Admissible r s → pair r s ≤ extendedPairs.
```

`ADefinable_of_extended_complete` gives the explicit finite witness from
this premise. `admissible_pair_bound_iff_bohm` reduces such a bound to finite
normal component pairs. The corresponding successful-observation problem
must retain demands on both components together. For the original family,
`PairProbeReconstruction` is proved equivalent to its exact completeness
obligation. A head probe needs one generated witness; arbitrary contexts
may duplicate the aggregate and use different witnesses for different copies.

## Reconstruction cases proved

- **Simply typed callbacks:** `(push,pull)` witnesses every successful
  finite lambda-kappa callback typable under `S : β → α`, `R : α → β`,
  at any simple result type (`TypedCallbacks.lean`). The proof compares an
  arbitrary admissible source with that one pair by a logical relation.
  The unresolved callbacks need not have this typing.
- **Conjugation callbacks:** for every closed F, the supremum of
  `r ∘ F ∘ s` over all admissible pairs is SEMI F, and each head observation
  has an original generated witness (`ConjugationCompleteness.lean`). The
  conjugation aggregate is already idempotent, so its outer V adds nothing.
- **Retraction heads:** `BohmStrictness.lean` decides strictness of a finite
  normal tree by inspecting its heads. Every surviving head must be the
  first input, branchwise through joins and binders. Arguments are untouched.
- **The interval below I:** every definable map below I is idempotent, and
  composition computes the greatest common lower bound of any two such
  maps (`EtaProjections.lean`). The finite proof factors every successful
  eta comparison through a closed projection built from BOT, I, joins,
  and arrows; Böhm density extends the result to all behaviors. Thus every
  admissible composite `r ∘ s` is idempotent.
- **Source constraints:** each nonzero composite below I has one finite
  lower/K conjugation equal to I (`DeflationCore.lean`). Every observation
  of a zero-composite source has an admissible witness preserving joins in
  both fields (`ZeroCompositeDensity.lean`). The first result does not
  retain the source's observation; the second does not establish generated
  or effective enumeration. Neither is claimed as A completeness.
- **First-order single heads:** arbitrary reordering and duplication of
  bound variables, with BOT/TOP arguments, compile to generated adjunctions.
  The original family covers the case with every binder used
  (`FirstOrderReconstruction.lean`). The extension also covers unused
  binders (`ExtendedFirstOrder.lean`). Every admissible section is covered
  as a whole Church pair.
- **Evaluation:** the extension covers the entire evaluation-at-I class.
  More generally, evaluation at any extended adjoint section has every
  admissible partner covered (`ExtendedPair.evalAt_section_le_extended`).
- **A joined retraction:** the original family covers every admissible
  pair whose retraction is `I ⊔ C` (`ExchangeJoin.lean`). Its section lies
  below `λf x y. f BOT BOT`, and one generated adjunction covers the two
  branches jointly. No distributivity of Church pairing is used.
- **Arbitrary coordinate joins with I:** for every finite map σ from n
  coordinates to n coordinates, the extension covers every admissible
  `(I ⊔ rσ,s)` (`CoordinateJoins.lean`). The map may duplicate or omit
  coordinates. The section is bounded by the BOT mask retaining exactly
  the fixed coordinates of σ, paired with its generated TOP mask. This
  generalizes the exchange join proof without assuming injectivity.
- **Unequal-arity joins with I:** a head which calls its input with j
  arguments beneath n binders, n ≠ j, can only share the BOT section with I
  (`ArityJoin.lean`). Its arguments may depend on the input and binders.
  DIV/BOT covers the whole joined pair; `I ⊔ δ` is an explicit nonlinear
  case. Every nonzero section below I fixes all sufficiently long constant
  spines, so the unequal counts would otherwise force an impossible order
  between two distinct constant arities.
  Conversely every balanced head has an explicit nonbottom common mask
  section (`AritySections.lean`), supplied by one original generated pair.
  This settles existence by arity; general balanced partner coverage remains
  open.
- **Balanced nonlinear iteration joins:** for every finite m ≥ 2, every
  admissible partner of `I ⊔ (λf. fᵐ)` lies below `λf x. f BOT`, which is
  also admissible. `IterationJoin.lean` covers every such whole class by one
  original generated pair; `SquaringJoin.lean` gives the m = 2 case. Nonzero
  argument and result projections would force unequal constant arities
  under iteration. `ProjectionArgumentErasure.lean` passes that constraint
  through finite joins and Böhm approximation to all sections below I.
- **Nonlinear stress:** `(δ,K P)` is admissible exactly when `P P = BOT`.
  The checked finite normal example `(δ,K δ)` has an explicit old generated
  witness for a callback using both components (`NonlinearReconstruction.lean`).
  The negative premise has not been turned into a decision procedure.

## Current frontier and next attempted case

Two routes are active. Neither proves A yet.

**Original generated witnesses.** The [callback reconstruction argument](callback-reconstruction.md)
is equivalent to original completeness and retains one shared pair.
`PairHeadInduction.lean` inducts on successful source computation length,
handling ordinary computation, uniform cancellation contexts, and joined
section outputs with all pending arguments. `ContextCancellation.lean`
includes nested round trips and identity wrappers. Root binders, section
heads, DIV-visible callbacks, simply typed callbacks, and unequal section
arities across binders have independent exact witnesses.

The open premise is `ResidualRetractionStep`: a retraction argument becomes
BOT at DIV/BOT and is neither a uniform cancellation context nor a covered
joined section. `ADefinable_of_retraction_step` remains conditional.
`BalancedCallback.lean` rules out post lifting alone: the callback
`r (λx. s x x) K I BOT` succeeds at `(δ,K)`, fails at every exact post lift,
and passes the old lower/K seed. A general extraction must allow those
other witness shapes through binders.

**Hereditary eta masks and effective certificates.** `MaskObservation.lean`
proves that three mask layers per source head step retain any finite
success, including masked arguments and duplication. `MaskDensity.lean`
therefore retains every whole-pair context at all sufficiently large depths,
preserves admissibility, and proves that A is unchanged by imposing any
minimum mask depth. `ProjectionNormalForms.lean` now gives a terminating
procedure for masking finite normal trees, and `MaskedNormalForms.lean`
provides explicit finite normal forms for both fields with the same
observation-retention theorem. The bound is now uniform over every mask
of sufficient rank: `wideMask_pair_context` allows the base width to be
chosen afterward, independently from the retained observation depth.

The next test is whether finite normal source components admit finite
symbolic normalization, or finite admissibility certificates, at arbitrarily
large mask depths. `WideMasks.lean` proves one arrow layer with a wider
argument-erasing base: a bound on the section's root binders gives an
explicit finite normal composite and a total, correct Boolean
admissibility test. `SecondLayerMasks.lean` proves the next layer with a
width exceeding the retraction's finite source-tree weight. Its recursion
retains the shared argument through a finite BOT probe; it also gives an
exact Boolean test. `NormalComputation.etaCut` now transports any completed
source normalization through arbitrary finite projection decorations,
including shared beta arguments. It computes a normal representative with
uniform semantic equality. This does not normalize an initially diverging
composite, and raising rank can enlarge previously erased arguments.
Arbitrary depth remains unproved. A positive result would still require
a verified finite SKJ interpreter and enumeration for those certificates;
`pairClosure` alone does not provide it. See [the exact route and scope](eta-mask-route.md).

An [adaptive-mask paper argument](adaptive-masks.md) proposes rank induction
instead of a single width bound. At a fixed rank it normalizes source
subtrees successively, refining one shared head by composing projections;
head applications call the lower-rank construction. `CutNormalization` now retains finite target certificates through repeated
refinement, with a checked interpreter producing normal syntax. The
arbitrary-rank induction and the needed certificate operations, including
fresh neutral application, remain to be proved. The earlier semantic
eta-cut output alone did not supply this stronger invariant.

Further generators should be driven by a failed reconstruction case.
Undecidability of individual admissibility does not refute A: one
observation can permit lowering unneeded behavior to BOT. A disproof must
exclude every finite definition, not merely the current candidate.

## Constraints already checked

Church pairing does not distribute over a joined retraction, even when
sections agree. Self-application can have admissible sections with no common
admissible upper bound. Neither separate coverage nor greatest partners
solve arbitrary joins; see [pair decomposition](pair-decomposition.md).

`ArityAdjoints.lean` gives a further boundary: `E = K ∘ push` is fixed below
itself by all post-lifted admissible conjugations, whereas unrestricted
SEMI sends it to I. A lifted-witness reconstruction must preserve its shape;
unrestricted conjugation completeness alone does not finish A.

## Working discipline and deferrals

Use short cycles ending in a checked construction, obstruction, or failed
case. Commit progress on main and reassess after a commit's worth of work
without a new mathematical constraint. Bounded search failure proves no
nonconvergence or incompleteness theorem.

Run the full build and independent kernel checks for proof changes, and
inspect exported theorem axioms. No placeholder or added calculus axiom
counts as a solution. The [module guide](modules.md) indexes proof files.
Application on arbitrary completed elements, the Scott/D∞ comparison,
and seed minimization remain deferred. A quoted-enumeration interpreter is
needed only if the effective-certificate route passes its normalization or
density test; do not build it ahead of that result.
