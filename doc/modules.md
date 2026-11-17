# Module guide

This index describes the checked library. For the main results and current
research frontier, see [the README](../README.md) and [proof plan](proof-plan.md).
The library entry point `Hstar.lean` imports every proof module.
[The generated module index](module-index.md) lists every module in
dependency order with its one-line summary.
For the basic type layers and planned additions, see [basic-types.md](basic-types.md).
For the three equivalent descriptions of A and the logical form of its
specification, see [A characterizations](a-characterizations.md).

- [`ABinderAudit.lean`](../Hstar/ABinderAudit.lean): independent A binders
  commute; unrestricted coherent rejection and recursion placement fail.
- [`ABindBoxes.lean`](../Hstar/ABindBoxes.lean): exact box pairs, a shared
  box approximation of `⟨r TOP, s BOT⟩`, and strict incompleteness of boxes
  for A. [`ABindFieldBoxes.lean`](../Hstar/ABindFieldBoxes.lean) retains
  section arguments for safe forwarding tests.
- [`ABindSmall.lean`](../Hstar/ABindSmall.lean) proves the width-indexed
  forwarding construction sound and complete at its least fixed point.
  [`ABindSmallProgram.lean`](../Hstar/ABindSmallProgram.lean) compiles the
  telescope loop to finite SKJ and proves equality with the specified A.
- [`GenericABind.lean`](../Hstar/GenericABind.lean): locally nameless head
  machine with finite structural forwarding defects.
  [`GenericABindPure.lean`](../Hstar/GenericABindPure.lean) checks the SKJ
  fragment. [`GenericABindCounterexamples.lean`](../Hstar/GenericABindCounterexamples.lean)
  checks failures of applicative comparison inside live pairs and of
  contextual mismatch rewriting. See the [generic-pair audit](generic-abind-audit.md).
  [`GenericABindFreshSection.lean`](../Hstar/GenericABindFreshSection.lean)
  checks the exact nominal test for a forwarding defect.
  [`GenericABindForwarding.lean`](../Hstar/GenericABindForwarding.lean)
  realizes a defect with the concrete SEMI program and one exact assignment.
- [`GenericABindDominance.lean`](../Hstar/GenericABindDominance.lean):
  reduces single-binder dominance to the balanced retraction step.
  [`GenericABindDischarge.lean`](../Hstar/GenericABindDischarge.lean)
  checks head discharge for pure callbacks and pending arguments.
  [`GenericABindHorn.lean`](../Hstar/GenericABindHorn.lean) checks the
  upper bound and composition law with pure pending arguments.
  [`GenericABindPayloadCoverage.lean`](../Hstar/GenericABindPayloadCoverage.lean)
  gives a sufficient condition for balanced retraction in terms of finite
  symbolic coverage.
- [`GenericABindAssigned.lean`](../Hstar/GenericABindAssigned.lean):
  finite dynamic choices preserve concrete observations of extended terms.
  [`GenericABindAssignedLaws.lean`](../Hstar/GenericABindAssignedLaws.lean)
  derives contextual discharge and forwarding from assigned dominance.
- [`GenericABindDynamicHead.lean`](../Hstar/GenericABindDynamicHead.lean):
  all dynamic SKJA head cases up to balanced retraction.
  [`GenericABindPayloadComposition.lean`](../Hstar/GenericABindPayloadComposition.lean)
  composes covers through finite constructor choices and nested retractions.
- [`GenericABindPureForwarding.lean`](../Hstar/GenericABindPureForwarding.lean):
  exact concrete forwarding comparison and per-probe payload coverage
  for retraction-free symbolic programs.
- [`GenericABindComplete.lean`](../Hstar/GenericABindComplete.lean):
  unconditional dominance and closed SKJA adequacy.
  [`GenericABindCharacterization.lean`](../Hstar/GenericABindCharacterization.lean)
  adds the operational characterization and exact-pair supremum.
  [`UnionDemand.lean`](../Hstar/UnionDemand.lean) replays bounded probes
  through a virtual choice, and [`UnionProjection.lean`](../Hstar/UnionProjection.lean)
  projects an admissible retraction call onto one strictly cheaper payload.
- [`GenericABindFullAdequacy.lean`](../Hstar/GenericABindFullAdequacy.lean):
  dynamic dominance for all extended syntax and atom-free adequacy.
  [`GenericABindContextualLaws.lean`](../Hstar/GenericABindContextualLaws.lean)
  checks order preservation, discharge, forwarding, and the Horn laws.
  [`GenericABindRetractionOrder.lean`](../Hstar/GenericABindRetractionOrder.lean)
  checks the retraction's join law, cross-name mismatch, and the extreme
  cases of its contextual infimum.
  [`GenericABindInfimum.lean`](../Hstar/GenericABindInfimum.lean) proves
  the closed unit, pointwise adjunction, and contextual infimum, and
  [`GenericABindReducerLaws.lean`](../Hstar/GenericABindReducerLaws.lean)
  checks binder equations and refutes the single-pair head grammar.
- [`GenericABindReducer.lean`](../Hstar/GenericABindReducer.lean): executable
  reusable steps with contextual readback equality.
  [`GenericABindFastPaths.lean`](../Hstar/GenericABindFastPaths.lean)
  checks matching spines and substitution-stable mismatch.
  [`GenericABindSearch.lean`](../Hstar/GenericABindSearch.lean)
  checks bounded exposure and forwarding search.
  [`GenericABindSectionTop.lean`](../Hstar/GenericABindSectionTop.lean)
  proves the live section-of-TOP equation.
  [`GenericABindClosedInstances.lean`](../Hstar/GenericABindClosedInstances.lean)
  refutes the closed-instance principle.
  [`GenericABindScopedReadback.lean`](../Hstar/GenericABindScopedReadback.lean)
  checks the lower readback of a selected head branch and the local
  comparison for a marked unit call reached during inspection.
  [`GenericABindUnitContext.lean`](../Hstar/GenericABindUnitContext.lean)
  equates the open unit with a closed comparison of the two functions.
- [`PolynomialHeadRepair.lean`](../Hstar/PolynomialHeadRepair.lean): finite
  polynomial repair for closed head normal forms with program payloads.
  [`AClosureCriteria.lean`](../Hstar/AClosureCriteria.lean) proves raw
  closure from admissible instance absorption or directed closure instances.
- [`GenericABindApproximation.lean`](../Hstar/GenericABindApproximation.lean):
  one exact SKJ pair per name in a complete successful head derivation.
  [`GenericABindSoundness.lean`](../Hstar/GenericABindSoundness.lean) checks
  the generic-to-concrete direction of closed SKJA convergence.
  [`ABindLocalBounds.lean`](../Hstar/ABindLocalBounds.lean) gives concrete
  discharge, the balanced SEMI upper bound, and trace separation for
  arbitrary admissible retractions.
- [`AFusionSyntax.lean`](../Hstar/AFusionSyntax.lean): a total recognizer
  for a sandwich grammar, preservation under copying beta steps, and a
  finite compiled fusion function.
- [`JoinContexts.lean`](../Hstar/JoinContexts.lean): a compiled one-hole
  context grammar with checked join preservation and binder movement.
- [`SearchAdditivity.lean`](../Hstar/SearchAdditivity.lean): mutually
  recursive local lambda-join additivity tests with semantic soundness.
- [`SearchBindings.lean`](../Hstar/SearchBindings.lean): decidable checking
  of annotated binding contracts, including additive returned values.
- [`UniversalAdditivity.lean`](../Hstar/UniversalAdditivity.lean): an
  incomparable universally additive pair, an identity-payload
  counterexample, and an exact convergence-test characterization.
  See [the search soundness audit](search-soundness.md).
- [`SearchOccurrences.lean`](../Hstar/SearchOccurrences.lean): path-based
  finite pruning with payloads in the local scope under binders.
- [`TypedSearchOccurrences.lean`](../Hstar/TypedSearchOccurrences.lean):
  typed occurrence pruning through checked bindings and continuation-domain
  observers, homogeneous selector contracts, and typed argument feeding.
- [`SearchObservers.lean`](../Hstar/SearchObservers.lean): semantic
  continuation-domain contracts and a checked finite observer syntax for
  nonempty choices, compiling to joins of continuation applications.
- [`SearchSudokuPattern.lean`](../Hstar/SearchSudokuPattern.lean): an exact
  ten-argument peer check and arbitrary nested choice/check path certificates,
  with exact digit execution and compiled finite pruning.
- [`PairUniversalAdditivity.lean`](../Hstar/PairUniversalAdditivity.lean):
  universal pair additivity exactly when the join collapses to the pair of
  joined fields.
- [`AIndexedRewriting.lean`](../Hstar/AIndexedRewriting.lean): termination,
  confluence, and normal forms for restricted indexed R/S word rules.
- [`PureRange.lean`](../Hstar/PureRange.lean) and
  [`BohmOut.lean`](../Hstar/BohmOut.lean) prove the pure range property
  with arbitrary SKJ observations and either pure or SKJ inputs.
- [`PolynomialInhabitants.lean`](../Hstar/PolynomialInhabitants.lean) and
  [`PolynomialDisambiguation.lean`](../Hstar/PolynomialDisambiguation.lean)
  prove fixed-point density, the nullary count, and uniform exact casts.
- [`ChurchNumeralData.lean`](../Hstar/ChurchNumeralData.lean) gives exact
  diagonal rejection and reduces Church closure plus data correctness to
  finite output coverage. [`ChurchNumeralRounding.lean`](../Hstar/ChurchNumeralRounding.lean)
  checks exact repair for finite applicative bodies.
  [`ChurchTreeRepair.lean`](../Hstar/ChurchTreeRepair.lean) extends exact
  repair to every closed finite Böhm source, proves output coverage,
  and classifies all raw Church fixed points by finite partial trees.
  [`ChurchNumeralJoins.lean`](../Hstar/ChurchNumeralJoins.lean) refutes
  the coverage claim restricted to top-level joins of join-free trees.
- [`PaperExamples.lean`](../Hstar/PaperExamples.lean) checks the SEMI case
  split, Boolean negation, nonstrict rejection, and binder computations.
- [`PolynomialPayloads.lean`](../Hstar/PolynomialPayloads.lean): finite
  typed-payload maps commute with matching raw casts and yield closures.
- [`ScottNumeralClosure.lean`](../Hstar/ScottNumeralClosure.lean): the
  resulting recursive Scott cast is a closure and unfolds without V.

- [`Hstar/AReduction.lean`](../Hstar/AReduction.lean): binder equations,
  acceptance and rejection contracts, and strict failure of independent
  duplication. [`CastComposition.lean`](../Hstar/CastComposition.lean)
  proves closure range/composition and hereditary arrow laws.
  [`AJoin.lean`](../Hstar/AJoin.lean) proves that join-preserving functions
  commute with A, uniformly specializes this to polynomial casts, and proves
  `PROOD A = A`. [`JoinContinuity.lean`](../Hstar/JoinContinuity.lean)
  transports nonempty trace covers through join-preserving application.
  [`AUpperRewriting.lean`](../Hstar/AUpperRewriting.lean) refutes confluence
  when cancellation and upper-bound weakening are both allowed;
  [`DivergenceBiorthogonal.lean`](../Hstar/DivergenceBiorthogonal.lean)
  refutes divergence-biorthogonal characterization of closure ranges.
  [`AReductionExamples.lean`](../Hstar/AReductionExamples.lean) checks the
  incomplete five-seed SEMI rejection menu.
  [`DependentTypeClosure.lean`](../Hstar/DependentTypeClosure.lean) proves
  closure of dependent function types and quantification over V;
  [`ClosureChurchType.lean`](../Hstar/ClosureChurchType.lean) constructs a
  nonbottom, nontop nonnumeral inhabitant of the closure-based Church type.
  [`PolynomialComposition.lean`](../Hstar/PolynomialComposition.lean)
  checks constructor compatibility and proves that total polynomial casts
  with the same handler count commute and compose to their intersection.
  [`PartialPolynomialTypes.lean`](../Hstar/PartialPolynomialTypes.lean)
  implements absent constructor slots and proves the exact equal-count
  meet rule and all-absent DIV case.
  [`PolynomialCompositionCounterexample.lean`](../Hstar/PolynomialCompositionCounterexample.lean)
  refutes unconditional DIV absorption for unequal handler counts.
  See [the reduction conjecture audit](a-reduction-audit.md).
- [`Hstar/PomagmaRules.lean`](../Hstar/PomagmaRules.lean): all 49 new
  Pomagma reflection, A-commutation, erasure/rejection, ground, and composition
  rules, with exact partial-signature bridges and shared-slot equations;
  all sixteen specific unequal-handler-count DIV shortcuts are checked.
  SUUM I and unconditional NUUM successor unfolding settle the SKJA gaps
  and refute all four associated comparisons.
  See [the complete rule-to-theorem table](pomagma-rules.md).
- [`Hstar/BasicTypes.lean`](../Hstar/BasicTypes.lean): basic type entry point,
  exact A bridges for DIV/SEMI, TOP/I/V rules and finite comparison interfaces.
  See [the rule review guide](types-review.md).
- [`Hstar/TypeExamples.lean`](../Hstar/TypeExamples.lean): checked counterexamples
  to join preservation for narrowed BOOL, BOX, MAYBE, SUM, PROD; the box example distinguishes
  a choice of boxes from a box containing a choice.
- [`Hstar/PolynomialErasure.lean`](../Hstar/PolynomialErasure.lean): finite
  erasure commutes exactly with every finite Church polynomial cast through
  SEMI; uniform rejection, bottom reflection on arbitrary inputs, and output
  trichotomy, removing the old signature-specific rejection premise.
  [`PolynomialTypes.lean`](../Hstar/PolynomialTypes.lean) constructs its finite
  A generator and proves closure, join preservation, and uniqueness of the
  cast interface.
- [`Hstar/TypeClosure.lean`](../Hstar/TypeClosure.lean): hereditary arrows and
  least prefixed points within closures, with finite implementations.
  [`ClosureTypeCodes.lean`](../Hstar/ClosureTypeCodes.lean) compiles a grammar
  with atoms, arrows, polynomial bindings, and closure-valued recursion.
  [`TypeConstructionExamples.lean`](../Hstar/TypeConstructionExamples.lean)
  identifies all six old A casts, checks new recursive examples, and refutes
  unrestricted A application. See [generic type closures](generic-type-closures.md).
- [`Hstar/HereditaryCasts.lean`](../Hstar/HereditaryCasts.lean): finite raw A
  generators for hereditary arrow codes, fixing every finite simply typed
  lambda-join term.
  [`HereditaryCoverage.lean`](../Hstar/HereditaryCoverage.lean) extends fixedness
  through typed observation covers and names a general output-density premise
  sufficient for closure.
  [`ChurchNumeralCast.lean`](../Hstar/ChurchNumeralCast.lean) gives the exact
  Church code, fixes finite and infinite Church values, and checks an
  ill-typed rejection.
  [`HereditaryProbes.lean`](../Hstar/HereditaryProbes.lean),
  [`HereditaryProbeStacks.lean`](../Hstar/HereditaryProbeStacks.lean),
  [`HereditaryProbeFrames.lean`](../Hstar/HereditaryProbeFrames.lean), and
  [`HereditaryForwarding.lean`](../Hstar/HereditaryForwarding.lean) construct
  exact ranked pairs detecting arity and forwarding errors under binders.
  [`HereditaryTypedSpines.lean`](../Hstar/HereditaryTypedSpines.lean) and
  [`HereditaryHeadComparison.lean`](../Hstar/HereditaryHeadComparison.lean)
  compare arbitrary transports against these pairs.
  [`HereditaryClosure.lean`](../Hstar/HereditaryClosure.lean) proves finite
  attainment and raw closure for every one-atom simple arrow code.
  [`ChurchTypeCoverage.lean`](../Hstar/ChurchTypeCoverage.lean) checks
  typed output coverage at `α → α` and `(α → α) → α`. See
  [hereditary cast notes](hereditary-casts.md).
- [`Hstar/Nuum.lean`](../Hstar/Nuum.lean) and [`Hstar/Num.lean`](../Hstar/Num.lean):
  recursive closure definitions, NUM/SUCC mutual leastness, partial/infinite
  inhabitants, exact NUM range and predecessor/successor rules.
- [`Hstar/TypeIntersection.lean`](../Hstar/TypeIntersection.lean): finite corrected
  P, its exact prefixed-point rule, and comparison after an idempotent cast.
- [`Hstar/Maybe.lean`](../Hstar/Maybe.lean) and [`Hstar/Sum.lean`](../Hstar/Sum.lean):
  exact narrowed optional/sum ranges and payload reconstruction, merge/rejection
  equations, and comparison rules. `ConstructorMerging.lean` shares the finite
  payload-join callback.
- [`Hstar/Boox.lean`](../Hstar/Boox.lean) and [`Hstar/Box.lean`](../Hstar/Box.lean):
  raw one-field polynomial closure and disambiguated boxes, finite source
  definitions, rejection, exact BOX inhabitants, merging and comparison.
  See [tuple types](tuple-types.md) for the SEMI/BOOX/PROOD arity family.
- [`Hstar/Prod.lean`](../Hstar/Prod.lean): exact product range and projection
  reconstruction, BOT raising, pair-field merging, and comparison on pairs.
- [`Hstar/PolynomialData.lean`](../Hstar/PolynomialData.lean): exact constructor
  profile covers and directed coverage through arbitrary program contexts.
- [`Hstar/Unit.lean`](../Hstar/Unit.lean) and [`Hstar/Bool.lean`](../Hstar/Bool.lean):
  exact finite UNIT/BOOL closures, inhabitants, case splits, and comparison rules.
- [`Hstar/DataConstructors.lean`](../Hstar/DataConstructors.lean): shared finite
  F, CI (one-field tuple), INL, INR definitions and evaluation laws, independent of their casts.

- [`Hstar/ADefinable.lean`](../Hstar/ADefinable.lean): the explicit finite SKJ
  witness `Term.aConstructor`, its exact equality with A, and `a_definable`.
  [`CheckedDescriptorTreeProgram.lean`](../Hstar/CheckedDescriptorTreeProgram.lean)
  composes the complete verified admission checker;
  [`CheckedPairTreeProgram.lean`](../Hstar/CheckedPairTreeProgram.lean) parses
  its arbitrary raw input. See [the review guide](a-review.md).
- [`Hstar/ALeastness.lean`](../Hstar/ALeastness.lean): current A source rules
  imply semantic leastness for concrete definable candidates. The callback
  bound, composition test, and argument-position inequality force a candidate
  below A; admissible-pair inclusion identifies the completed supremum.
  See [the scope and argument](a-leastness.md).
  [`ALeastnessExamples.lean`](../Hstar/ALeastnessExamples.lean) gives a strict
  enlargement satisfying the core bound and composition test but failing
  the argument-position inequality.
- [`Hstar/Boool.lean`](../Hstar/Boool.lean): the raw A-defined Boolean cast
  already equals its V closure, preserves joins, and has exactly five fixed
  points. [`BinarySelectors.lean`](../Hstar/BinarySelectors.lean) proves the
  selector-splitting lemma, and [`AApplications.lean`](../Hstar/AApplications.lean)
  supplies exact head-context elimination for A and density of exact sections.
  [`AlgebraicCasts.lean`](../Hstar/AlgebraicCasts.lean) supplies raw MAAYBE,
  SUUM, and PROOD and their SEMI rejection theorems;
  [`AlgebraicTypes.lean`](../Hstar/AlgebraicTypes.lean) proves all three raw
  casts are closures and preserve joins, so their V wrappers are redundant.
  [`PolynomialShape.lean`](../Hstar/PolynomialShape.lean),
  [`PolynomialCasts.lean`](../Hstar/PolynomialCasts.lean),
  [`PolynomialRounding.lean`](../Hstar/PolynomialRounding.lean), and
  [`PolynomialClosure.lean`](../Hstar/PolynomialClosure.lean) prove the shared
  finite rounding and arbitrary-source naturality argument. See
  [the proof notes](polymorphic-types.md).
- [`NormalizationExecutionTreeProgram.lean`](../Hstar/NormalizationExecutionTreeProgram.lean)
  and [`EtaCompareTreeProgram.lean`](../Hstar/EtaCompareTreeProgram.lean): exact
  execution of normalization certificates and finite eta/identity comparison.

- [`Hstar/TreeProgram.lean`](../Hstar/TreeProgram.lean) and
  [`Hstar/QuotedTermEvaluation.lean`](../Hstar/QuotedTermEvaluation.lean): a
  first-order recursive tree language with a verified finite SKJ compiler,
  including calls to separately compiled helpers, and a finite SKJ
  interpreter correct on every quoted SKJ term. The accepted-pair checker
  is implemented in this language with total finite executions.

- [`Hstar/QuotedTree.lean`](../Hstar/QuotedTree.lean) and
  [`Hstar/QuotedTreeEnumeration.lean`](../Hstar/QuotedTreeEnumeration.lean): Scott
  quotation of finite binary trees and one finite SKJ callback enumerator.
  Its output is exactly the completed supremum of a callback's outputs on
  all coherent finite quotes. The checked-descriptor program and direct interpreter
  instantiate this enumerator in the A witness.

- [`Hstar/AdaptiveSubstitution.lean`](../Hstar/AdaptiveSubstitution.lean),
  [`Hstar/AdaptiveMasks.lean`](../Hstar/AdaptiveMasks.lean), and
  [`Hstar/CutNormalTrees.lean`](../Hstar/CutNormalTrees.lean): total arbitrary-rank
  head and shared-substitution solvers over finite certificates, instantiated
  on every finite normal Böhm tree.
- [`Hstar/AdaptivePairNormal.lean`](../Hstar/AdaptivePairNormal.lean) and
  [`Hstar/AdaptiveDensity.lean`](../Hstar/AdaptiveDensity.lean): computed normal
  composites and exact Boolean admission tests at every adaptive rank; A is
  exactly the supremum of the accepted finite SKJ family. The finite SKJ
  enumerator implementing that family is assembled in `ADefinable.lean`.

- [`Hstar/MaskChain.lean`](../Hstar/MaskChain.lean),
  [`Hstar/CutSubstitutionLaws.lean`](../Hstar/CutSubstitutionLaws.lean),
  [`Hstar/CutNeutralApplication.lean`](../Hstar/CutNeutralApplication.lean), and
  [`Hstar/AdaptiveHead.lean`](../Hstar/AdaptiveHead.lean): shared projection
  chains retain rank through composition; finite certificates support scope
  changes, a further neutral argument, and BOT-cut arguments. The adaptive
  rank-zero head solver is checked for every certified source program.

- [`Hstar/CutProgram.lean`](../Hstar/CutProgram.lean),
  [`Hstar/CutDecoration.lean`](../Hstar/CutDecoration.lean), and
  [`Hstar/CutNormalization.lean`](../Hstar/CutNormalization.lean): finite SKJ
  compilation and a sound certificate calculus closed under repeated
  projection refinements. Its interpreter computes normal syntax; arrow and
  ignored-prefix rules support the checked adaptive rank induction.

- [`Hstar/IgnoredMasks.lean`](../Hstar/IgnoredMasks.lean): a finite projection
  cannot recover ignored inputs. Its residual codomain computes the action
  after an ignored prefix, with no normalization assumption on discarded
  argument programs; this supplies the adaptive rank-zero head rule.

- [`Hstar/EtaCutNormal.lean`](../Hstar/EtaCutNormal.lean): a completed finite
  source normalization yields a computed normal representative after
  arbitrary finite projection decorations of source nodes and stack arguments.
  Correctness is uniform in all environments; the procedure uses no choice
  of semantic representatives.

- [`Hstar/ProjectionComposition.lean`](../Hstar/ProjectionComposition.lean) and
  [`Hstar/EtaCuts.lean`](../Hstar/EtaCuts.lean): effective composition of finite
  projections and projection decorations at arbitrary source nodes. The
  decorations compile to finite SKJ and preserve capture-avoiding substitution
  with one shared decorated argument.

- [`Hstar/NormalComputation.lean`](../Hstar/NormalComputation.lean),
  [`Hstar/LambdaErasure.lean`](../Hstar/LambdaErasure.lean), and
  [`Hstar/NormalErasure.lean`](../Hstar/NormalErasure.lean): finite data
  certificates for full normal-order computation, sound in every
  environment. Syntactic BOT erasure commutes with capture-avoiding
  substitution and transports any given normalization certificate to a
  new certificate. Eta-cut preservation and density are not asserted.
- [`Hstar/RigidifyingHeads.lean`](../Hstar/RigidifyingHeads.lean) and
  [`Hstar/HeadNormalForms.lean`](../Hstar/HeadNormalForms.lean): reusable
  finite BOT-controlled heads with open descriptors and captured rigid
  values. Descriptor size is unrestricted; a source-bounded structural
  normalizer uses the descriptor's active-prefix bound. The depth-two
  mask theorem is an instance of this interface.
- [`Hstar/RigidDepth.lean`](../Hstar/RigidDepth.lean): a refined bound on
  arguments needed to obtain a rigid head, excluding trailing ignored
  binders. The depth-two normalizer emits explicit ignored wrappers and
  bounds its output's active prefix by the source prefix plus one,
  independently of width and generated tree size.
- [`Hstar/SecondLayerMasks.lean`](../Hstar/SecondLayerMasks.lean): an explicit
  finite normal form for the whole two-layer masked composite, with width
  exceeding the retraction's source-tree weight. Recursive finite BOT
  probes keep one shared argument and strictly decrease that source tree.
  A total Boolean admissibility test is proved correct. Arbitrary depth
  for this fixed-width family remains open; adaptive masks supply A density.
- [`Hstar/RigidNormalForms.lean`](../Hstar/RigidNormalForms.lean) and
  [`Hstar/WideMasks.lean`](../Hstar/WideMasks.lean): structural normal
  substitution for fixed free heads and ignored binders; a variable-width
  one-layer mask gives a finite normal composite for every finite normal
  pair once the section's root binders fit the width. A total Boolean
  admissibility test is proved correct for this fragment. The adaptive
  construction handles arbitrary rank and A density separately.
- [`Hstar/ProjectionNormalForms.lean`](../Hstar/ProjectionNormalForms.lean)
  and [`Hstar/MaskedNormalForms.lean`](../Hstar/MaskedNormalForms.lean):
  terminating finite normalizers for projection action, projected neutral
  spines, and masked variable substitution. Both masked fields have
  explicitly computed finite normal forms, with admissibility and joint
  context observations retained. Composition is normalized by the later
  adaptive construction.
- [`Hstar/MaskRank.lean`](../Hstar/MaskRank.lean),
  [`Hstar/MaskReplace.lean`](../Hstar/MaskReplace.lean),
  [`Hstar/MaskObservation.lean`](../Hstar/MaskObservation.lean), and
  [`Hstar/MaskDensity.lean`](../Hstar/MaskDensity.lean): finite hereditary
  eta masks retain whole correlated pair observations at all sufficient
  depths and preserve admissibility. A is unchanged by restricting to
  arbitrarily deep masks. Adaptive normalization and the checked finite
  enumerator complete A; see [the route and its limits](eta-mask-route.md).
- [`Hstar/TypedCallbacks.lean`](../Hstar/TypedCallbacks.lean): a logical
  relation proves that `(push,pull)` covers every successful simply typed
  callback with `S : β → α`, `R : α → β`, including higher-order results.
- [`Hstar/WrappedArityClashes.lean`](../Hstar/WrappedArityClashes.lean):
  uniform exact witnesses for section arity clashes across any number of
  binders, retaining arbitrary pair-dependent payloads and pending arguments.
- [`Hstar/BalancedCallback.lean`](../Hstar/BalancedCallback.lean): a successful
  balanced callback missed by every exact post lift, but covered by the old
  lower/K seed; a boundary on lifting witnesses through binders.
- [`Hstar/DeflationCore.lean`](../Hstar/DeflationCore.lean): one finite lower/K
  conjugation extracts I from every nonzero definable map below I; every
  nonzero admissible composite consequently has an exact source core. The
  stronger constant-spine fixing theorem supplies the arity join argument.
- [`Hstar/ArityJoin.lean`](../Hstar/ArityJoin.lean): I joined with any head
  whose binder and argument counts differ has only the BOT section and is
  covered by DIV/BOT, including nonlinear heads such as δ. It also proves
  that joining two adjoint retractions can leave no definable right adjoint.
- [`Hstar/AritySections.lean`](../Hstar/AritySections.lean): the converse
  existence theorem. Every balanced head has a common original generated
  mask section with I. Existence of a nonbottom section for this join is
  equivalent to matching binder and argument counts; arbitrary partner
  coverage in the balanced case is not asserted.
- [`Hstar/SquaringJoin.lean`](../Hstar/SquaringJoin.lean): the entire balanced
  nonlinear I/squaring join class has the one-argument BOT mask as greatest
  admissible section and is covered by one original generated mask pair.
- [`Hstar/ProjectionArgumentErasure.lean`](../Hstar/ProjectionArgumentErasure.lean):
  the shared finite-projection argument: excluding every arrow with nonzero
  argument and result parts forces a section below the one-argument BOT mask.
- [`Hstar/IterationJoin.lean`](../Hstar/IterationJoin.lean): the same greatest
  section and original generated whole-pair coverage for I joined with
  `f ↦ fᵐ`, for every finite m ≥ 2.
- [`Hstar/ZeroCompositeDensity.lean`](../Hstar/ZeroCompositeDensity.lean):
  every observation of a zero-composite pair has one admissible witness
  preserving joins in both fields. Boolean stack tests and their finite
  joins suffice; an effective or generated enumeration is not asserted.
- [`Hstar/ContextCancellation.lean`](../Hstar/ContextCancellation.lean):
  uniform retraction contexts decrease successful source computation length
  and restore their payload at one exact witness. Nested round trips and
  identity wrappers are closed cases of the rule used by the main induction.
- [`Hstar/PairHeadState.lean`](../Hstar/PairHeadState.lean) and
  [`Hstar/PairHeadInduction.lean`](../Hstar/PairHeadInduction.lean): correlated
  symbolic states, exact witnesses for generated source states, and induction
  on computation length handling ordinary computation and cancellation with
  pending arguments. One residual retraction step remains conditional.
- [`Hstar/JoinedHeadSpine.lean`](../Hstar/JoinedHeadSpine.lean),
  [`Hstar/ClockedSectionJoin.lean`](../Hstar/ClockedSectionJoin.lean), and
  [`Hstar/PairHeadJoin.lean`](../Hstar/PairHeadJoin.lean): invert a bound by
  two joined head spines, pull back a successful joined-section computation
  at smaller cost, and restore the entire join at one generated witness.
- [`Hstar/DeflationJoin.lean`](../Hstar/DeflationJoin.lean): every definable
  map below I preserves joins; arbitrary admissible retractions preserve
  joins of section outputs, and section-tree source equalities follow.
- [`Hstar/ClockedProjection.lean`](../Hstar/ClockedProjection.lean) and
  [`Hstar/ClockedStrictness.lean`](../Hstar/ClockedStrictness.lean): cancellation
  of an admissible `r (s x)` strictly shortens successful computations;
  strict calls expose their input in a smaller computation. The proof uses
  [`Hstar/CostDemand.lean`](../Hstar/CostDemand.lean),
  [`Hstar/BoundedHeadExact.lean`](../Hstar/BoundedHeadExact.lean), and
  [`Hstar/HeadSpecialization.lean`](../Hstar/HeadSpecialization.lean).
- [`Hstar/HeadSpineInversion.lean`](../Hstar/HeadSpineInversion.lean): inverts
  a uniform bound by the canonical identity spine, including non-normal
  symbolic arguments; the semantic step in the computational measure.
- [`Hstar/ExactDensity.lean`](../Hstar/ExactDensity.lean): every observation
  of an original generated pair has an exact generated witness; exact
  callback reconstruction is equivalent to ordinary original completeness.
- [`Hstar/CallbackObservations.lean`](../Hstar/CallbackObservations.lean):
  successful finite callbacks are equivalent to full original completeness;
  exact successful witnesses suffice to define A.
- [`Hstar/ExactCallbackInduction.lean`](../Hstar/ExactCallbackInduction.lean):
  eliminates root binders and reduces exact reconstruction to the residual
  retraction heads. [`Hstar/BohmTopSubstitution.lean`](../Hstar/BohmTopSubstitution.lean)
  supplies the normal, weight-decreasing substitution.
- [`Hstar/ExactArityClashes.lean`](../Hstar/ExactArityClashes.lean) and
  [`Hstar/SectionTrees.lean`](../Hstar/SectionTrees.lean): exact arity witnesses
  and joint pullback of finite joins of section results, under a continuation
  sharing the same pair.
- [`Hstar/CallbackReconstruction.lean`](../Hstar/CallbackReconstruction.lean):
  equivalent reconstruction frontier using finite normal callbacks, with
  one shared source pair; basic head cases and join closure.
- [`Hstar/ExactCallbacks.lean`](../Hstar/ExactCallbacks.lean) and
  [`Hstar/ExactStrictness.lean`](../Hstar/ExactStrictness.lean): exact generated
  witnesses for section heads and every finite callback accepted at DIV/BOT;
  correlated cancellation under arbitrary monotone continuations.
- [`Hstar/EtaProjections.lean`](../Hstar/EtaProjections.lean): finite projection
  factorization, idempotence of all definable maps below I, and composition
  as their greatest common lower bound.
- [`Hstar/CoordinateJoins.lean`](../Hstar/CoordinateJoins.lean) and
  [`Hstar/BohmRenamedSpineMeet.lean`](../Hstar/BohmRenamedSpineMeet.lean): joint
  reconstruction of I and an arbitrary finite coordinate map, including
  duplicated and unused coordinates. Only fixed coordinates survive in a
  shared section; a generated TOP/BOT mask covers the whole pair.
- [`Hstar/BohmEta.lean`](../Hstar/BohmEta.lean) and
  [`Hstar/BohmSpineMeet.lean`](../Hstar/BohmSpineMeet.lean): variable application,
  eta expansion, and shared-environment merging of head-spine comparisons.
- [`Hstar/ExchangeJoin.lean`](../Hstar/ExchangeJoin.lean): greatest common lower
  bound of I and C and joint A coverage for every admissible `(I ⊔ C,s)`.

- [`Hstar/PairClosure.lean`](../Hstar/PairClosure.lean): finite SKJ pair
  enumeration for a specified seed list, exact also against completed bounds.
- [`Hstar/ExtendedPairs.lean`](../Hstar/ExtendedPairs.lean): the sound finite
  extension adding K/push and the maximal evaluation-at-I pair; the old
  candidate is below it, and both component join invariants are retained.
- [`Hstar/BohmNaryEta.lean`](../Hstar/BohmNaryEta.lean): finite eta expansion
  and comparison at arbitrary arity.
- [`Hstar/ArgumentMasks.lean`](../Hstar/ArgumentMasks.lean): generated
  adjunctions for partial coordinate masks, with TOP/BOT in omitted slots.
- [`Hstar/ExtendedFirstOrder.lean`](../Hstar/ExtendedFirstOrder.lean): full
  first-order single-head coverage, including unused binders.

- [`Hstar/PairReconstruction.lean`](../Hstar/PairReconstruction.lean): exact
  head-probe reconstruction obligation for A, closure of coverage under the
  pair operations, and conditional coverage of adjoint evaluation classes.
- [`Hstar/ConjugationCompleteness.lean`](../Hstar/ConjugationCompleteness.lean):
  all admissible conjugations are covered by the old generated family;
  their completed supremum is SEMI applied to the middle function.
- [`Hstar/ArityAdjoints.lean`](../Hstar/ArityAdjoints.lean): the adjunction
  `K ⊣ push` and a counterexample to discarding lifted-witness constraints.
- [`Hstar/BohmStrictness.lean`](../Hstar/BohmStrictness.lean): exact head
  classification of strict finite normal trees and its admissibility consequence.
- [`Hstar/BohmRigidity.lean`](../Hstar/BohmRigidity.lean),
  [`Hstar/BohmKillingWitness.lean`](../Hstar/BohmKillingWitness.lean), and
  [`Hstar/RobustHead.lean`](../Hstar/RobustHead.lean): rigid-head detection,
  uniform bottom probes, explicit converging killing witnesses, and one
  shared head-position certificate for every nonbottom concrete behavior.
- [`Hstar/BohmRobustness.lean`](../Hstar/BohmRobustness.lean),
  [`Hstar/BohmStrictCallbacks.lean`](../Hstar/BohmStrictCallbacks.lean), and
  [`Hstar/RobustContextExamples.lean`](../Hstar/RobustContextExamples.lean):
  decidable robustness of finite TOP-free strict contexts with one hole
  occurrence per path, exact counterexamples, and the single-branch
  corollary. See [the characterization](robust-strict-contexts.md).
- [`Hstar/GenericHeadTests.lean`](../Hstar/GenericHeadTests.lean),
  [`Hstar/ShapeWitnesses.lean`](../Hstar/ShapeWitnesses.lean), and
  [`Hstar/RuntimeShapes.lean`](../Hstar/RuntimeShapes.lean): exact generic
  head tests for shape-relative multi-hole robustness, finite same-shape
  counterexamples, and divergence under every shape assignment when the
  symbolic program has no head. The original bare-opaque test is validated
  using a separate template that retains binder dependence.
- [`Hstar/RuntimeShapeSource.lean`](../Hstar/RuntimeShapeSource.lean),
  [`Hstar/GenericHeadEvaluation.lean`](../Hstar/GenericHeadEvaluation.lean),
  and [`Hstar/RuntimeShapeExamples.lean`](../Hstar/RuntimeShapeExamples.lean):
  source-compiler bridges, a bounded symbolic evaluator with proved
  certificates, and checked multi-hole chain examples.
- [`Hstar/ConjunctionMany.lean`](../Hstar/ConjunctionMany.lean): exact finite-family
  conjunction characterization when each class contains divergence and a
  convergent member; all but at most one class must be uniformly killable.
- [`Hstar/ConjunctionBounds.lean`](../Hstar/ConjunctionBounds.lean): finite greatest
  killable bounds, common non-TOP upper-bound characterization, and a checked
  counterexample to identity extraction by a fixed argument list.
- [`Hstar/ConjunctionSplitting.lean`](../Hstar/ConjunctionSplitting.lean): exact
  binary convergence-conjunction characterization for classes containing divergence,
  with an explicit finite splitter whenever one class is uniformly killable.
  See [conjunction splitting](conjunction-splitting.md).
- [`Hstar/JointStrictness.lean`](../Hstar/JointStrictness.lean) and
  [`Hstar/RuntimeAdditivity.lean`](../Hstar/RuntimeAdditivity.lean): uniform
  strictness in every independent hole forces divergence with two or more
  holes; source occurrence counting does not imply additivity, with a
  checked strict counterexample and a sufficient function-position grammar.
- [`Hstar/NonlinearReconstruction.lean`](../Hstar/NonlinearReconstruction.lean):
  the self-application/constant-section stress family and an explicit generated
  witness for a nonlinear source observation.
- [`Hstar/PermutationReconstruction.lean`](../Hstar/PermutationReconstruction.lean),
  [`Hstar/StructuralReconstruction.lean`](../Hstar/StructuralReconstruction.lean),
  and [`Hstar/FirstOrderReconstruction.lean`](../Hstar/FirstOrderReconstruction.lean):
  complete coverage of head maps passing variables, BOT, and TOP, with
  arbitrary duplication and permutation and no unused binders.

- [`Hstar/Syntax.lean`](../Hstar/Syntax.lean): finite closed SKJ terms, with identity
  and binary join expressed using the generators.
- [`Hstar/Reduction.lean`](../Hstar/Reduction.lean): contextual S/K reduction,
  its reflexive transitive closure, application congruence, and a proof that
  `I x` reduces to `x`.
- [`Hstar/Abstraction.lean`](../Hstar/Abstraction.lean): scoped open expressions
  and bracket abstraction, with a proof that applying an abstraction computes
  substitution.
- [`Hstar/Combinators.lean`](../Hstar/Combinators.lean): derived B, C, W,
  composition, and Church pairs, with verified application laws.
- [`Hstar/FixedPoint.lean`](../Hstar/FixedPoint.lean): a finite SK fixed-point
  combinator with proved unfolding and finite iteration laws. Operational
  leastness is proved in `LeastFixedPoint.lean`.
- [`Hstar/Closure.lean`](../Hstar/Closure.lean): the corrected closure and
  intersection constructions for monotone maps on a complete lattice, using
  Mathlib. Concrete operational counterparts are in `DefinableClosure.lean`; see the
  [closure proof notes](closures.md).
- [`Hstar/ClosureCounterexample.lean`](../Hstar/ClosureCounterexample.lean):
  a Scott-continuous powerset counterexample showing that reversing the
  closure recursion changes its meaning.
- [`Hstar/Algebra.lean`](../Hstar/Algebra.lean): explicit algebraic hypotheses,
  interpretation of SKJ syntax, and soundness of reduction and abstraction.
- [`Hstar/CandidatePairs.lean`](../Hstar/CandidatePairs.lean): conditional
  soundness of the candidate's elementary pair operations and a proof that
  its copy/join base pair must be oriented `(copy, joinArgs)`.
- [`Hstar/Observation.lean`](../Hstar/Observation.lean): finite head observations,
  TOP-probe sufficiency, and the two possible trace profiles in the DIV
  specification. The finite DIV implementation is proved in `Div.lean`.
- [`Hstar/Contextual.lean`](../Hstar/Contextual.lean): contextual comparison,
  genericity, and characterizations of bottom and universally successful terms.
- [`Hstar/Computation.lean`](../Hstar/Computation.lean): bounded head observations
  and soundness of S/K computation in every context.
- [`Hstar/Behavior.lean`](../Hstar/Behavior.lean): the concrete observational
  quotient, with its nontrivial bounded join order and S/K interpretation.
- [`Hstar/Solvability.lean`](../Hstar/Solvability.lean): the solvability-trace
  context lemma, order extensionality, and the concrete ordered algebra instance.
- [`Hstar/Constants.lean`](../Hstar/Constants.lean): finite SKJ definitions of BOT
  and TOP, with proofs eliminating the observation constants from all codes.
- [`Hstar/LeastFixedPoint.lean`](../Hstar/LeastFixedPoint.lean): operational
  leastness of a finite SK fixed-point implementation.
- [`Hstar/DefinableClosure.lean`](../Hstar/DefinableClosure.lean): a finite SKJ
  implementation of the corrected closure V in the concrete observations.
- [`Hstar/Div.lean`](../Hstar/Div.lean): the independent DIV definability theorem,
  including the proof that its fixed points are exactly BOT and TOP.
- [`Hstar/FixedPointApproximation.lean`](../Hstar/FixedPointApproximation.lean):
  finite unfolding approximation in every observation context.
- [`Hstar/Separation.lean`](../Hstar/Separation.lean): finite trace witnesses for
  failed comparisons, including the comparison with I needed for SEMI.
- [`Hstar/LambdaKappa.lean`](../Hstar/LambdaKappa.lean): scoped lambda-kappa source
  syntax, finite SKJ compilation, and a grammar of finite normal approximants.
- [`Hstar/LambdaSubstitution.lean`](../Hstar/LambdaSubstitution.lean): source
  renaming, substitution, and semantic correctness of beta computation.
- [`Hstar/Bohm.lean`](../Hstar/Bohm.lean): finite Böhm trees and sound finite
  normalization with joins throughout. Observational coverage is proved
  separately in `BohmCover.lean`.
- [`Hstar/HeadCheck.lean`](../Hstar/HeadCheck.lean): finite raise/lower and
  pull/push checks that preserve BOT and I.
- [`Hstar/HeadCheckArity.lean`](../Hstar/HeadCheckArity.lean): detection of too
  many or too few arguments at every finite depth, and outward error bubbling.
- [`Hstar/PairEnumeration.lean`](../Hstar/PairEnumeration.lean): a finite recursive
  pair aggregate, with exact finite-list unfolding and supremum proofs.
- [`Hstar/GeneratedPairs.lean`](../Hstar/GeneratedPairs.lean): admissibility of
  every generated pair and the soundness half of the candidate for A.
- [`Hstar/SemiCandidate.lean`](../Hstar/SemiCandidate.lean): an independent finite
  SEMI candidate fixing BOT, I, and TOP. Its full fixed-point classification
  is proved in `Semi.lean`.
- [`Hstar/SemiJoin.lean`](../Hstar/SemiJoin.lean): binary-join preservation of
  the generated pairs and the SEMI candidate.
- [`Hstar/HeadExposure.lean`](../Hstar/HeadExposure.lean): symbolic replay of
  successful head computations and a uniform finite head-skeleton bound.
- [`Hstar/SemiRepair.lean`](../Hstar/SemiRepair.lean): every nonbottom input is
  raised above I; every nonbottom input below I is repaired exactly to I.
- [`Hstar/ObservationCompletion.lean`](../Hstar/ObservationCompletion.lean):
  the complete observation order, its embedding, fixed-point supremum
  preservation, and soundness against arbitrary completed upper bounds.
- [`Hstar/ObservationContinuity.lean`](../Hstar/ObservationContinuity.lean):
  every successful context observation of a directed profile cover already
  succeeds on one family member, including duplicated occurrences.
- [`Hstar/HeadReplay.lean`](../Hstar/HeadReplay.lean): replay under arbitrary
  arguments, retaining the successful residual computation and its fuel bound.
- [`Hstar/HeadReadback.lean`](../Hstar/HeadReadback.lean): finite closed head forms
  below the source that preserve any specified solvability observation.
- [`Hstar/BohmApproximation.lean`](../Hstar/BohmApproximation.lean): directedness
  of finite normal approximants and reduction of context approximation to
  head coverage, supplied by `BohmCover.lean`.
- [`Hstar/AdjointPairs.lean`](../Hstar/AdjointPairs.lean): greatest admissible
  partners for the adjoint seeds, preserved by the pair operations.
- [`Hstar/StrictPairCompleteness.lean`](../Hstar/StrictPairCompleteness.lean):
  continuity proves that BOT is the only admissible section for DIV, completing
  the cases with either component fixed to an elementary seed.
- [`Hstar/FiniteDemand.lean`](../Hstar/FiniteDemand.lean): finite demands that
  permit related argument replacements and measure the source computation.
- [`Hstar/BoundedHead.lean`](../Hstar/BoundedHead.lean): finite symbolic head
  exploration, retaining successful computations and their unknown stack tail.
- [`Hstar/NormalReadback.lean`](../Hstar/NormalReadback.lean): normal trees below
  the source that retain every demand at their source index.
- [`Hstar/BohmCover.lean`](../Hstar/BohmCover.lean): observational Böhm
  approximation in every context and order density of finite normal trees.
- [`Hstar/PairApproximation.lean`](../Hstar/PairApproximation.lean): the checked
  equivalence between completeness for arbitrary pairs and finite normal pairs.
- [`Hstar/PairJoinObstruction.lean`](../Hstar/PairJoinObstruction.lean):
  counterexamples to distributing Church pairs over joins and to greatest
  admissible sections for all retractions.
- [`Hstar/ContinuationPairs.lean`](../Hstar/ContinuationPairs.lean): sound
  continuation moves, stronger exact sections using the SEMI candidate, and
  a conditional greatest-partner theorem, discharged in `Semi.lean`.
- [`Hstar/ContinuationClosure.lean`](../Hstar/ContinuationClosure.lean): a finite
  exact pair combining all n-ary continuation retractions with one shared section.
- [`Hstar/ContinuationCoverage.lean`](../Hstar/ContinuationCoverage.lean): an exact
  continuation retraction outside the entire tuple-arity closure, and a sound
  nesting operation that can fail to preserve joins of its inputs.
- [`Hstar/ContinuationSaturation.lean`](../Hstar/ContinuationSaturation.lean): one
  finite exact pair covering generated-pair queries, all tuple arities, nested
  extraction, and joins, with the continuation section shared throughout.
- [`Hstar/SemiSeparation.lean`](../Hstar/SemiSeparation.lean): generated clash
  witnesses lift through function arguments and results; finite-tree clashes
  suffice for full SEMI raise.
- [`Hstar/TypeClashes.lean`](../Hstar/TypeClashes.lean): uniform exact generated
  witnesses for the annotation's atom/atom and atom/arrow clashes, including
  repeated occurrences of the compared atom inside the arrow type.
- [`Hstar/EtaErrors.lean`](../Hstar/EtaErrors.lean): all finite eta-shaped error
  patterns have finite SKJ definitions and generated SEMI clash witnesses,
  at arbitrary finite argument positions.
- [`Hstar/BohmRename.lean`](../Hstar/BohmRename.lean) and
  [`Hstar/EtaCompare.lean`](../Hstar/EtaCompare.lean): scoped renaming and a finite
  eta comparison with proved soundness under every environment.
- [`Hstar/ProbeTags.lean`](../Hstar/ProbeTags.lean) and
  [`Hstar/EtaScope.lean`](../Hstar/EtaScope.lean): finite type probes and scope
  invariants preserving the identity of shared variables.
- [`Hstar/EtaDecoration.lean`](../Hstar/EtaDecoration.lean) and
  [`Hstar/EtaExtraction.lean`](../Hstar/EtaExtraction.lean): every failed finite
  comparison with I yields one exact generated clash assignment.
- [`Hstar/Semi.lean`](../Hstar/Semi.lean): independent SEMI definability, its full
  range and fixed-point classification, and the greatest admissible section
  of evaluation at I.
- [`Hstar/PairAggregate.lean`](../Hstar/PairAggregate.lean): join preservation
  of the aggregate in its callback, while its outputs can be arbitrary functions.
- [`Hstar/QuotedPairs.lean`](../Hstar/QuotedPairs.lean): a computable certificate
  language that joins retractions when their quoted sections match. A verified
  SKJ interpreter for the entire quoted enumeration is still outstanding.
- [`Hstar.lean`](../Hstar.lean): library entry point; import new modules here so
  `lake build` checks them.
- [`lakefile.toml`](../lakefile.toml): library configuration, with implicit free
  variables disabled and warnings treated as errors.


- `TreeCode`, `TreeDecorationCode`, and `TreeNormalizationCode`: scoped finite
  syntax decoders and exact certificate round trips.
- `CheckedPair`: total certificate admission checker with proved soundness,
  coverage, and `A_eq_sSup_checkedTrees`; its tree-program realizer remains.

- `TreeSyntax`, `TreeFunctions`, `TreeDispatch`, and `TreeOptionProgram`: checked
  scope operations, total program realizers, finite dispatch, and option sequencing.
- `ProjectionTreeProgram`: actual finite recursive parser with a finite execution
  and exact agreement with `getProjection` on every finite input.

- `BoundedNatTreeProgram` and `ProgramTreeProgram`: compiled variable-bound
  checking and exact scoped cut-program parsing, including binders and cuts.

- `TreeListProgram` and `SyntaxListTreeProgram`: an explicit parameterized
  recursive list parser, instantiated for projection and scoped program lists.
- `TreeParserBuilders`: checked tree views, tuple construction, and syntactic
  guards used by certificate validation.

- `TreeRelationListProgram`: an explicit checker for indexed lists of
  certificates; validates all three list shapes and calls a declared element checker.

- `DecorationTreeProgram` and `DecorationListTreeProgram`: finite recursive
  refinement checkers, exactly matching the typed decoration decoders on
  valid declared source/target syntax; executions are proved on arbitrary raw codes.

- `ShiftTreeProgram` and `ReplaceTreeProgram`: actual compiled capture-avoiding
  syntax operations, including exact agreement with `CutProgram.substZero` for
  beta-certificate checking; lambda and kappa depth changes are distinguished.

- `ProjectionCompositionTreeProgram` and `CertificateTreeOperations`: exact
  finite projection composition/folding, source application and cut-chain construction,
  ignored-argument masks, list shape/length operations, and syntactic zero guards.

- `NormalizationTreeProgram`: concrete single/list normalization-certificate
  protocol and all 13 rule clauses, with exact total execution agreeing with
  the typed decoders. Termination follows certificate size while source
  syntax and binding scope may change.

- `OptimizedAbstraction`: elimination of unused bound variables and K/B/C/S
  bracket abstraction, with correctness in every combinatory algebra. The
  finite tree-program compiler uses this implementation.

- `ScopedExpr`: finite scoped lambda and Scott case-analysis builders for the
  existing SKJ expressions, using compact verified abstraction.
- `QuotedProjectionEvaluation` and `QuotedProgramEvaluation`: direct finite
  interpreters for projection and de Bruijn/kappa quotations, with correctness
  under arbitrary represented environments.
- `QuotedPairDescriptor`: interpretation of compact masked pair descriptors,
  exact agreement with the host checker, and final A witness assembly from
  an actual realization of the remaining checked-descriptor algorithm.

- `BohmTreeCode` and `BohmWeightTreeProgram`: finite normal-tree/list codes
  and a verified Scott-numeral weight computation for comparison fuel.
- `IndexRenamingCode`, `BohmRenamingTreeProgram`, and
  `BohmVariableApplicationProgram`: executable finite index maps, renaming
  under lambda/kappa, and exact normal application to a variable. These
  supply the binding operations required by projection normalization.

- `ProjectionNormalizerTreeProgram`: one four-mode recursive program with
  exact executions for every finite projection cut, projected neutral spine,
  variable mask, and argument mask. This implements the normalizer used in
  the checked pair's composite, without a general normalization oracle.

- `ExecutableDecorationCode` and `ExecutableNormalizationCode`: checked
  certificate encodings retaining the constructor operands needed for
  execution. Existing validator realizers now return these codes exactly.
- `DecorationRootTreeProgram`, `DecorationRenamingTreeProgram`, and
  `DecorationCompositionTreeProgram`: exact root-mask decomposition,
  finite-map renaming, and composition of checked decorations/lists.

- `DecorationSubstitutionTreeProgram`: typed finite substitution objects,
  shared replacement data, binder lifts, and verified capture-avoiding
  substitution on checked decorations, including the exact beta instance.

- `DecorationListOperationsTreeProgram`: exact application/chain operations,
  length, and prefix removal for checked decoration lists, supplying the
  list manipulations used by ignored-prefix normalization.

- `IgnoredNormalTreePrograms`: executable projection flags, residual
  codomains, ignored normal prefixes, subtraction, and ignored-prefix cuts.
- `NormalizationWork`: typed finite work items and a pure-tree equation for
  projected application, used by certificate execution.
- `NormalizationExecutionTreeProgram`: all certificate-execution clauses;
  projected work resolution is verified from child-certificate execution.
  The single/list certificate induction remains an explicit obligation.
