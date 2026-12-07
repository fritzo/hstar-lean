# Module guide

This index describes the checked library. For the main results and current
research frontier, see [the README](../README.md) and [proof plan](proof-plan.md).
The library entry point `Hstar.lean` imports every proof module.
[The generated module index](module-index.md) lists every module in
dependency order with its one-line summary.
For the basic type layers and planned additions, see [basic-types.md](basic-types.md).
For the three equivalent descriptions of A and the logical form of its
specification, see [A characterizations](a-characterizations.md).

- [`SeededFixedPoint.lean`](../Hstar/SeededFixedPoint.lean) proves seeded
  stabilization, finite observation from seeds, and static-argument recursion.
  [`ClosedHeadSearch.lean`](../Hstar/ClosedHeadSearch.lean) proves closed head
  reachability and the convergence bridge for compiled lambda terms.
  [`ClosedHeadLoops.lean`](../Hstar/ClosedHeadLoops.lean) checks deterministic
  growing loops.
- [`Archive/GenericABindRecursion.lean`](../Hstar/Archive/GenericABindRecursion.lean) lifts
  recursion laws to contextual equations of extended terms.
- [`Archive/GenericABindSqueeze.lean`](../Hstar/Archive/GenericABindSqueeze.lean) checks the
  three-pair and copy squeezes. [`Archive/GenericABindScopedRetraction.lean`](../Hstar/Archive/GenericABindScopedRetraction.lean)
  extends the [closed-operand equation](../Hstar/GenericABind/ClosedRetraction.lean)
  to operands whose variables are bound outside the rewritten pair binder.
  See the [reduction laws](reduction-laws.md).
- [`Archive/ABinderAudit.lean`](../Hstar/Archive/ABinderAudit.lean): independent A binders
  commute; unrestricted coherent rejection and recursion placement fail.
- [`A/BindBoxes.lean`](../Hstar/A/BindBoxes.lean): exact box pairs, a shared
  box approximation of `⟨r TOP, s BOT⟩`, and strict incompleteness of boxes
  for A. [`A/BindFieldBoxes.lean`](../Hstar/A/BindFieldBoxes.lean) retains
  section arguments for safe forwarding tests.
- [`A/ConstructorProbes.lean`](../Hstar/A/ConstructorProbes.lean) proves the width-indexed
  forwarding tests safe for any recursive argument below A, and proves
  that the width instances of a behavior suffice to majorize A.
  [`A/ConstructorProgram.lean`](../Hstar/A/ConstructorProgram.lean) compiles the
  telescope loop to finite SKJ and proves equality with the specified A.
  `A_le_embed_of_packed` is the same bound for any section packing.
- [`A/BindPacking.lean`](../Hstar/A/BindPacking.lean): the `Packing` interface
  of width-indexed sections and rejection tests used by the head replay;
  the flat field boxes are the default instance, rejecting by arity tests.
- [`A/SimplePacking.lean`](../Hstar/A/SimplePacking.lean): nested sections
  `sec (n + 1) x y = sec n ⟨x, y⟩` as a packing.
  [`A/Simple.lean`](../Hstar/A/Simple.lean): the one-seed recursive term
  with the type-raising seed, its width bounds, soundness, completeness,
  and `term_eq_A`.
- [`A/SimpleIdentity.lean`](../Hstar/A/SimpleIdentity.lean): the canonical
  identity-seeded recursive term, its packing with a decoding rejection
  test, `term_eq_A`, and the basis `A_eq_iSup_widths`.
- [`A/Basis.lean`](../Hstar/A/Basis.lean): consequences of the identity-seeded
  term: the width basis and head rule over it, closure of admissible pairs
  under widening, and the hypothesis-free fixed-point form
  `ASpecFix` of the Horn specification.
- [`GenericABind.lean`](../Hstar/GenericABind.lean): locally nameless head
  machine with finite structural forwarding defects.
  [`GenericABind/Pure.lean`](../Hstar/GenericABind/Pure.lean) checks the SKJ
  fragment. [`GenericABind/Counterexamples.lean`](../Hstar/GenericABind/Counterexamples.lean)
  checks failures of applicative comparison inside live pairs and of
  contextual mismatch rewriting. See the [generic-pair audit](generic-abind-audit.md).
  [`GenericABind/FreshSection.lean`](../Hstar/GenericABind/FreshSection.lean)
  checks the exact nominal test for a forwarding defect.
  [`Archive/GenericABindForwarding.lean`](../Hstar/Archive/GenericABindForwarding.lean)
  realizes a defect with the concrete SEMI program and one exact assignment.
- [`GenericABind/Dominance.lean`](../Hstar/GenericABind/Dominance.lean):
  reduces single-binder dominance to the balanced retraction step.
  [`Archive/GenericABindDischarge.lean`](../Hstar/Archive/GenericABindDischarge.lean)
  checks head discharge for pure callbacks and pending arguments.
  [`Archive/GenericABindHorn.lean`](../Hstar/Archive/GenericABindHorn.lean) checks the
  upper bound and composition law with pure pending arguments.
  [`Archive/GenericABindPayloadCoverage.lean`](../Hstar/Archive/GenericABindPayloadCoverage.lean)
  gives a sufficient condition for balanced retraction in terms of finite
  symbolic coverage.
- [`GenericABind/Assigned.lean`](../Hstar/GenericABind/Assigned.lean):
  finite dynamic choices preserve concrete observations of extended terms.
  [`GenericABind/AssignedLaws.lean`](../Hstar/GenericABind/AssignedLaws.lean)
  derives contextual discharge and forwarding from assigned dominance.
- [`GenericABind/DynamicHead.lean`](../Hstar/GenericABind/DynamicHead.lean):
  all dynamic SKJA head cases up to balanced retraction.
  [`Archive/GenericABindPayloadComposition.lean`](../Hstar/Archive/GenericABindPayloadComposition.lean)
  composes covers through finite constructor choices and nested retractions.
- [`Archive/GenericABindPureForwarding.lean`](../Hstar/Archive/GenericABindPureForwarding.lean):
  exact concrete forwarding comparison and per-probe payload coverage
  for retraction-free symbolic programs.
- [`GenericABind/Complete.lean`](../Hstar/GenericABind/Complete.lean):
  unconditional dominance for flat callbacks.
  [`GenericABind/Basis.lean`](../Hstar/GenericABind/Basis.lean) uses the
  corresponding finite replay to prove density of the packed, safe, and
  exact families directly in the completion.
  [`GenericABind/ConcreteAdequacy.lean`](../Hstar/GenericABind/ConcreteAdequacy.lean)
  proves closed SKJA adequacy for the canonical term.
  [`Archive/GenericABindCharacterization.lean`](../Hstar/Archive/GenericABindCharacterization.lean)
  gives the operational characterization.
  [`UnionDemand.lean`](../Hstar/UnionDemand.lean) replays bounded probes
  through a virtual choice, and [`UnionProjection.lean`](../Hstar/UnionProjection.lean)
  projects an admissible retraction call onto one strictly cheaper payload.
- [`GenericABind/FullAdequacy.lean`](../Hstar/GenericABind/FullAdequacy.lean):
  dynamic dominance for all extended syntax and atom-free adequacy.
  [`GenericABind/ContextualLaws.lean`](../Hstar/GenericABind/ContextualLaws.lean)
  checks order preservation, discharge, forwarding, and the Horn laws.
  [`GenericABind/RetractionOrder.lean`](../Hstar/GenericABind/RetractionOrder.lean)
  checks the retraction's join law, cross-name mismatch, and the extreme
  cases of its contextual infimum.
  [`Archive/GenericABindInfimum.lean`](../Hstar/Archive/GenericABindInfimum.lean) proves
  the closed unit, pointwise adjunction, and contextual infimum, and
  [`GenericABind/ReducerLaws.lean`](../Hstar/GenericABind/ReducerLaws.lean)
  checks binder equations and refutes the single-pair head grammar.
- [`GenericABind/Reducer.lean`](../Hstar/GenericABind/Reducer.lean): executable
  reusable steps with contextual readback equality.
  [`GenericABind/FastPaths.lean`](../Hstar/GenericABind/FastPaths.lean)
  checks matching spines and substitution-stable mismatch.
  [`GenericABind/Search.lean`](../Hstar/GenericABind/Search.lean)
  checks bounded exposure and forwarding search.
  [`GenericABind/SectionTop.lean`](../Hstar/GenericABind/SectionTop.lean)
  proves the live section-of-TOP equation.
  [`Counterexamples/GenericABindClosedInstances.lean`](../Hstar/Counterexamples/GenericABindClosedInstances.lean)
  refutes the closed-instance principle.
  [`GenericABind/ScopedReadback.lean`](../Hstar/GenericABind/ScopedReadback.lean)
  checks the lower readback of a selected head branch and the local
  comparison for a marked unit call reached during inspection.
  [`GenericABind/UnitContext.lean`](../Hstar/GenericABind/UnitContext.lean)
  equates the open unit with a closed comparison of the two functions.
  [`Archive/GenericABindTraces.lean`](../Hstar/Archive/GenericABindTraces.lean) gives exact
  nominal trace inclusion and the shared-pair restatement of the open unit.
  [`GenericABind/OpenUnit.lean`](../Hstar/GenericABind/OpenUnit.lean) proves
  the open unit and the Galois insertion for open terms. It uses marked
  programs ([`Marked.lean`](../Hstar/GenericABind/Marked.lean)), stacks of
  inspection frames ([`Frames.lean`](../Hstar/GenericABind/Frames.lean)),
  forwarding defects in reopened readbacks
  ([`FrameForwarding.lean`](../Hstar/GenericABind/FrameForwarding.lean)), and
  the case lemmas in `OpenUnitSteps`, `OpenUnitCases` and `OpenUnitInspect`.
- [`Archive/GenericABindInspection.lean`](../Hstar/Archive/GenericABindInspection.lean)
  checks stable rejection and counts both peeled and residual lambdas
  after sealing.
  [`Counterexamples/GenericABindInspectionLimit.lean`](../Hstar/Counterexamples/GenericABindInspectionLimit.lean)
  refutes finite matching readback by a recursive operand with unboundedly
  many matching responses.
  [`Archive/GenericABindSealedReadback.lean`](../Hstar/Archive/GenericABindSealedReadback.lean)
  derives an unsealed matching spine from a bare section returned by the
  reusable reducer.
- [`Polynomial/HeadRepair.lean`](../Hstar/Polynomial/HeadRepair.lean): finite
  polynomial repair for closed head normal forms with program payloads.
  [`A/ClosureCriteria.lean`](../Hstar/A/ClosureCriteria.lean) proves raw
  closure from admissible instance absorption or directed closure instances.
- [`A/GeneratorCharacterization.lean`](../Hstar/A/GeneratorCharacterization.lean)
  characterizes raw closure by finite coexistence of width instances in
  observations. The additive case needs only mixed pairwise absorption.
  [`Counterexamples/AGeneratorComposition.lean`](../Hstar/Counterexamples/AGeneratorComposition.lean)
  shows exact composition of instances and an extensive identity instance
  can hold even when the raw cast fails idempotence.
- [`A/GeneratorComplexity.lean`](../Hstar/A/GeneratorComplexity.lean)
  proves computable reductions between generator closure and totality of
  partial recursive programs in both directions.
- [`GenericABind/Approximation.lean`](../Hstar/GenericABind/Approximation.lean):
  one exact SKJ pair per name in a complete successful head derivation.
  [`GenericABind/Semantics.lean`](../Hstar/GenericABind/Semantics.lean)
  parameterizes the denotation by its binder for use in replay.
  [`GenericABind/Soundness.lean`](../Hstar/GenericABind/Soundness.lean) checks
  the generic-to-concrete direction of closed SKJA convergence.
  [`A/BindLocalBounds.lean`](../Hstar/A/BindLocalBounds.lean) gives concrete
  discharge, the balanced SEMI upper bound, and trace separation for
  arbitrary admissible retractions.
- [`Archive/AFusionSyntax.lean`](../Hstar/Archive/AFusionSyntax.lean): a total recognizer
  for a sandwich grammar, preservation under copying beta steps, and a
  finite compiled fusion function.
- [`Archive/JoinContexts.lean`](../Hstar/Archive/JoinContexts.lean): a compiled one-hole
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
- [`Archive/SearchSudokuPattern.lean`](../Hstar/Archive/SearchSudokuPattern.lean): an exact
  ten-argument peer check and arbitrary nested choice/check path certificates,
  with exact digit execution and compiled finite pruning.
- [`Archive/PairUniversalAdditivity.lean`](../Hstar/Archive/PairUniversalAdditivity.lean):
  universal pair additivity exactly when the join collapses to the pair of
  joined fields.
- [`Archive/AIndexedRewriting.lean`](../Hstar/Archive/AIndexedRewriting.lean): termination,
  confluence, and normal forms for restricted indexed R/S word rules.
- [`PureRange.lean`](../Hstar/PureRange.lean) and
  [`Bohm/Out.lean`](../Hstar/Bohm/Out.lean) prove the pure range property
  with arbitrary SKJ observations and either pure or SKJ inputs.
- [`Polynomial/Inhabitants.lean`](../Hstar/Polynomial/Inhabitants.lean) and
  [`Archive/PolynomialDisambiguation.lean`](../Hstar/Archive/PolynomialDisambiguation.lean)
  prove fixed-point density, the nullary count, and uniform exact casts.
- [`Church/NumeralData.lean`](../Hstar/Church/NumeralData.lean) gives exact
  diagonal rejection and reduces Church closure plus data correctness to
  finite output coverage. [`Archive/ChurchNumeralRounding.lean`](../Hstar/Archive/ChurchNumeralRounding.lean)
  checks exact repair for finite applicative bodies.
  [`Church/TreeRepair.lean`](../Hstar/Church/TreeRepair.lean) extends exact
  repair to every closed finite Böhm source, proves output coverage,
  and classifies all raw Church fixed points by finite partial trees.
  [`Church/NumeralJoins.lean`](../Hstar/Church/NumeralJoins.lean) refutes
  the coverage claim restricted to top-level joins of join-free trees.
- [`PaperExamples.lean`](../Hstar/PaperExamples.lean) checks the SEMI case
  split, Boolean negation, nonstrict rejection, and binder computations.
- [`TestingLogic.lean`](../Hstar/TestingLogic.lean): propositions as
  SEMI-valued tests. `TEST = I -> SEMI` is a closure, the connectives `or`,
  `and` and guards have exact truth tables, the lattice laws hold, and there
  is no negation. [`Archive/TestingLogicComplexity.lean`](../Hstar/Archive/TestingLogicComplexity.lean)
  shows that passing a test is neither r.e. nor co-r.e. See
  [testing-logic.md](testing-logic.md).
- [`CompletedConstants.lean`](../Hstar/CompletedConstants.lean): terms over
  a constant given by a directed family of definable approximants. Their
  completed semantics is a precongruence, and its order is the contextual
  preorder (`osem_le_iff_contextual`), by finite-observation continuity.
- [`CompletedApplication.lean`](../Hstar/CompletedApplication.lean) defines
  application on the union completion and proves agreement with oracle evaluation.
  [`A/CompletedPairs.lean`](../Hstar/A/CompletedPairs.lean) extends A's supremum
  to all completed admissible pairs.
- [`Quoting.lean`](../Hstar/Quoting.lean): definable `EVAL`, `QAPP` and
  `QUOTE` on free Scott codes, the comonad computation equations, and
  Kleene's recursion theorem. Quoting is intensional: it does not factor
  through behaviors, and `QAPP {EVAL} (QUOTE c) = c` fails. The flat check
  `CODE`, the closure of one check round `CODE1`, fixes codes and BOT and
  raises TOP and joins of distinct codes to TOP.
  [`ExtensionalCodes.lean`](../Hstar/ExtensionalCodes.lean): codes modulo
  H*, `QT x = quote (termOf x)`, which are flat, proper, decoded by `EVAL`
  and not monotone; TOP strictness of the code operations; and uniform
  garbage showing that `CODE1` is not idempotent.
  [`QLess.lean`](../Hstar/QLess.lean): the oracle `QLESS` as the least
  fixed point of a stratified table step, its reflection law (also on `QT`
  codes), SEMI-valued answers, invariance under `CODE`, and the diagonal
  showing that no unstratified table exists.
  [`OracleTransfer.lean`](../Hstar/OracleTransfer.lean): transfer of H*
  rules to completed constants: instance-wise identities, pointwise
  extensionality, BOT and TOP reflection, Y and V induction, and
  the non-compactness of TOP.
  [`Pomagma/Oracle.lean`](../Hstar/Pomagma/Oracle.lean): the SKJO model of
  the proposed `oracle.theory` rules, one theorem per rule.
  [`Archive/Norm.lean`](../Hstar/Archive/Norm.lean): NORM as a completed constant, and
  the extensional `QAPP_H` and `QUOTE_H` on `QT` codes. See
  [quoting-oracle.md](quoting-oracle.md).
- [`Polynomial/Payloads.lean`](../Hstar/Polynomial/Payloads.lean): finite
  typed-payload maps commute with matching raw casts and yield closures.
- [`Archive/ScottNumeralClosure.lean`](../Hstar/Archive/ScottNumeralClosure.lean): the
  resulting recursive Scott cast is a closure and unfolds without V.

- [`Hstar/A/Reduction.lean`](../Hstar/A/Reduction.lean): binder equations,
  acceptance and rejection contracts, and strict failure of independent
  duplication. [`CastComposition.lean`](../Hstar/CastComposition.lean)
  proves closure range/composition and hereditary arrow laws.
  [`FiniteCastComposition.lean`](../Hstar/FiniteCastComposition.lean) tests
  composition on finite Böhm trees or, given readback, closed typed terms.
  [`A/Join.lean`](../Hstar/A/Join.lean) proves that join-preserving functions
  commute with A, uniformly specializes this to polynomial casts, and proves
  `PROOD A = A`. [`JoinContinuity.lean`](../Hstar/JoinContinuity.lean)
  transports nonempty trace covers through join-preserving application.
  [`Counterexamples/AUpperRewriting.lean`](../Hstar/Counterexamples/AUpperRewriting.lean) refutes confluence
  when cancellation and upper-bound weakening are both allowed;
  [`Counterexamples/DivergenceBiorthogonal.lean`](../Hstar/Counterexamples/DivergenceBiorthogonal.lean)
  refutes divergence-biorthogonal characterization of closure ranges.
  [`Counterexamples/AReductionProbes.lean`](../Hstar/Counterexamples/AReductionProbes.lean) checks the
  incomplete five-seed SEMI rejection menu.
  [`DependentTypeClosure.lean`](../Hstar/DependentTypeClosure.lean) proves
  closure of dependent function types and quantification over V;
  [`Counterexamples/ClosureChurchType.lean`](../Hstar/Counterexamples/ClosureChurchType.lean) constructs a
  nonbottom, nontop nonnumeral inhabitant of the closure-based Church type.
  [`Polynomial/Composition.lean`](../Hstar/Polynomial/Composition.lean)
  checks constructor compatibility and proves that total polynomial casts
  with the same handler count commute and compose to their intersection.
  [`PartialPolynomialTypes.lean`](../Hstar/PartialPolynomialTypes.lean)
  implements absent constructor slots and proves the exact equal-count
  meet rule and all-absent DIV case.
  [`Counterexamples/PolynomialComposition.lean`](../Hstar/Counterexamples/PolynomialComposition.lean)
  refutes unconditional DIV absorption for unequal handler counts.
  See [the reduction conjecture audit](a-reduction-audit.md).
- [`Hstar/Hereditary/CodeCasts.lean`](../Hstar/Hereditary/CodeCasts.lean): code casts
  `CAST c = A (codeGen c)` in the combinator form of Horn rules. The raw
  types DIV, SEMI, BOOOL, BOOX, MAAYBE, SUUM and PROOD are code casts, and
  `CAST ANY = I`. I, K, F, J, CI, B, C, S, W, PAIR, INL, INR and TOP are
  fixed at their simple types for all code terms, so the application rule
  derives inhabitant facts such as `BOOX (CI x) = CI x`. Every code cast
  commutes with A and absorbs into DIV; A at a cast generator is a closure
  literal; and one direction of naturality, `CAST d (e x) <= e (CAST c x)`
  for `e` fixed at `c -> d`, follows from the application rule.
  The reverse direction is false:
  [`Counterexamples/CodeNaturality.lean`](../Hstar/Counterexamples/CodeNaturality.lean)
  takes `e = fun f y => f BOT` at `(a -> a) -> a -> a` and `x = CI TOP`,
  so `e (SEMI x) = TOP` but `SEMI (e x) = BOT`
  (`codeCast_naturality_counterexample`).
- [`SystemF/PairTypes.lean`](../Hstar/SystemF/PairTypes.lean) compiles
  nested pair binders under arrows, proves closure when each quantifier
  binds its result, and checks failure of uncast erasure at a rank-two type.
- [`SystemF.lean`](../Hstar/SystemF.lean) compiles explicitly typed
  polymorphic terms with input casts and proves typing soundness.
  [`SystemF/Types.lean`](../Hstar/SystemF/Types.lean) proves closure and
  type substitution for [the source syntax](../Hstar/SystemF/Syntax.lean).
  [`SystemF/Substitution.lean`](../Hstar/SystemF/Substitution.lean)
  proves simultaneous term and type substitution and both beta and eta laws.
- [`Hereditary/CodeGenericApplication.lean`](../Hstar/Hereditary/CodeGenericApplication.lean)
  proves fixed-point application for codes with any finite number of
  bound variables and unrestricted occurrences of `any`.
- [`Hstar/Hereditary/CodeErasure.lean`](../Hstar/Hereditary/CodeErasure.lean):
  naturality does hold for erasure contexts. A head context commutes with
  A when it commutes with every admissible instance
  (`aConstructor_headContext`). For codes it suffices that each handler
  argument commutes with sections (`IsHandler`), which holds for `I` at
  `VAR`, `K w` at `ANY`, and `K o u` at `a -> h`. The one- and two-handler
  rules `IsHandler.erase_one` and `IsHandler.erase_two` rederive the
  erasure laws of BOOOL, BOOX, MAAYBE, SUUM and PROOD.
- [`Hstar/Hereditary/CodeRejection.lean`](../Hstar/Hereditary/CodeRejection.lean):
  generic rejection. With strict natural handlers, `E x <= I` or
  `CAST c x = TOP` (`IsHandler.reject_one`, `IsHandler.reject_two`), and
  with handlers that also preserve TOP every output is TOP, BOT, or erases
  to I. Lower adjoints `d o u <= I <= u o d` turn the erasure form into
  envelope form: `x <= d`, or `x <= env d e = fun y1 y2 => d y1 | e y2`,
  or the cast is TOP. This gives the new BOOX envelope `x <= CI TOP` and
  rederives the MAAYBE, SUUM and PROOD envelope rules.
- [`Hstar/Pomagma/Rules.lean`](../Hstar/Pomagma/Rules.lean): the original 49
  Pomagma reflection, A-commutation, erasure/rejection, ground, and composition
  rules, with exact partial-signature bridges and shared-slot equations;
  all sixteen specific unequal-handler-count DIV shortcuts are checked.
  SUUM I and unconditional NUUM successor unfolding settle the SKJA gaps
  and refute all four associated comparisons. The 2026-11-23 results
  cover constructor payload rounding for BOOX and SUUM, the BOOX lower
  bound and Y instance, and the NUM invariant for the least fixed point
  of INR.
  See [the complete rule-to-theorem table](pomagma-rules.md).
- [`Hstar/BasicTypes.lean`](../Hstar/BasicTypes.lean): basic type entry point,
  exact A bridges for DIV/SEMI, TOP/I/V rules and finite comparison interfaces.
  See [the rule review guide](types-review.md).
- [`Hstar/TypeExamples.lean`](../Hstar/TypeExamples.lean): checked counterexamples
  to join preservation for narrowed BOOL, BOX, MAYBE, SUM, PROD; the box example distinguishes
  a choice of boxes from a box containing a choice.
- [`Hstar/Polynomial/Erasure.lean`](../Hstar/Polynomial/Erasure.lean): finite
  erasure commutes exactly with every finite Church polynomial cast through
  SEMI; uniform rejection, bottom reflection on arbitrary inputs, and output
  trichotomy, removing the old signature-specific rejection premise.
  [`Polynomial/Types.lean`](../Hstar/Polynomial/Types.lean) constructs its finite
  A generator and proves closure, join preservation, and uniqueness of the
  cast interface.
- [`Hstar/TypeClosure.lean`](../Hstar/TypeClosure.lean): hereditary arrows and
  least prefixed points within closures, with finite implementations.
  [`ClosureTypeCodes.lean`](../Hstar/ClosureTypeCodes.lean) compiles a grammar
  with atoms, arrows, polynomial bindings, and closure-valued recursion.
  [`TypeConstructionExamples.lean`](../Hstar/TypeConstructionExamples.lean)
  identifies all six old A casts, checks new recursive examples, and refutes
  unrestricted A application. See [generic type closures](generic-type-closures.md).
- [`Hstar/Hereditary/Casts.lean`](../Hstar/Hereditary/Casts.lean): finite raw A
  generators for hereditary arrow codes, fixing every finite simply typed
  lambda-join term.
  [`Hereditary/Coverage.lean`](../Hstar/Hereditary/Coverage.lean) extends fixedness
  through typed observation covers and names a general output-density premise
  sufficient for closure.
  [`Church/NumeralCast.lean`](../Hstar/Church/NumeralCast.lean) gives the exact
  Church code, fixes finite and infinite Church values, and checks an
  ill-typed rejection.
  [`Hereditary/Probes.lean`](../Hstar/Hereditary/Probes.lean),
  [`Hereditary/ProbeStacks.lean`](../Hstar/Hereditary/ProbeStacks.lean),
  [`Hereditary/ProbeFrames.lean`](../Hstar/Hereditary/ProbeFrames.lean), and
  [`Hereditary/Forwarding.lean`](../Hstar/Hereditary/Forwarding.lean) construct
  exact ranked pairs detecting arity and forwarding errors under binders.
  [`Hereditary/TypedSpines.lean`](../Hstar/Hereditary/TypedSpines.lean) and
  [`Hereditary/HeadComparison.lean`](../Hstar/Hereditary/HeadComparison.lean)
  compare arbitrary transports against these pairs.
  [`Hereditary/Closure.lean`](../Hstar/Hereditary/Closure.lean) proves finite
  attainment and raw closure for every one-atom simple arrow code.
  [`Archive/ChurchTypeCoverage.lean`](../Hstar/Archive/ChurchTypeCoverage.lean) checks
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
- [`Hstar/Polynomial/Data.lean`](../Hstar/Polynomial/Data.lean): exact constructor
  profile covers and directed coverage through arbitrary program contexts.
- [`Hstar/Unit.lean`](../Hstar/Unit.lean) and [`Hstar/Bool.lean`](../Hstar/Bool.lean):
  exact finite UNIT/BOOL closures, inhabitants, case splits, and comparison rules.
- [`Hstar/TopSequential.lean`](../Hstar/TopSequential.lean) and
  [`Hstar/BoolTables.lean`](../Hstar/BoolTables.lean): sequentiality with TOP as
  error, the exact ten OR tables on BOOL, and parallel-or as the greatest OR.
  See [story lemmas](story-lemmas.md).
- [`Hstar/PureSequential.lean`](../Hstar/PureSequential.lean): a pure binary
  function that diverges at `(BOT, BOT)` is strict in one fixed coordinate.
- [`Hstar/Semi/Wall.lean`](../Hstar/Semi/Wall.lean): comparison with I is
  equivalent to divergence through SEMI and DIV.
- [`Hstar/DataConstructors.lean`](../Hstar/DataConstructors.lean): shared finite
  F, CI (one-field tuple), INL, INR definitions and evaluation laws, independent of their casts.
  [`Archive/HereditaryRepair.lean`](../Hstar/Archive/HereditaryRepair.lean) constructs exact
  finite typed eta-long readbacks with the variable-spine repair in
  [`Hereditary/VariableRepair.lean`](../Hstar/Hereditary/VariableRepair.lean).
  [`Hereditary/Prenex.lean`](../Hstar/Hereditary/Prenex.lean) defines the prenex cast
  over any finite number of independently bound atoms and proves finite
  typed fixedness. [`Hereditary/PrenexSpines.lean`](../Hstar/Hereditary/PrenexSpines.lean)
  composes the ranked pair with Scott tags, one per atom, and
  [`Hereditary/PrenexComparison.lean`](../Hstar/Hereditary/PrenexComparison.lean)
  compares heads against it. [`Hereditary/PrenexClosure.lean`](../Hstar/Hereditary/PrenexClosure.lean)
  proves finite attainment and closure, and
  [`Hereditary/PrenexCoverage.lean`](../Hstar/Hereditary/PrenexCoverage.lean) retags the
  one-atom repair to give exact typed readback and output coverage.
  [`Hereditary/Codes.lean`](../Hstar/Hereditary/Codes.lean) adds the payload atom `any`
  with the identity pair, proves typed fixedness with closed payloads, and
  identifies the prenex, one-atom and polynomial casts as codes.
  [`Hereditary/CodeClosure.lean`](../Hstar/Hereditary/CodeClosure.lean) proves join
  preservation for prenex casts, the readback and density criteria for code
  closure, and the failure of single-assignment attainment at
  `(any -> a) -> a`.

- [`Hstar/A/Definable.lean`](../Hstar/A/Definable.lean): the explicit finite SKJ
  witness `Term.aConstructor`, which is `ASimpleIdentity.term`, its exact equality
  with A, and `a_definable`.
  See [the review guide](a-review.md).
- [`Hstar/A/Leastness.lean`](../Hstar/A/Leastness.lean): current A source rules
  imply semantic leastness for concrete definable candidates. The callback
  bound, composition test, and argument-position inequality force a candidate
  below A; admissible-pair inclusion identifies the completed supremum.
  See [the scope and argument](a-leastness.md).
  [`Counterexamples/ALeastnessEnlargement.lean`](../Hstar/Counterexamples/ALeastnessEnlargement.lean) gives a strict
  enlargement satisfying the core bound and composition test but failing
  the argument-position inequality.
- [`Hstar/Boool.lean`](../Hstar/Boool.lean): the raw A-defined Boolean cast
  already equals its V closure, preserves joins, and has exactly five fixed
  points. [`BinarySelectors.lean`](../Hstar/BinarySelectors.lean) proves the
  selector-splitting lemma, and [`A/Applications.lean`](../Hstar/A/Applications.lean)
  supplies exact head-context elimination for A and density of exact sections.
  [`AlgebraicCasts.lean`](../Hstar/AlgebraicCasts.lean) supplies raw MAAYBE,
  SUUM, and PROOD and their SEMI rejection theorems;
  [`AlgebraicTypes.lean`](../Hstar/AlgebraicTypes.lean) proves all three raw
  casts are closures and preserve joins, so their V wrappers are redundant.
  [`Polynomial/Shape.lean`](../Hstar/Polynomial/Shape.lean),
  [`Polynomial/Casts.lean`](../Hstar/Polynomial/Casts.lean),
  [`Polynomial/Rounding.lean`](../Hstar/Polynomial/Rounding.lean), and
  [`Polynomial/Closure.lean`](../Hstar/Polynomial/Closure.lean) prove the shared
  finite rounding and arbitrary-source naturality argument. See
  [the proof notes](polymorphic-types.md).
- [`Hstar/QuotedTree.lean`](../Hstar/QuotedTree.lean): Scott quotation of
  finite binary trees.
  Its output is exactly the completed supremum of a callback's outputs on
  all coherent finite quotes.

- [`Hstar/Adaptive/Substitution.lean`](../Hstar/Adaptive/Substitution.lean),
  [`Hstar/Adaptive/Masks.lean`](../Hstar/Adaptive/Masks.lean), and
  [`Hstar/Cut/NormalTrees.lean`](../Hstar/Cut/NormalTrees.lean): total arbitrary-rank
  head and shared-substitution solvers over finite certificates, instantiated
  on every finite normal Böhm tree.
- [`Hstar/Adaptive/PairNormal.lean`](../Hstar/Adaptive/PairNormal.lean) and
  [`Hstar/Archive/AdaptiveDensity.lean`](../Hstar/Archive/AdaptiveDensity.lean): computed normal
  composites and exact Boolean admission tests at every adaptive rank; A is
  exactly the supremum of the accepted finite SKJ family.

- [`Hstar/Mask/Chain.lean`](../Hstar/Mask/Chain.lean),
  [`Hstar/Cut/SubstitutionLaws.lean`](../Hstar/Cut/SubstitutionLaws.lean),
  [`Hstar/Cut/NeutralApplication.lean`](../Hstar/Cut/NeutralApplication.lean), and
  [`Hstar/Adaptive/Head.lean`](../Hstar/Adaptive/Head.lean): shared projection
  chains retain rank through composition; finite certificates support scope
  changes, a further neutral argument, and BOT-cut arguments. The adaptive
  rank-zero head solver is checked for every certified source program.

- [`Hstar/Cut/Program.lean`](../Hstar/Cut/Program.lean),
  [`Hstar/Cut/Decoration.lean`](../Hstar/Cut/Decoration.lean), and
  [`Hstar/Cut/Normalization.lean`](../Hstar/Cut/Normalization.lean): finite SKJ
  compilation and a sound certificate calculus closed under repeated
  projection refinements. Its interpreter computes normal syntax; arrow and
  ignored-prefix rules support the checked adaptive rank induction.

- [`Hstar/IgnoredMasks.lean`](../Hstar/IgnoredMasks.lean): a finite projection
  cannot recover ignored inputs. Its residual codomain computes the action
  after an ignored prefix, with no normalization assumption on discarded
  argument programs; this supplies the adaptive rank-zero head rule.

- [`Hstar/Eta/CutNormal.lean`](../Hstar/Eta/CutNormal.lean): a completed finite
  source normalization yields a computed normal representative after
  arbitrary finite projection decorations of source nodes and stack arguments.
  Correctness is uniform in all environments; the procedure uses no choice
  of semantic representatives.

- [`Hstar/ProjectionComposition.lean`](../Hstar/ProjectionComposition.lean) and
  [`Hstar/Eta/Cuts.lean`](../Hstar/Eta/Cuts.lean): effective composition of finite
  projections and projection decorations at arbitrary source nodes. The
  decorations compile to finite SKJ and preserve capture-avoiding substitution
  with one shared decorated argument.

- [`Hstar/NormalComputation.lean`](../Hstar/NormalComputation.lean),
  [`Hstar/LambdaErasure.lean`](../Hstar/LambdaErasure.lean), and
  [`Hstar/Archive/NormalErasure.lean`](../Hstar/Archive/NormalErasure.lean): finite data
  certificates for full normal-order computation, sound in every
  environment. Syntactic BOT erasure commutes with capture-avoiding
  substitution and transports any given normalization certificate to a
  new certificate. Eta-cut preservation and density are not asserted.
- [`Hstar/RigidifyingHeads.lean`](../Hstar/RigidifyingHeads.lean) and
  [`Hstar/Head/NormalForms.lean`](../Hstar/Head/NormalForms.lean): reusable
  finite BOT-controlled heads with open descriptors and captured rigid
  values. Descriptor size is unrestricted; a source-bounded structural
  normalizer uses the descriptor's active-prefix bound. The depth-two
  mask theorem is an instance of this interface.
- [`Hstar/RigidDepth.lean`](../Hstar/RigidDepth.lean): a refined bound on
  arguments needed to obtain a rigid head, excluding trailing ignored
  binders. The depth-two normalizer emits explicit ignored wrappers and
  bounds its output's active prefix by the source prefix plus one,
  independently of width and generated tree size.
- [`Hstar/Archive/SecondLayerMasks.lean`](../Hstar/Archive/SecondLayerMasks.lean): an explicit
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
  and [`Hstar/Archive/MaskedNormalForms.lean`](../Hstar/Archive/MaskedNormalForms.lean):
  terminating finite normalizers for projection action, projected neutral
  spines, and masked variable substitution. Both masked fields have
  explicitly computed finite normal forms, with admissibility and joint
  context observations retained. Composition is normalized by the later
  adaptive construction.
- [`Hstar/Mask/Rank.lean`](../Hstar/Mask/Rank.lean),
  [`Hstar/Mask/Replace.lean`](../Hstar/Mask/Replace.lean),
  [`Hstar/Mask/Observation.lean`](../Hstar/Mask/Observation.lean), and
  [`Hstar/Mask/Density.lean`](../Hstar/Mask/Density.lean): finite hereditary
  eta masks retain whole correlated pair observations at all sufficient
  depths and preserve admissibility. A is unchanged by restricting to
  arbitrarily deep masks. See [the adaptive construction](eta-mask-route.md).
- [`Hstar/TypedCallbacks.lean`](../Hstar/TypedCallbacks.lean): a logical
  relation proves that `(push,pull)` covers every successful simply typed
  callback with `S : β → α`, `R : α → β`, including higher-order results.
- [`Hstar/Archive/WrappedArityClashes.lean`](../Hstar/Archive/WrappedArityClashes.lean):
  uniform exact witnesses for section arity clashes across any number of
  binders, retaining arbitrary pair-dependent payloads and pending arguments.
- [`Hstar/Counterexamples/BalancedCallback.lean`](../Hstar/Counterexamples/BalancedCallback.lean): a successful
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
- [`Hstar/Archive/SquaringJoin.lean`](../Hstar/Archive/SquaringJoin.lean): the entire balanced
  nonlinear I/squaring join class has the one-argument BOT mask as greatest
  admissible section and is covered by one original generated mask pair.
- [`Hstar/ProjectionArgumentErasure.lean`](../Hstar/ProjectionArgumentErasure.lean):
  the shared finite-projection argument: excluding every arrow with nonzero
  argument and result parts forces a section below the one-argument BOT mask.
- [`Hstar/Archive/IterationJoin.lean`](../Hstar/Archive/IterationJoin.lean): the same greatest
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
- [`Hstar/Pair/HeadState.lean`](../Hstar/Pair/HeadState.lean) and
  [`Hstar/Archive/PairHeadInduction.lean`](../Hstar/Archive/PairHeadInduction.lean): correlated
  symbolic states, exact witnesses for generated source states, and induction
  on computation length handling ordinary computation and cancellation with
  pending arguments. One residual retraction step remains conditional.
- [`Hstar/JoinedHeadSpine.lean`](../Hstar/JoinedHeadSpine.lean),
  [`Hstar/Clocked/SectionJoin.lean`](../Hstar/Clocked/SectionJoin.lean), and
  [`Hstar/Pair/HeadJoin.lean`](../Hstar/Pair/HeadJoin.lean): invert a bound by
  two joined head spines, pull back a successful joined-section computation
  at smaller cost, and restore the entire join at one generated witness.
- [`Hstar/DeflationJoin.lean`](../Hstar/DeflationJoin.lean): every definable
  map below I preserves joins; arbitrary admissible retractions preserve
  joins of section outputs, and section-tree source equalities follow.
- [`Hstar/Clocked/Projection.lean`](../Hstar/Clocked/Projection.lean) and
  [`Hstar/Clocked/Strictness.lean`](../Hstar/Clocked/Strictness.lean): cancellation
  of an admissible `r (s x)` strictly shortens successful computations;
  strict calls expose their input in a smaller computation. The proof uses
  [`Hstar/CostDemand.lean`](../Hstar/CostDemand.lean),
  [`Hstar/BoundedHeadExact.lean`](../Hstar/BoundedHeadExact.lean), and
  [`Hstar/Head/Specialization.lean`](../Hstar/Head/Specialization.lean).
- [`Hstar/Head/SpineInversion.lean`](../Hstar/Head/SpineInversion.lean): inverts
  a uniform bound by the canonical identity spine, including non-normal
  symbolic arguments; the semantic step in the computational measure.
- [`Hstar/ExactDensity.lean`](../Hstar/ExactDensity.lean): every observation
  of an original generated pair has an exact generated witness; exact
  callback reconstruction is equivalent to ordinary original completeness.
- [`Hstar/CallbackObservations.lean`](../Hstar/CallbackObservations.lean):
  successful finite callbacks are equivalent to full original completeness;
  exact successful witnesses suffice to define A.
- [`Hstar/Archive/ExactCallbackInduction.lean`](../Hstar/Archive/ExactCallbackInduction.lean):
  eliminates root binders and reduces exact reconstruction to the residual
  retraction heads. [`Hstar/Bohm/TopSubstitution.lean`](../Hstar/Bohm/TopSubstitution.lean)
  supplies the normal, weight-decreasing substitution.
- [`Hstar/ExactArityClashes.lean`](../Hstar/ExactArityClashes.lean) and
  [`Hstar/Archive/SectionTrees.lean`](../Hstar/Archive/SectionTrees.lean): exact arity witnesses
  and joint pullback of finite joins of section results, under a continuation
  sharing the same pair.
- [`Hstar/CallbackReconstruction.lean`](../Hstar/CallbackReconstruction.lean):
  equivalent reconstruction frontier using finite normal callbacks, with
  one shared source pair; basic head cases and join closure.
- [`Hstar/ExactCallbacks.lean`](../Hstar/ExactCallbacks.lean) and
  [`Hstar/ExactStrictness.lean`](../Hstar/ExactStrictness.lean): exact generated
  witnesses for section heads and every finite callback accepted at DIV/BOT;
  correlated cancellation under arbitrary monotone continuations.
- [`Hstar/Eta/Projections.lean`](../Hstar/Eta/Projections.lean): finite projection
  factorization, idempotence of all definable maps below I, and composition
  as their greatest common lower bound.
- [`Hstar/Archive/CoordinateJoins.lean`](../Hstar/Archive/CoordinateJoins.lean) and
  [`Hstar/Bohm/RenamedSpineMeet.lean`](../Hstar/Bohm/RenamedSpineMeet.lean): joint
  reconstruction of I and an arbitrary finite coordinate map, including
  duplicated and unused coordinates. Only fixed coordinates survive in a
  shared section; a generated TOP/BOT mask covers the whole pair.
- [`Hstar/Bohm/Eta.lean`](../Hstar/Bohm/Eta.lean) and
  [`Hstar/Bohm/SpineMeet.lean`](../Hstar/Bohm/SpineMeet.lean): variable application,
  eta expansion, and shared-environment merging of head-spine comparisons.
- [`Hstar/Archive/ExchangeJoin.lean`](../Hstar/Archive/ExchangeJoin.lean): greatest common lower
  bound of I and C and joint A coverage for every admissible `(I ⊔ C,s)`.

- [`Hstar/Pair/Closure.lean`](../Hstar/Pair/Closure.lean): finite SKJ pair
  enumeration for a specified seed list, exact also against completed bounds.
- [`Hstar/ExtendedPairs.lean`](../Hstar/ExtendedPairs.lean): the sound finite
  extension adding K/push and the maximal evaluation-at-I pair; the old
  candidate is below it, and both component join invariants are retained.
- [`Hstar/Bohm/NaryEta.lean`](../Hstar/Bohm/NaryEta.lean): finite eta expansion
  and comparison at arbitrary arity.
- [`Hstar/ArgumentMasks.lean`](../Hstar/ArgumentMasks.lean): generated
  adjunctions for partial coordinate masks, with TOP/BOT in omitted slots.
- [`Hstar/ExtendedFirstOrder.lean`](../Hstar/ExtendedFirstOrder.lean): full
  first-order single-head coverage, including unused binders.

- [`Hstar/Pair/Reconstruction.lean`](../Hstar/Pair/Reconstruction.lean): exact
  head-probe reconstruction obligation for A, closure of coverage under the
  pair operations, and conditional coverage of adjoint evaluation classes.
- [`Hstar/ConjugationCompleteness.lean`](../Hstar/ConjugationCompleteness.lean):
  all admissible conjugations are covered by the old generated family;
  their completed supremum is SEMI applied to the middle function.
- [`Hstar/ArityAdjoints.lean`](../Hstar/ArityAdjoints.lean): the adjunction
  `K ⊣ push` and a counterexample to discarding lifted-witness constraints.
- [`Hstar/Bohm/Strictness.lean`](../Hstar/Bohm/Strictness.lean): exact head
  classification of strict finite normal trees and its admissibility consequence.
- [`Hstar/Bohm/Rigidity.lean`](../Hstar/Bohm/Rigidity.lean),
  [`Hstar/Bohm/KillingWitness.lean`](../Hstar/Bohm/KillingWitness.lean), and
  [`Hstar/RobustHead.lean`](../Hstar/RobustHead.lean): rigid-head detection,
  uniform bottom probes, explicit converging killing witnesses, and one
  shared head-position certificate for every nonbottom concrete behavior.
- [`Hstar/Bohm/Robustness.lean`](../Hstar/Bohm/Robustness.lean),
  [`Hstar/Bohm/StrictCallbacks.lean`](../Hstar/Bohm/StrictCallbacks.lean), and
  [`Hstar/Tests/RobustContext.lean`](../Hstar/Tests/RobustContext.lean):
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
  and [`Hstar/Tests/RuntimeShapes.lean`](../Hstar/Tests/RuntimeShapes.lean):
  source-compiler bridges, a bounded symbolic evaluator with proved
  certificates, and checked multi-hole chain examples.
- [`Hstar/Archive/ConjunctionMany.lean`](../Hstar/Archive/ConjunctionMany.lean): exact finite-family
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
- [`Hstar/ForMathlib/Closure.lean`](../Hstar/ForMathlib/Closure.lean): the corrected closure and
  intersection constructions for monotone maps on a complete lattice, using
  Mathlib. Concrete operational counterparts are in `DefinableClosure.lean`; see the
  [closure proof notes](closures.md).
- [`Hstar/Counterexamples/ReversedClosure.lean`](../Hstar/Counterexamples/ReversedClosure.lean):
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
- [`Hstar/Archive/Separation.lean`](../Hstar/Archive/Separation.lean): finite trace witnesses for
  failed comparisons, including the comparison with I needed for SEMI.
- [`Hstar/LambdaKappa.lean`](../Hstar/LambdaKappa.lean): scoped lambda-kappa source
  syntax, finite SKJ compilation, and a grammar of finite normal approximants.
- [`Hstar/LambdaSubstitution.lean`](../Hstar/LambdaSubstitution.lean): source
  renaming, substitution, and semantic correctness of beta computation.
- [`Hstar/Bohm.lean`](../Hstar/Bohm.lean): finite Böhm trees and sound finite
  normalization with joins throughout. Observational coverage is proved
  separately in `Bohm/Cover.lean`.
- [`Hstar/Head/Check.lean`](../Hstar/Head/Check.lean): finite raise/lower and
  pull/push checks that preserve BOT and I.
- [`Hstar/Head/CheckArity.lean`](../Hstar/Head/CheckArity.lean): detection of too
  many or too few arguments at every finite depth, and outward error bubbling.
- [`Hstar/Pair/Enumeration.lean`](../Hstar/Pair/Enumeration.lean): a finite recursive
  pair aggregate, with exact finite-list unfolding and supremum proofs.
- [`Hstar/GeneratedPairs.lean`](../Hstar/GeneratedPairs.lean): admissibility of
  every generated pair and the soundness half of the candidate for A.
- [`Hstar/Semi/Candidate.lean`](../Hstar/Semi/Candidate.lean): an independent finite
  SEMI candidate fixing BOT, I, and TOP. Its full fixed-point classification
  is proved in `Semi.lean`.
- [`Hstar/Semi/Join.lean`](../Hstar/Semi/Join.lean): binary-join preservation of
  the generated pairs and the SEMI candidate.
- [`Hstar/Head/Exposure.lean`](../Hstar/Head/Exposure.lean): symbolic replay of
  successful head computations and a uniform finite head-skeleton bound.
- [`Hstar/Semi/Repair.lean`](../Hstar/Semi/Repair.lean): every nonbottom input is
  raised above I; every nonbottom input below I is repaired exactly to I.
- [`Hstar/ObservationCompletion.lean`](../Hstar/ObservationCompletion.lean):
  the complete observation order, its embedding, fixed-point supremum
  preservation, and soundness against arbitrary completed upper bounds.
- [`Hstar/ObservationContinuity.lean`](../Hstar/ObservationContinuity.lean):
  every successful context observation of a directed profile cover already
  succeeds on one family member, including duplicated occurrences.
- [`Hstar/Head/Replay.lean`](../Hstar/Head/Replay.lean): replay under arbitrary
  arguments, retaining the successful residual computation and its fuel bound.
- [`Hstar/Head/Readback.lean`](../Hstar/Head/Readback.lean): finite closed head forms
  below the source that preserve any specified solvability observation.
- [`Hstar/Bohm/Approximation.lean`](../Hstar/Bohm/Approximation.lean): directedness
  of finite normal approximants and reduction of context approximation to
  head coverage, supplied by `Bohm/Cover.lean`.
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
- [`Hstar/Bohm/Cover.lean`](../Hstar/Bohm/Cover.lean): observational Böhm
  approximation in every context and order density of finite normal trees.
- [`Hstar/Pair/Approximation.lean`](../Hstar/Pair/Approximation.lean): the checked
  equivalence between completeness for arbitrary pairs and finite normal pairs.
- [`Hstar/Pair/JoinObstruction.lean`](../Hstar/Pair/JoinObstruction.lean):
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
- [`Hstar/Archive/ContinuationSaturation.lean`](../Hstar/Archive/ContinuationSaturation.lean): one
  finite exact pair covering generated-pair queries, all tuple arities, nested
  extraction, and joins, with the continuation section shared throughout.
- [`Hstar/Semi/Separation.lean`](../Hstar/Semi/Separation.lean): generated clash
  witnesses lift through function arguments and results; finite-tree clashes
  suffice for full SEMI raise.
- [`Hstar/TypeClashes.lean`](../Hstar/TypeClashes.lean): uniform exact generated
  witnesses for the annotation's atom/atom and atom/arrow clashes, including
  repeated occurrences of the compared atom inside the arrow type.
- [`Hstar/Eta/Errors.lean`](../Hstar/Eta/Errors.lean): all finite eta-shaped error
  patterns have finite SKJ definitions and generated SEMI clash witnesses,
  at arbitrary finite argument positions.
- [`Hstar/Bohm/Rename.lean`](../Hstar/Bohm/Rename.lean) and
  [`Hstar/Eta/Compare.lean`](../Hstar/Eta/Compare.lean): scoped renaming and a finite
  eta comparison with proved soundness under every environment.
- [`Hstar/ProbeTags.lean`](../Hstar/ProbeTags.lean) and
  [`Hstar/Eta/Scope.lean`](../Hstar/Eta/Scope.lean): finite type probes and scope
  invariants preserving the identity of shared variables.
- [`Hstar/Eta/Decoration.lean`](../Hstar/Eta/Decoration.lean) and
  [`Hstar/Eta/Extraction.lean`](../Hstar/Eta/Extraction.lean): every failed finite
  comparison with I yields one exact generated clash assignment.
- [`Hstar/Semi.lean`](../Hstar/Semi.lean): independent SEMI definability, its full
  range and fixed-point classification, and the greatest admissible section
  of evaluation at I.
- [`Hstar/Pair/Aggregate.lean`](../Hstar/Pair/Aggregate.lean): join preservation
  of the aggregate in its callback, while its outputs can be arbitrary functions.
- [`Hstar/Archive/QuotedPairs.lean`](../Hstar/Archive/QuotedPairs.lean): a computable certificate
  language that joins retractions when their quoted sections match. A verified
  SKJ interpreter for the entire quoted enumeration is still outstanding.
- [`Hstar.lean`](../Hstar.lean): library entry point; import new modules here so
  `lake build` checks them.
- [`lakefile.toml`](../lakefile.toml): library configuration, with implicit free
  variables disabled and warnings treated as errors.

- `OptimizedAbstraction` proves correctness of K/B/C/S bracket abstraction
  in every combinatory algebra. `ScopedExpr` supplies finite scoped lambda
  and Scott case-analysis builders using this abstraction.
