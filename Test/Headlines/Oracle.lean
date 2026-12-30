module

import Hstar.Oracle.Accessible
import Hstar.Oracle.AccessibleRecursion
import Hstar.Oracle.AckermannDerivation
import Hstar.Oracle.AckermannDomain
import Hstar.Oracle.AckermannOperational
import Hstar.Oracle.AgreementBounds
import Hstar.Oracle.AgreementTests
import Hstar.Oracle.AllNum
import Hstar.Oracle.AllNumExact
import Hstar.Oracle.AllNumLower
import Hstar.Oracle.AllNumUpper
import Hstar.Oracle.AnalyticPaths
import Hstar.Oracle.ArrowData
import Hstar.Oracle.AuditEquations
import Hstar.Oracle.AuditFresh
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.AuditSpine
import Hstar.Oracle.BinaryGeneration
import Hstar.Oracle.Bind
import Hstar.Oracle.BindStrength
import Hstar.Oracle.BinderResidual
import Hstar.Oracle.BisimQuotient
import Hstar.Oracle.BitStreams
import Hstar.Oracle.BoardAgreement
import Hstar.Oracle.BoardAlign
import Hstar.Oracle.BoardBlend
import Hstar.Oracle.BoardCompile
import Hstar.Oracle.BoardComplement
import Hstar.Oracle.BoardEntry
import Hstar.Oracle.BoardExistence
import Hstar.Oracle.BoardLevels
import Hstar.Oracle.BoardPads
import Hstar.Oracle.BoardRead
import Hstar.Oracle.BoardRules
import Hstar.Oracle.BoardShortcut
import Hstar.Oracle.BoardSolvable
import Hstar.Oracle.BoardTable
import Hstar.Oracle.BoardTight
import Hstar.Oracle.BoardTwenty
import Hstar.Oracle.BoardZeros
import Hstar.Oracle.BohmSeparation
import Hstar.Oracle.BoundPairs
import Hstar.Oracle.Boundedness
import Hstar.Oracle.Callback
import Hstar.Oracle.CanonicalNames
import Hstar.Oracle.CertificateLimits
import Hstar.Oracle.Certificates
import Hstar.Oracle.ChurchAlias
import Hstar.Oracle.ChurchArithmetic
import Hstar.Oracle.ChurchExport
import Hstar.Oracle.ChurchGoal
import Hstar.Oracle.ChurchInduction
import Hstar.Oracle.ChurchIntervals
import Hstar.Oracle.ChurchPower
import Hstar.Oracle.ChurchReadback
import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.Clash
import Hstar.Oracle.ClassifierClosure
import Hstar.Oracle.ClosureOrdinal
import Hstar.Oracle.CodeIndex
import Hstar.Oracle.CodeInduction
import Hstar.Oracle.CodeObstruction
import Hstar.Oracle.CombinedInduction
import Hstar.Oracle.Compact
import Hstar.Oracle.CompactGuard
import Hstar.Oracle.CompactTerms
import Hstar.Oracle.ComplementExistence
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.ComplementTables
import Hstar.Oracle.ComplementTerms
import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedCast
import Hstar.Oracle.CompletedClosureLaws
import Hstar.Oracle.CompletedConstants
import Hstar.Oracle.CompletedGenerators
import Hstar.Oracle.CompletedTesting
import Hstar.Oracle.CompletedTypes
import Hstar.Oracle.ComputableOrdinal
import Hstar.Oracle.ConversionCheck
import Hstar.Oracle.CountablePrograms
import Hstar.Oracle.Coupled
import Hstar.Oracle.CutArithmetic
import Hstar.Oracle.CutCalculus
import Hstar.Oracle.CutCompiler
import Hstar.Oracle.CutDerivation
import Hstar.Oracle.CutPairs
import Hstar.Oracle.CutSize
import Hstar.Oracle.CutTerms
import Hstar.Oracle.CutVerdict
import Hstar.Oracle.Cuts
import Hstar.Oracle.DataTerms
import Hstar.Oracle.Deferred
import Hstar.Oracle.DiagonalGuard
import Hstar.Oracle.DiscreteComprehension
import Hstar.Oracle.DomainAlgebra
import Hstar.Oracle.DomainDiscovery
import Hstar.Oracle.DomainGuard
import Hstar.Oracle.DomainSaturation
import Hstar.Oracle.EGraph
import Hstar.Oracle.EffectiveBasis
import Hstar.Oracle.EffectiveTree
import Hstar.Oracle.EnumRecursion
import Hstar.Oracle.EnumRecursionTerms
import Hstar.Oracle.EnumeratedProjection
import Hstar.Oracle.EnumerationBasis
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.ExclusionCollection
import Hstar.Oracle.ExplicitMath
import Hstar.Oracle.ExtensionalCodes
import Hstar.Oracle.FiniteAdequacy
import Hstar.Oracle.FiniteAlphabet
import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.FiniteEquations
import Hstar.Oracle.FiniteMeaning
import Hstar.Oracle.FiniteProjection
import Hstar.Oracle.FiniteRange
import Hstar.Oracle.FiniteReflection
import Hstar.Oracle.FiniteSemantics
import Hstar.Oracle.FiniteSequent
import Hstar.Oracle.FiniteSpine
import Hstar.Oracle.FirstOrder
import Hstar.Oracle.FixedPointTest
import Hstar.Oracle.FoldBasis
import Hstar.Oracle.FoldModel
import Hstar.Oracle.ForallExists
import Hstar.Oracle.FormalAction
import Hstar.Oracle.FormalInstances
import Hstar.Oracle.FormalProof
import Hstar.Oracle.FormalQuery
import Hstar.Oracle.ForwardLearning
import Hstar.Oracle.FreshBinder
import Hstar.Oracle.FreshCalculus
import Hstar.Oracle.FreshEquality
import Hstar.Oracle.FreshFormation
import Hstar.Oracle.FreshInduction
import Hstar.Oracle.FreshJudgment
import Hstar.Oracle.FreshLanguage
import Hstar.Oracle.FreshLogic
import Hstar.Oracle.FreshOrbit
import Hstar.Oracle.FreshReflection
import Hstar.Oracle.FreshTotal
import Hstar.Oracle.FreshTransfer
import Hstar.Oracle.FreshTranslation
import Hstar.Oracle.FreshWitness
import Hstar.Oracle.FusedQuantifier
import Hstar.Oracle.Fusion
import Hstar.Oracle.Game
import Hstar.Oracle.GameRules
import Hstar.Oracle.GameStage
import Hstar.Oracle.GameStrength
import Hstar.Oracle.GameTest
import Hstar.Oracle.GeneratedSemantics
import Hstar.Oracle.GoalCode
import Hstar.Oracle.GoalLaws
import Hstar.Oracle.GoalStage
import Hstar.Oracle.GoalStrength
import Hstar.Oracle.GuardComparison
import Hstar.Oracle.GuardedDecoder
import Hstar.Oracle.GuardedExport
import Hstar.Oracle.GuardedFormation
import Hstar.Oracle.GuardedGeneration
import Hstar.Oracle.GuardedMatching
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.HornArithmetic
import Hstar.Oracle.HornCalculus
import Hstar.Oracle.HornClosure
import Hstar.Oracle.HornCodes
import Hstar.Oracle.HornDetachment
import Hstar.Oracle.HornDischarge
import Hstar.Oracle.HornFamilies
import Hstar.Oracle.HornProgram
import Hstar.Oracle.HornZeros
import Hstar.Oracle.HuffmanCode
import Hstar.Oracle.HybridQLess
import Hstar.Oracle.HyperarithmeticalSupport
import Hstar.Oracle.Induction
import Hstar.Oracle.InductionAlgebra
import Hstar.Oracle.InductionBoundary
import Hstar.Oracle.InductionLimits
import Hstar.Oracle.InductiveLimit
import Hstar.Oracle.InductiveReflection
import Hstar.Oracle.InductiveStreams
import Hstar.Oracle.InductiveSup
import Hstar.Oracle.InsertionEquality
import Hstar.Oracle.InsertionPrograms
import Hstar.Oracle.InsertionSets
import Hstar.Oracle.InsertionTerms
import Hstar.Oracle.InsertionUnique
import Hstar.Oracle.InternalAdjoints
import Hstar.Oracle.IntersectionWords
import Hstar.Oracle.InvariantData
import Hstar.Oracle.KernelBinder
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.KernelPower
import Hstar.Oracle.Learning
import Hstar.Oracle.LimitTest
import Hstar.Oracle.LocalReflection
import Hstar.Oracle.Matching
import Hstar.Oracle.MatchingPrograms
import Hstar.Oracle.MatchingTerms
import Hstar.Oracle.MemberQuantifiers
import Hstar.Oracle.MemberScan
import Hstar.Oracle.MergeLevels
import Hstar.Oracle.MergePair
import Hstar.Oracle.MergePromotion
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.ModalClosure
import Hstar.Oracle.ModalExamples
import Hstar.Oracle.ModalOrder
import Hstar.Oracle.ModalTermination
import Hstar.Oracle.NatGuard
import Hstar.Oracle.NormalForm
import Hstar.Oracle.Observability
import Hstar.Oracle.OpenBasis
import Hstar.Oracle.OpenBook
import Hstar.Oracle.OpenCompact
import Hstar.Oracle.OpenFusion
import Hstar.Oracle.OpenGraph
import Hstar.Oracle.OpenKernel
import Hstar.Oracle.OpenLift
import Hstar.Oracle.OpenModel
import Hstar.Oracle.OpenProof
import Hstar.Oracle.OpenPure
import Hstar.Oracle.OpenSchemas
import Hstar.Oracle.OpenSections
import Hstar.Oracle.OpenSound
import Hstar.Oracle.OpenTranslate
import Hstar.Oracle.OrbitData
import Hstar.Oracle.OrbitEvaluation
import Hstar.Oracle.OrbitLaws
import Hstar.Oracle.OrbitSplit
import Hstar.Oracle.OrbitStages
import Hstar.Oracle.OrderCode
import Hstar.Oracle.OrderSystemF
import Hstar.Oracle.OrderTests
import Hstar.Oracle.PairedLimits
import Hstar.Oracle.PairedVerdicts
import Hstar.Oracle.PartialQuotation
import Hstar.Oracle.PeanoInterpretation
import Hstar.Oracle.PositiveInductive
import Hstar.Oracle.PowerArithmetic
import Hstar.Oracle.PowerBridge
import Hstar.Oracle.PowerLimit
import Hstar.Oracle.PowerTower
import Hstar.Oracle.PredicateAlgebra
import Hstar.Oracle.PredicateSpace
import Hstar.Oracle.PrincipalFolds
import Hstar.Oracle.PrincipalSystemF
import Hstar.Oracle.PrincipalTypes
import Hstar.Oracle.ProductPrograms
import Hstar.Oracle.Profile
import Hstar.Oracle.ProjectionAlgebra
import Hstar.Oracle.ProjectionClosure
import Hstar.Oracle.ProjectionJoin
import Hstar.Oracle.ProjectionRules
import Hstar.Oracle.ProjectiveStreams
import Hstar.Oracle.QLess
import Hstar.Oracle.QLessArithmetic
import Hstar.Oracle.QLessCertificates
import Hstar.Oracle.QLessContinuity
import Hstar.Oracle.QLessFusion
import Hstar.Oracle.QLessInduction
import Hstar.Oracle.QLessPredicates
import Hstar.Oracle.QLessSupport
import Hstar.Oracle.QLessTrees
import Hstar.Oracle.QueryAction
import Hstar.Oracle.QueryCalculus
import Hstar.Oracle.QueryLanguage
import Hstar.Oracle.QueryPrograms
import Hstar.Oracle.QueryTranslation
import Hstar.Oracle.QuotationCharacterization
import Hstar.Oracle.QuotationLevels
import Hstar.Oracle.QuotationRules
import Hstar.Oracle.QuotientPrograms
import Hstar.Oracle.QuotientTerms
import Hstar.Oracle.Quoting
import Hstar.Oracle.RankedData
import Hstar.Oracle.RankedLanguage
import Hstar.Oracle.RankedQueries
import Hstar.Oracle.RankedRules
import Hstar.Oracle.RankedSound
import Hstar.Oracle.Ranking
import Hstar.Oracle.RankingOracle
import Hstar.Oracle.ReachStage
import Hstar.Oracle.RecursiveGuard
import Hstar.Oracle.ReflectedCollection
import Hstar.Oracle.ReflectedInduction
import Hstar.Oracle.ReflectedMatching
import Hstar.Oracle.ReflectionArithmetic
import Hstar.Oracle.ReflectionDiagonal
import Hstar.Oracle.ReflectionLevels
import Hstar.Oracle.Refutation
import Hstar.Oracle.RelationAlgebra
import Hstar.Oracle.RelationalHorn
import Hstar.Oracle.RelativeCollection
import Hstar.Oracle.Representation
import Hstar.Oracle.Residual
import Hstar.Oracle.ResidualAlgebra
import Hstar.Oracle.ResidualStage
import Hstar.Oracle.RestrictedDomain
import Hstar.Oracle.RestrictedRecursion
import Hstar.Oracle.RouteRecursion
import Hstar.Oracle.RuleInduction
import Hstar.Oracle.RuleProjection
import Hstar.Oracle.RuleStrategy
import Hstar.Oracle.Saturation
import Hstar.Oracle.ScottCases
import Hstar.Oracle.ScottCode
import Hstar.Oracle.ScottEnum
import Hstar.Oracle.ScottFold
import Hstar.Oracle.ScottGame
import Hstar.Oracle.ScottProjection
import Hstar.Oracle.ScottRules
import Hstar.Oracle.ScottSyntax
import Hstar.Oracle.SearchEquations
import Hstar.Oracle.SeededJoin
import Hstar.Oracle.SelectableTrees
import Hstar.Oracle.Selection
import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.Semantic
import Hstar.Oracle.Semi
import Hstar.Oracle.Semiset
import Hstar.Oracle.SemisetCheck
import Hstar.Oracle.SemisetClosure
import Hstar.Oracle.SemisetConsumer
import Hstar.Oracle.SemisetLearning
import Hstar.Oracle.SemisetLimit
import Hstar.Oracle.SemisetOperations
import Hstar.Oracle.SequentCalculus
import Hstar.Oracle.SequentEquality
import Hstar.Oracle.SequentExistence
import Hstar.Oracle.SequentFormation
import Hstar.Oracle.SequentFrame
import Hstar.Oracle.SequentInduction
import Hstar.Oracle.SequentLanguage
import Hstar.Oracle.SequentLogic
import Hstar.Oracle.SequentOrder
import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.SequentTerms
import Hstar.Oracle.SequentTransfer
import Hstar.Oracle.SequentTranslation
import Hstar.Oracle.SetComparison
import Hstar.Oracle.SetElements
import Hstar.Oracle.SetPower
import Hstar.Oracle.SetPowerObject
import Hstar.Oracle.SetRecursion
import Hstar.Oracle.SetStages
import Hstar.Oracle.SetSubsets
import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.ShallowArithmetic
import Hstar.Oracle.ShallowCanaries
import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.Sharp
import Hstar.Oracle.SignedFolds
import Hstar.Oracle.Sketch
import Hstar.Oracle.StageArithmetic
import Hstar.Oracle.StageData
import Hstar.Oracle.StageDecoder
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.StreamComparison
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.StreamNames
import Hstar.Oracle.StreamReflection
import Hstar.Oracle.StreamWitness
import Hstar.Oracle.Streams
import Hstar.Oracle.Strength
import Hstar.Oracle.Subtest
import Hstar.Oracle.SumPrograms
import Hstar.Oracle.SupportReflection
import Hstar.Oracle.TablePrograms
import Hstar.Oracle.TableRealization
import Hstar.Oracle.Total
import Hstar.Oracle.Transfer
import Hstar.Oracle.TreeLaws
import Hstar.Oracle.TreePrograms
import Hstar.Oracle.TreeRules
import Hstar.Oracle.TupleTables
import Hstar.Oracle.TypedRules
import Hstar.Oracle.UnaryGrid
import Hstar.Oracle.UnaryKnown
import Hstar.Oracle.UnaryPair
import Hstar.Oracle.UnaryProof
import Hstar.Oracle.UnarySpecialize
import Hstar.Oracle.UnaryTables
import Hstar.Oracle.UnaryZeros
import Hstar.Oracle.UniqueFix
import Hstar.Oracle.UniqueGraph
import Hstar.Oracle.UniqueKernel
import Hstar.Oracle.UniqueLimits
import Hstar.Oracle.UniqueProjection
import Hstar.Oracle.UniqueQuery
import Hstar.Oracle.UniqueRecursion
import Hstar.Oracle.UniqueRows
import Hstar.Oracle.UniqueSeed
import Hstar.Oracle.UniqueStreams
import Hstar.Oracle.UniversalRecursion
import Hstar.Oracle.WellFounded
import Hstar.Oracle.ZeroCut
import Hstar.Oracle.ZeroFiber

/-! # Headline theorems: `Hstar.Oracle`

Generated by `python3 scripts/headlines.py`. Each `#guard_msgs` pins a
headline theorem's exact statement and axioms.
-/
section
local notation "TOP" => Top.top


/-! ## Hstar.Oracle.Accessible -/

/--
info: @Hstar.Observation.Completion.Cuts.observe : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (i : ℕ),
      (Hstar.Observation.Completion.Cuts.system e).accessible.app
          (Hstar.Observation.Completion.embed
            (Hstar.Observation.Completion.Cuts.probe.app (Hstar.PartrecCompiler.num i))) =
        if Acc r i then Hstar.Observation.Completion.embed Hstar.Plotkin.idB else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.observe
/--
info: 'Hstar.Observation.Completion.Cuts.observe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.observe
/--
info: Hstar.Observation.Completion.accessible_hard : ∃ d,
  d.opposed ∧
    (∀ (p : ℕ → Prop), Hstar.EffectiveHierarchy.Coanalytic p → d.accessible.Detects p) ∧
      ∀ (b : Hstar.Observation.Behavior), d.accessible ≠ Hstar.Observation.Completion.embed b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.accessible_hard
/--
info: 'Hstar.Observation.Completion.accessible_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.accessible_hard

/-! ## Hstar.Oracle.AccessibleRecursion -/

/--
info: @Hstar.Observation.Completion.Restricted.guarded_fix_le : ∀ {e : Hstar.Observation.Behavior}
  {s b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
        ((Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.Restricted.filterCalls e) s).app
          ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b)) ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b →
    Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.Restricted.filterCalls e)
        ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app s) ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.guarded_fix_le
/--
info: 'Hstar.Observation.Completion.Restricted.guarded_fix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.guarded_fix_le
/--
info: @Hstar.Observation.Completion.Restricted.guarded_le_fix : ∀ {e : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop}
  {s a : Hstar.Observation.Completion},
  Hstar.QLess.Trees.ComputesChild e child →
    WellFounded child →
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
            ((Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.Restricted.filterCalls e) s).app
              ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a)) →
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
          Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.Restricted.filterCalls e)
            ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.guarded_le_fix
/--
info: 'Hstar.Observation.Completion.Restricted.guarded_le_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.guarded_le_fix
/--
info: @Hstar.Observation.Completion.Restricted.le_fix_of_query : ∀ {e : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop}
  {s a : Hstar.Observation.Completion},
  Hstar.QLess.Trees.ComputesChild e child →
    ∀ {n : ℕ},
      Hstar.QLess.Trees.query e n ∈ Hstar.QLess.qlessTable →
        a ≤
            (Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.Restricted.filterCalls e) s).app
              a →
          a.app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n)) ≤
            (Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.Restricted.filterCalls e) s).app
              (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.le_fix_of_query
/--
info: 'Hstar.Observation.Completion.Restricted.le_fix_of_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.le_fix_of_query

/-! ## Hstar.Oracle.AckermannDerivation -/

/--
info: Hstar.Observation.Completion.HornCalc.ackFix_total_from_horn : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.ackFix_total_from_horn
/--
info: 'Hstar.Observation.Completion.HornCalc.ackFix_total_from_horn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.ackFix_total_from_horn
/--
info: Hstar.Observation.Completion.HornCalc.ackModels : Hstar.Observation.Completion.HornCalc.Models
  Hstar.Observation.Completion.HornCalc.ackEnv Hstar.Observation.Completion.HornCalc.ackTheory
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.ackModels
/--
info: 'Hstar.Observation.Completion.HornCalc.ackModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.ackModels
/--
info: Hstar.Observation.Completion.HornCalc.ackTotalityProof_steps : Hstar.Observation.Completion.HornCalc.ackTotalityProof.steps =
  54
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.ackTotalityProof_steps
/--
info: 'Hstar.Observation.Completion.HornCalc.ackTotalityProof_steps' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.ackTotalityProof_steps
/--
info: Hstar.Observation.Completion.HornCalc.ackTotalityProof_width : Hstar.Observation.Completion.HornCalc.ackTotalityProof.width =
  29
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.ackTotalityProof_width
/--
info: 'Hstar.Observation.Completion.HornCalc.ackTotalityProof_width' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.ackTotalityProof_width

/-! ## Hstar.Oracle.AckermannDomain -/

/--
info: Hstar.Observation.Completion.DomainAlg.ackDomAx3_steps : Hstar.Observation.Completion.DomainAlg.ackDomAx3.steps = 11
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomAx3_steps
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomAx3_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomAx3_steps
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomAx3_termWidth : Hstar.Observation.Completion.DomainAlg.ackDomAx3.termWidth =
  15
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomAx3_termWidth
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomAx3_termWidth' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomAx3_termWidth
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomModels : Hstar.Observation.Completion.RelHorn.RelModels
  Hstar.Observation.Completion.RelHorn.ackOpEnv Hstar.Observation.Completion.DomainAlg.ackDomTheory.compile
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomModels
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomModels
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_compiledSteps : Hstar.Observation.Completion.DomainAlg.ackDomProof.compile.steps =
  409
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_compiledSteps
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_compiledSteps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_compiledSteps
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_extraMaxBits : Hstar.Observation.Completion.DomainAlg.ackDomProof.extraMaxBits =
  31
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_extraMaxBits
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_extraMaxBits' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_extraMaxBits
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_extraWidth : Hstar.Observation.Completion.DomainAlg.ackDomProof.extraWidth =
  24
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_extraWidth
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_extraWidth' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_extraWidth
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_predWidth : Hstar.Observation.Completion.DomainAlg.ackDomProof.predWidth =
  33
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_predWidth
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_predWidth' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_predWidth
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_steps : Hstar.Observation.Completion.DomainAlg.ackDomProof.steps = 42
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_steps
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_steps
/--
info: Hstar.Observation.Completion.DomainAlg.ackDomProof_termWidth : Hstar.Observation.Completion.DomainAlg.ackDomProof.termWidth =
  37
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackDomProof_termWidth
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackDomProof_termWidth' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackDomProof_termWidth
/--
info: Hstar.Observation.Completion.DomainAlg.ackFix_total_from_domain_algebra : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackFix_total_from_domain_algebra
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackFix_total_from_domain_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackFix_total_from_domain_algebra

/-! ## Hstar.Oracle.AckermannOperational -/

/--
info: Hstar.Observation.Completion.RelHorn.ackFix_total_from_op_horn : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.ackFix_total_from_op_horn
/--
info: 'Hstar.Observation.Completion.RelHorn.ackFix_total_from_op_horn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.ackFix_total_from_op_horn
/--
info: Hstar.Observation.Completion.RelHorn.ackOpModels : Hstar.Observation.Completion.RelHorn.RelModels
  Hstar.Observation.Completion.RelHorn.ackOpEnv Hstar.Observation.Completion.RelHorn.ackOpTheory
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.ackOpModels
/--
info: 'Hstar.Observation.Completion.RelHorn.ackOpModels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.ackOpModels
/--
info: Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_predWidth : Hstar.Observation.Completion.RelHorn.ackOpTotalityProof.predWidth =
  193
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_predWidth
/--
info: 'Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_predWidth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_predWidth
/--
info: Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_steps : Hstar.Observation.Completion.RelHorn.ackOpTotalityProof.steps =
  413
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_steps
/--
info: 'Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_steps
/--
info: Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_termWidth : Hstar.Observation.Completion.RelHorn.ackOpTotalityProof.termWidth =
  273
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_termWidth
/--
info: 'Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_termWidth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.ackOpTotalityProof_termWidth

/-! ## Hstar.Oracle.AgreementBounds -/

/--
info: Hstar.Observation.Completion.Reflection.Agreement.data_rank : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (q : Hstar.Observation.Completion.Reflection.Spelling.Raw),
  (Hstar.Observation.Completion.Reflection.Agreement.tight
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.dataAt a
          Hstar.Observation.Completion.Reflection.Finite.GuardStyle.fold)
        q).rank =
    q.rank + 1
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.data_rank
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.data_rank' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.data_rank
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.diagonal : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (d : Hstar.Observation.Completion.Reflection.Spelling.Raw) {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d)
      x →
    ∀ (n : ℕ) (p : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Reflection.Finite.Sat h
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
            (Hstar.Observation.Completion.Reflection.Agreement.tight d
              { rank := n, body := Hstar.Observation.Completion.Reflection.Formal.second }))
          ((Hstar.Observation.Completion.embed TOP).pair p) ↔
        ¬Hstar.Observation.Completion.Reflection.Holds n p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.diagonal
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.diagonal
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.equivalent : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (d q : Hstar.Observation.Completion.Reflection.Spelling.Raw) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Agreement.tight d q))
      e ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Sequent.agreement
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d)
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q))
      e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.equivalent
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.equivalent
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.lower_bound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (d : Hstar.Observation.Completion.Reflection.Spelling.Raw) {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d)
      x →
    ∀ (n : ℕ) {m : ℕ},
      Hstar.Observation.Completion.Reflection.Defines m
          (Hstar.Observation.Completion.Reflection.Finite.Sat h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (Hstar.Observation.Completion.Reflection.Agreement.tight d
                { rank := n, body := Hstar.Observation.Completion.Reflection.Formal.second }))) →
        n + 1 ≤ m
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.lower_bound
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.lower_bound
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.optimal : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (d : Hstar.Observation.Completion.Reflection.Spelling.Raw) {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d)
      x →
    ∀ (n : ℕ),
      ¬Hstar.Observation.Completion.Reflection.Defines n
          (Hstar.Observation.Completion.Reflection.Finite.Sat h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (Hstar.Observation.Completion.Reflection.Agreement.tight d
                { rank := n, body := Hstar.Observation.Completion.Reflection.Formal.second })))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.optimal
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.optimal
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.witness : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (q : Hstar.Observation.Completion.Reflection.Spelling.Raw) (p : Hstar.Observation.Completion),
  ∃ w,
    Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Agreement.tight
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) q))
      (w.pair p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.witness
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.witness

/-! ## Hstar.Oracle.AgreementTests -/

/--
info: Hstar.Observation.Completion.Reflection.Agreement.rank : ∀ (d q : Hstar.Observation.Completion.Reflection.Spelling.Raw),
  (Hstar.Observation.Completion.Reflection.Agreement.tight d q).rank = max d.rank q.rank + 1
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.rank
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.rank' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.rank
/--
info: @Hstar.Observation.Completion.Reflection.Agreement.tight_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (d q : Hstar.Observation.Completion.Reflection.Spelling.Raw) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Agreement.tight d q))
      e ↔
    ∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Reflection.Finite.Sat h
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d) x →
        ((Hstar.Observation.Completion.Shallow.Basis.concrete.hd.app e).app x = Hstar.Observation.Completion.embed ⊥ ↔
          Hstar.Observation.Completion.Reflection.Finite.Sat h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q)
            (x.pair (Hstar.Observation.Completion.Shallow.Basis.concrete.tl.app e)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Agreement.tight_at
/--
info: 'Hstar.Observation.Completion.Reflection.Agreement.tight_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Agreement.tight_at

/-! ## Hstar.Oracle.AllNum -/

/--
info: Hstar.Observation.Completion.AllNum.exact_iff : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.AllNum.oracle.app (Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t)) =
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
    ∀ (n : ℕ),
      Hstar.Observation.Completion.AllNum.row Hstar.Observation.Completion.AllNum.oracle t n =
        Hstar.Observation.Completion.embed Hstar.Plotkin.idB
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.exact_iff
/--
info: 'Hstar.Observation.Completion.AllNum.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.exact_iff
/--
info: Hstar.Observation.Completion.AllNum.on_bot : Hstar.Observation.Completion.AllNum.oracle.app
    (Hstar.Observation.Completion.embed ⊥) =
  Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.on_bot
/--
info: 'Hstar.Observation.Completion.AllNum.on_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.on_bot
/--
info: @Hstar.Observation.Completion.AllNum.on_error : ∀ {b : Hstar.Observation.Behavior},
  Hstar.Quoting.CODE.app b = TOP →
    Hstar.Observation.Completion.AllNum.oracle.app (Hstar.Observation.Completion.embed b) =
      Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.on_error
/--
info: 'Hstar.Observation.Completion.AllNum.on_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.on_error
/--
info: Hstar.Observation.Completion.AllNum.reflect : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.AllNum.oracle.app (Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t)) =
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
    Hstar.Observation.Completion.AllNum.test =
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app
            Hstar.Observation.Completion.AllNum.test).app
        (Hstar.Observation.Completion.AllNum.eval t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.reflect
/--
info: 'Hstar.Observation.Completion.AllNum.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.reflect
/--
info: Hstar.Observation.Completion.AllNum.semi : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi).app
      (Hstar.Observation.Completion.AllNum.oracle.app x) =
    Hstar.Observation.Completion.AllNum.oracle.app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.semi
/--
info: 'Hstar.Observation.Completion.AllNum.semi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.semi

/-! ## Hstar.Oracle.AllNumExact -/

/--
info: Hstar.Observation.Completion.AllNum.exact_class : ∀ (p : ℕ → Prop),
  Hstar.Observation.Completion.AllNum.Exact p ↔
    ∃ u v, Hstar.EffectiveHierarchy.Coanalytic u ∧ Hstar.EffectiveHierarchy.Coanalytic v ∧ ∀ (n : ℕ), p n ↔ u n ∧ ¬v n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.exact_class
/--
info: 'Hstar.Observation.Completion.AllNum.exact_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.exact_class

/-! ## Hstar.Oracle.AllNumLower -/

/--
info: @Hstar.Observation.Completion.AllNum.accessible : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (n : ℕ),
      Hstar.Observation.Completion.AllNum.oracle.app
          (Hstar.Observation.Completion.embed
            (Hstar.PlotkinFlat.quote (Hstar.Observation.Completion.AllNum.program e n))) =
        if Acc r n then Hstar.Observation.Completion.embed Hstar.Plotkin.idB else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.accessible
/--
info: 'Hstar.Observation.Completion.AllNum.accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.accessible
/--
info: @Hstar.Observation.Completion.AllNum.answers : ∀ {p : ℕ → Prop},
  Hstar.EffectiveHierarchy.Coanalytic p → Hstar.Observation.Completion.AllNum.oracle.Answers p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.answers
/--
info: 'Hstar.Observation.Completion.AllNum.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.answers
/--
info: Hstar.Observation.Completion.AllNum.boolean : ∀ (p : ℕ → Prop),
  (∃ t, Hstar.Observation.Completion.AllNum.oracle.Decides t p) ↔ Hstar.EffectiveHierarchy.Hyperarithmetical p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.boolean
/--
info: 'Hstar.Observation.Completion.AllNum.boolean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.boolean

/-! ## Hstar.Oracle.AllNumUpper -/

/--
info: @Hstar.Observation.Completion.AllNum.coanalytic : ∀ {m : ℕ → Hstar.Term},
  (Primrec fun n => Hstar.PartrecCompiler.encodeTerm (m n)) →
    ∀ {a : ℕ → List Hstar.Term},
      (Primrec fun n => List.map Hstar.PartrecCompiler.encodeTerm (a n)) →
        Hstar.EffectiveHierarchy.Coanalytic fun n =>
          List.map Hstar.Observation.Code.ofTerm (a n) ∈
            ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote (m n))).app
                Hstar.Observation.Completion.AllNum.oracle).carrier
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.coanalytic
/--
info: 'Hstar.Observation.Completion.AllNum.coanalytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.coanalytic

/-! ## Hstar.Oracle.AnalyticPaths -/

/--
info: @Hstar.Observation.Completion.StreamOrder.analytic_paths : ∀ {α : Type} [inst : TopologicalSpace α] [DiscreteTopology α]
  {P : Set (ℕ → α)},
  MeasureTheory.AnalyticSet P →
    ∃ E, (∀ (i j : ℕ), IsOpen (E i j)) ∧ ∀ (s : ℕ → α), s ∈ P ↔ ∃ p, ∀ (n : ℕ), s ∈ E (p n) (p (n + 1))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.analytic_paths
/--
info: 'Hstar.Observation.Completion.StreamOrder.analytic_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.analytic_paths

/-! ## Hstar.Oracle.ArrowData -/

/--
info: Hstar.Observation.Completion.Shallow.Splits.arrow_domain : ∀ (a : Hstar.Observation.Completion),
  Hstar.Observation.Completion.A.app
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.typeArrow)).app a) =
    a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.arrow_domain
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.arrow_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.arrow_domain
/--
info: Hstar.Observation.Completion.Shallow.Splits.arrow_faithful : ∀ (q : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Shallow.Basis.Valid
      (Hstar.Observation.Completion.Shallow.transPred
        (Hstar.Observation.Completion.Shallow.Enumerated.language
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.typeArrow)).app
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)))
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.typeArrow)).comp
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))
          (Hstar.Observation.Completion.Shallow.Splits.fold Hstar.Observation.Completion.A))
        q) ↔
    Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.arrow_faithful
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.arrow_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.arrow_faithful
/--
info: @Hstar.Observation.Completion.Shallow.Splits.arrow_translation : ∀ {V : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Shallow.Splits.Uniform V →
    ∀ {q : Hstar.Power.Pred []} (p : Hstar.Power.Deriv Hstar.Power.Scope.full q),
      V
        (Hstar.Observation.Completion.Shallow.transPred
          (Hstar.Observation.Completion.Shallow.Enumerated.language
            ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.typeArrow)).app
              (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)))
            ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.typeArrow)).comp
              (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))
            (Hstar.Observation.Completion.Shallow.Splits.fold Hstar.Observation.Completion.A))
          q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.arrow_translation
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.arrow_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.arrow_translation
/--
info: @Hstar.Observation.Completion.Shallow.Splits.transport : ∀ {z s k r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    r.comp t = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) →
      Hstar.Observation.Completion.Shallow.Splits (t.app z) (t.comp s) (k.comp r)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.transport
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.transport

/-! ## Hstar.Oracle.AuditEquations -/

/--
info: @Hstar.Observation.Completion.Reflection.Audit.base : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D],
  Hstar.Observation.Completion.Reflection.Audit.Base D →
    ∀ {x y : Hstar.Term},
      Hstar.Observation.Completion.Reflection.Formal.Converts x y → Hstar.Algebra.denote x = Hstar.Algebra.denote y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.base
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.base' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.base
/--
info: @Hstar.Observation.Completion.Reflection.Audit.equations : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D]
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  Hstar.Observation.Completion.Reflection.Audit.Laws D a →
    ∀ {x y : Hstar.Term},
      Hstar.Observation.Completion.Reflection.Finite.Converts a x y → Hstar.Algebra.denote x = Hstar.Algebra.denote y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.equations
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.equations' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.equations

/-! ## Hstar.Oracle.AuditFresh -/

/--
info: @Hstar.Observation.Completion.Reflection.Audit.Equal.sound : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D],
  Hstar.Observation.Completion.Reflection.Audit.Base D →
    (∀ (z : D), Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.top) z = Hstar.Algebra.denote Hstar.Term.top) →
      ∀ {x y : Hstar.Expr ℕ},
        Hstar.Observation.Completion.Reflection.Audit.Equal x y →
          ∀ (e : ℕ → D), Hstar.Algebra.eval e x = Hstar.Algebra.eval e y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.Equal.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.Equal.sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.Equal.sound
/--
info: Hstar.Observation.Completion.Reflection.Audit.open_base : Hstar.Observation.Completion.Reflection.Audit.Base
  Hstar.Observation.Completion.Reflection.Audit.Open
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.open_base
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.open_base' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.open_base
/--
info: Hstar.Observation.Completion.Reflection.Audit.open_top : ∀ (x : Hstar.Observation.Completion.Reflection.Audit.Open),
  Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.top) x = Hstar.Algebra.denote Hstar.Term.top
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.open_top
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.open_top' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.open_top

/-! ## Hstar.Oracle.AuditPrograms -/

/--
info: @Hstar.Observation.Completion.Reflection.Audit.step_at : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D]
  (k r f b p x : D),
  Hstar.Algebra.app
      (Hstar.Algebra.app
        (Hstar.Algebra.app
          (Hstar.Algebra.app
            (Hstar.Algebra.app
              (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Observation.Completion.Shallow.Splits.stepTerm) k) r)
            f)
          b)
        p)
      x =
    Hstar.Algebra.app (Hstar.Algebra.app (Hstar.Algebra.app k x) (Hstar.Algebra.app f p))
      (Hstar.Algebra.app
        (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.b)
          (Hstar.Algebra.app (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.c) b) p))
        (Hstar.Algebra.app (Hstar.Algebra.app (Hstar.Algebra.app r f) b) p))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.step_at
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.step_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.step_at
/--
info: @Hstar.Observation.Completion.Reflection.Audit.unc_at : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D]
  (f x y : D),
  Hstar.Algebra.app
      (Hstar.Algebra.app (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Observation.Completion.Reflection.Finite.unc) f)
        x)
      y =
    Hstar.Algebra.app f (Hstar.Algebra.app (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.pair) y) x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.unc_at
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.unc_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.unc_at
/--
info: @Hstar.Observation.Completion.Reflection.Audit.unfold_fixed : ∀ {D : Type u_1} [inst : Hstar.CombinatoryAlgebra D]
  (f : D),
  Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.leastFixedPoint) f =
    Hstar.Algebra.app f (Hstar.Algebra.app (Hstar.Algebra.denote Hstar.Term.leastFixedPoint) f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.unfold_fixed
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.unfold_fixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.unfold_fixed

/-! ## Hstar.Oracle.AuditSpine -/

/--
info: Hstar.Observation.Completion.Reflection.Audit.consistent : ∀ (x t : Hstar.Term),
  have a := Hstar.Observation.Completion.Reflection.Audit.audited x t;
  ¬Hstar.Observation.Completion.Reflection.Board.Plus
      (Hstar.Observation.Completion.Reflection.Board.address a
        Hstar.Observation.Completion.Reflection.Spelling.Raw.unit)
      (Hstar.Observation.Completion.Reflection.Board.address a
        Hstar.Observation.Completion.Reflection.Spelling.Raw.absurd)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.consistent
/--
info: Hstar.Observation.Completion.Reflection.Audit.eliminate : ∀ (x t : Hstar.Term) {u v : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Converts (Hstar.Observation.Completion.Reflection.Finite.spine x t) u
      v →
    Hstar.Observation.Completion.Reflection.Audit.Equal (Hstar.Expr.const u) (Hstar.Expr.const v)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.eliminate
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.eliminate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.eliminate
/--
info: Hstar.Observation.Completion.Reflection.Audit.exact_iff : ∀ (x t u v : Hstar.Term),
  Hstar.Observation.Completion.Reflection.Finite.Converts (Hstar.Observation.Completion.Reflection.Audit.audited x t) u
      v ↔
    Hstar.Observation.Completion.Reflection.Audit.Equal (Hstar.Expr.const u) (Hstar.Expr.const v)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.exact_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.exact_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.exact_iff
/--
info: Hstar.Observation.Completion.Reflection.Audit.valid : ∀ (x t : Hstar.Term),
  (Hstar.Observation.Completion.Reflection.Audit.audited x t).Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Audit.valid
/--
info: 'Hstar.Observation.Completion.Reflection.Audit.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Audit.valid

/-! ## Hstar.Oracle.BinaryGeneration -/

/--
info: @Hstar.Observation.Completion.Generation.binary_induction : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion} (b : Hstar.Observation.Completion) {A : Hstar.Observation.Completion → Prop}
  {g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Guards A g →
      Hstar.Observation.Completion.Isolated A →
        (∀ (x : Hstar.Observation.Completion), D x → A x) →
          (∀ (x y : Hstar.Observation.Completion), A x → A y → A ((b.app x).app y)) →
            (Hstar.Observation.Completion.Generation.Covers g
                (Hstar.Observation.Completion.Generation.closeBinary e b) ↔
              ∀ (P : Hstar.Observation.Completion → Prop),
                (∀ (x : Hstar.Observation.Completion), D x → P x) →
                  (∀ (x y : Hstar.Observation.Completion), A x → A y → P x → P y → P ((b.app x).app y)) →
                    ∀ (x : Hstar.Observation.Completion), A x → P x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.binary_induction
/--
info: 'Hstar.Observation.Completion.Generation.binary_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.binary_induction
/--
info: @Hstar.Observation.Completion.Generation.closeBinary_eq : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion} (b : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.closeBinary e b =
      Hstar.Observation.Completion.Generation.boxes (Hstar.Observation.Completion.Generation.Generated D b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.closeBinary_eq
/--
info: 'Hstar.Observation.Completion.Generation.closeBinary_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.closeBinary_eq

/-! ## Hstar.Oracle.Bind -/

/--
info: Hstar.Observation.Completion.bind_reflect : ∀ (r : Hstar.Observation.Behavior) (x : Hstar.Observation.Completion),
  x ≤ Hstar.Observation.Completion.wellFoundedPart r ↔
    ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app x).app
        (Hstar.Observation.Completion.embed r) ≤
      Hstar.Observation.Completion.wellFoundedPart r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.bind_reflect
/--
info: 'Hstar.Observation.Completion.bind_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.bind_reflect
/--
info: Hstar.Observation.Completion.bind_residual : ∀ (r : Hstar.Observation.Behavior) {x : Hstar.Observation.Completion},
  ¬Hstar.Observation.Completion.embed TOP ≤ x →
    Hstar.Observation.Completion.ruleStep Set.univ
        (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.bind r)) x =
      Hstar.Observation.Completion.enumeration fun a => Hstar.Observation.Completion.embed (r.app a) ≤ x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.bind_residual
/--
info: 'Hstar.Observation.Completion.bind_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.bind_residual
/--
info: Hstar.Observation.Completion.wellFoundedPart_eq : ∀ (r : Hstar.Observation.Behavior),
  Hstar.Observation.Completion.wellFoundedPart r =
    Hstar.Observation.Completion.enumeration fun a =>
      Hstar.Observation.Completion.embed (r.app a) ≤ Hstar.Observation.Completion.wellFoundedPart r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.wellFoundedPart_eq
/--
info: 'Hstar.Observation.Completion.wellFoundedPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.wellFoundedPart_eq

/-! ## Hstar.Oracle.BindStrength -/

/--
info: Hstar.Observation.Completion.bind_complete : ∃ r,
  (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.bind r)).Additive ∧
    (∀ (p : ℕ → Prop),
        (Hstar.Observation.Completion.wellFoundedPart r).Answers p ↔ Hstar.EffectiveHierarchy.Coanalytic p) ∧
      (∀ (p : ℕ → Prop),
          (∃ t, (Hstar.Observation.Completion.wellFoundedPart r).Decides t p) ↔
            Hstar.EffectiveHierarchy.Hyperarithmetical p) ∧
        ∀ (b : Hstar.Observation.Behavior),
          Hstar.Observation.Completion.wellFoundedPart r ≠ Hstar.Observation.Completion.embed b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.bind_complete
/--
info: 'Hstar.Observation.Completion.bind_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.bind_complete

/-! ## Hstar.Oracle.BinderResidual -/

/--
info: Hstar.Observation.Completion.Kernel.bound_residual : ∀ (q z : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app q ≤ z ↔
    q ≤
      Hstar.Observation.Completion.Kernel.ceiling
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.b)).app
          (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div))
        z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.bound_residual
/--
info: 'Hstar.Observation.Completion.Kernel.bound_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.bound_residual
/--
info: Hstar.Observation.Completion.Kernel.bound_zero : ∀ (q : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app q =
      Hstar.Observation.Completion.embed ⊥ ↔
    q ≤
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.b)).app
        (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.bound_zero
/--
info: 'Hstar.Observation.Completion.Kernel.bound_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.bound_zero
/--
info: Hstar.Observation.Completion.Kernel.pair_residual : ∀ (q z : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.aConstructor)).app q ≤ z ↔
    q ≤ Hstar.Observation.Completion.Kernel.ceiling Hstar.Observation.Completion.Kernel.failure z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.pair_residual
/--
info: 'Hstar.Observation.Completion.Kernel.pair_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.pair_residual
/--
info: Hstar.Observation.Completion.Kernel.pair_section : ∀ (z : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.aConstructor)).app
      (Hstar.Observation.Completion.Kernel.ceiling Hstar.Observation.Completion.Kernel.failure z) =
    z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.pair_section
/--
info: 'Hstar.Observation.Completion.Kernel.pair_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.pair_section
/--
info: Hstar.Observation.Completion.Kernel.pair_test : (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.aConstructor)) =
  Hstar.Observation.Completion.Kernel.failure.annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.pair_test
/--
info: 'Hstar.Observation.Completion.Kernel.pair_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.pair_test
/--
info: Hstar.Observation.Completion.Kernel.pair_zero : ∀ (q : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.aConstructor)).app q =
      Hstar.Observation.Completion.embed ⊥ ↔
    q ≤ Hstar.Observation.Completion.Kernel.failure
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.pair_zero
/--
info: 'Hstar.Observation.Completion.Kernel.pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.pair_zero

/-! ## Hstar.Oracle.BisimQuotient -/

/--
info: @Hstar.Observation.Completion.Matching.denote_eq : ∀ {α : Type} {R : α → α → Prop} {a b : α},
  Hstar.Observation.Completion.Matching.denote R a = Hstar.Observation.Completion.Matching.denote R b ↔
    Hstar.Observation.Completion.Matching.Similar R R a b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.denote_eq
/--
info: 'Hstar.Observation.Completion.Matching.denote_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.denote_eq
/--
info: @Hstar.Observation.Completion.Matching.extensional : ∀ {α : Type} {R : α → α → Prop}
  {u v : Hstar.Observation.Completion.Matching.Object R},
  (∀ (w : Hstar.Observation.Completion.Matching.Object R),
      Hstar.Observation.Completion.Matching.Member w u ↔ Hstar.Observation.Completion.Matching.Member w v) →
    u = v
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.extensional
/--
info: 'Hstar.Observation.Completion.Matching.extensional' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.extensional

/-! ## Hstar.Oracle.BitStreams -/

/--
info: Hstar.Observation.Completion.StreamOrder.bit_separated : Hstar.Observation.Completion.StreamOrder.Separated
  Hstar.Observation.Completion.StreamOrder.bit
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.bit_separated
/--
info: 'Hstar.Observation.Completion.StreamOrder.bit_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.bit_separated
/--
info: @Hstar.Observation.Completion.StreamOrder.eitherBit_at : ∀ {s : ℕ → Bool} {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Names Hstar.Observation.Completion.StreamOrder.bit s x →
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤
        Hstar.Observation.Completion.StreamOrder.eitherBit.app x ↔
      s 0 = true ∨ s 1 = true)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.eitherBit_at
/--
info: 'Hstar.Observation.Completion.StreamOrder.eitherBit_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.eitherBit_at
/--
info: Hstar.Observation.Completion.StreamOrder.finite_not_expresses : ¬Hstar.Observation.Completion.StreamOrder.Expresses
    Hstar.Observation.Completion.StreamOrder.bit Hstar.Observation.Completion.StreamOrder.recurringᶜ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.finite_not_expresses
/--
info: 'Hstar.Observation.Completion.StreamOrder.finite_not_expresses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.finite_not_expresses
/--
info: Hstar.Observation.Completion.StreamOrder.recurring_expresses : Hstar.Observation.Completion.StreamOrder.Expresses
  Hstar.Observation.Completion.StreamOrder.bit Hstar.Observation.Completion.StreamOrder.recurring
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.recurring_expresses
/--
info: 'Hstar.Observation.Completion.StreamOrder.recurring_expresses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.recurring_expresses

/-! ## Hstar.Oracle.BoardAgreement -/

/--
info: Hstar.Observation.Completion.Reflection.Board.tight : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (q : Hstar.Observation.Completion.Reflection.Spelling.Raw),
  Hstar.Observation.Completion.Reflection.Board.Tight
    (Hstar.Observation.Completion.Reflection.Board.send (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q))
    (Hstar.Observation.Completion.Reflection.Board.send
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Board.small a q)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.tight
/--
info: 'Hstar.Observation.Completion.Reflection.Board.tight' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.tight
/--
info: @Hstar.Observation.Completion.Reflection.Board.tight_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (q : Hstar.Observation.Completion.Reflection.Spelling.Raw)
      (t : Hstar.Observation.Completion.Reflection.Board.Entry a),
      Hstar.Observation.Completion.Reflection.Board.Tight
          (Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q))
          t ↔
        t =
          Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (Hstar.Observation.Completion.Reflection.Board.small a q))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.tight_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.tight_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.tight_iff

/-! ## Hstar.Oracle.BoardAlign -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Align.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Align x y →
        ∃ m n,
          x =
              Hstar.Observation.Completion.Reflection.Board.tuple
                (Hstar.Observation.Completion.Reflection.Board.stage a m)
                (Hstar.Observation.Completion.Reflection.Board.stage a n) ∧
            y = Hstar.Observation.Completion.Reflection.Board.recordAt a m n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Align.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Align.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Align.read
/--
info: Hstar.Observation.Completion.Reflection.Board.align : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (m n : ℕ),
  Hstar.Observation.Completion.Reflection.Board.Align
    (Hstar.Observation.Completion.Reflection.Board.tuple (Hstar.Observation.Completion.Reflection.Board.stage a m)
      (Hstar.Observation.Completion.Reflection.Board.stage a n))
    (Hstar.Observation.Completion.Reflection.Board.recordAt a m n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.align
/--
info: 'Hstar.Observation.Completion.Reflection.Board.align' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.align

/-! ## Hstar.Oracle.BoardBlend -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.blend_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (m n : ℕ) (y : Hstar.Observation.Completion.Reflection.Finite.Program a),
      Hstar.Observation.Completion.Reflection.Board.Blend
          (Hstar.Observation.Completion.Reflection.Board.tuple (Hstar.Observation.Completion.Reflection.Board.stage a m)
            (Hstar.Observation.Completion.Reflection.Board.stage a n))
          y ↔
        y = Hstar.Observation.Completion.Reflection.Board.result a m n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.blend_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.blend_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.blend_iff

/-! ## Hstar.Oracle.BoardCompile -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.compile : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a)},
  Hstar.Observation.Completion.Reflection.Finite.Proves a p q →
    Hstar.Observation.Completion.Reflection.Board.Entails p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.compile
/--
info: 'Hstar.Observation.Completion.Reflection.Board.compile' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.compile
/--
info: Hstar.Observation.Completion.Reflection.Board.full : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Infer
    (Hstar.Observation.Completion.Reflection.Board.send
        (Hstar.Observation.Completion.Reflection.Sequent.context
          (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)).key
    (Hstar.Observation.Completion.Reflection.Board.send (Hstar.Observation.Completion.Reflection.Finite.output a p)).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.full

/-! ## Hstar.Oracle.BoardComplement -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.discard_sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid),
  Hstar.Observation.Completion.Reflection.Board.Discard a
    (Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Implies h))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.discard_sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.discard_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.discard_sound
/--
info: @Hstar.Observation.Completion.Reflection.Board.plus_discard : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  Hstar.Observation.Completion.Reflection.Board.Discard a Hstar.Observation.Completion.Reflection.Board.Plus
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.plus_discard
/--
info: 'Hstar.Observation.Completion.Reflection.Board.plus_discard' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.plus_discard
/--
info: Hstar.Observation.Completion.Reflection.Board.plus_full : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Plus
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.env
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) Γ))
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.query a
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.plus_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.plus_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.plus_full
/--
info: @Hstar.Observation.Completion.Reflection.Board.plus_sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a} (h : a.Valid),
  Hstar.Observation.Completion.Reflection.Board.Plus x y →
    Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Implies h) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.plus_sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.plus_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.plus_sound
/--
info: @Hstar.Observation.Completion.Reflection.Board.with_closed : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {policy :
    (Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a → Prop) →
      Prop},
  Hstar.Observation.Completion.Reflection.Board.Closed (Hstar.Observation.Completion.Reflection.Board.WithRules policy)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.with_closed
/--
info: 'Hstar.Observation.Completion.Reflection.Board.with_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.with_closed

/-! ## Hstar.Oracle.BoardEntry -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.agree_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀
      (d p :
        Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a))
      (z : Hstar.Observation.Completion.Reflection.Board.Entry a),
      Hstar.Observation.Completion.Reflection.Board.Agree (Hstar.Observation.Completion.Reflection.Board.send d)
          (Hstar.Observation.Completion.Reflection.Board.send p) z ↔
        z =
          Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Sequent.agreement d p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.agree_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.agree_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.key_injective : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid → Function.Injective fun p => (Hstar.Observation.Completion.Reflection.Board.send p).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.key_injective
/--
info: 'Hstar.Observation.Completion.Reflection.Board.key_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.key_injective

/-! ## Hstar.Oracle.BoardExistence -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.fixed_compile : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a)},
  Hstar.Observation.Completion.Reflection.Finite.Proves a p q →
    Hstar.Observation.Completion.Reflection.Board.FixedHead (Hstar.Observation.Completion.Reflection.Board.send p).key
      (Hstar.Observation.Completion.Reflection.Board.send q).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fixed_compile
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fixed_compile' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fixed_compile
/--
info: @Hstar.Observation.Completion.Reflection.Board.fixed_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (x y : Hstar.Observation.Completion.Reflection.Finite.Program a),
      Hstar.Observation.Completion.Reflection.Board.FixedHead x y ↔
        Hstar.Observation.Completion.Reflection.Board.Infer x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fixed_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fixed_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.fixed_read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.FixedHead x y →
        Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Proves a) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fixed_read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fixed_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fixed_read
/--
info: @Hstar.Observation.Completion.Reflection.Board.logic : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {test :
    Hstar.Observation.Completion.Reflection.Board.Entry a →
      Hstar.Observation.Completion.Reflection.Board.Entry a → Prop}
  {facts :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic
    (Hstar.Observation.Completion.Reflection.Board.derives test facts)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.logic
/--
info: 'Hstar.Observation.Completion.Reflection.Board.logic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.logic

/-! ## Hstar.Oracle.BoardLevels -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Level.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Level x →
    ∃ n, x = Hstar.Observation.Completion.Reflection.Board.stage a n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Level.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Level.read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Level.read
/--
info: @Hstar.Observation.Completion.Reflection.Board.stage_injective : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid → Function.Injective (Hstar.Observation.Completion.Reflection.Board.stage a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.stage_injective
/--
info: 'Hstar.Observation.Completion.Reflection.Board.stage_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.stage_injective
/--
info: @Hstar.Observation.Completion.Reflection.Board.tuple_eq : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  (x y u v : Hstar.Observation.Completion.Reflection.Finite.Program a),
  Hstar.Observation.Completion.Reflection.Board.tuple x y = Hstar.Observation.Completion.Reflection.Board.tuple u v ↔
    x = u ∧ y = v
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.tuple_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Board.tuple_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.tuple_eq

/-! ## Hstar.Oracle.BoardPads -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Pad.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {x f : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Pad x f →
        ∃ n k,
          x =
              Hstar.Observation.Completion.Reflection.Board.tuple
                (Hstar.Observation.Completion.Reflection.Board.stage a n)
                (Hstar.Observation.Completion.Reflection.Board.stage a (n + k)) ∧
            f =
              Hstar.Observation.Completion.Reflection.Finite.code a
                (Hstar.Observation.Completion.Reflection.Merge.pad k n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Pad.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Pad.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Pad.read
/--
info: @Hstar.Observation.Completion.Reflection.Board.Rise.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x f : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Rise x f →
    ∃ n,
      x = Hstar.Observation.Completion.Reflection.Board.stage a n ∧
        f =
          Hstar.Observation.Completion.Reflection.Finite.code a
            (Hstar.Observation.Completion.Reflection.Merge.promoteOne n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Rise.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Rise.read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Rise.read
/--
info: @Hstar.Observation.Completion.Reflection.Board.Same.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x f : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Same x f →
    ∃ n,
      x = Hstar.Observation.Completion.Reflection.Board.stage a n ∧
        f = Hstar.Observation.Completion.Reflection.Finite.code a (Hstar.Observation.Completion.Reflection.Merge.same n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Same.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Same.read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Same.read

/-! ## Hstar.Oracle.BoardRead -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Infer.read : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Infer x y →
        Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Proves a) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Infer.read
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Infer.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Infer.read
/--
info: @Hstar.Observation.Completion.Reflection.Board.consistency : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ¬Hstar.Observation.Completion.Reflection.Board.Entails
        (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
          (Hstar.Observation.Completion.Reflection.Finite.Program a))
        (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
          (Hstar.Observation.Completion.Reflection.Finite.Program a))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.consistency
/--
info: 'Hstar.Observation.Completion.Reflection.Board.consistency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.consistency
/--
info: @Hstar.Observation.Completion.Reflection.Board.exact_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀
      (p q :
        Hstar.Observation.Completion.Reflection.Sequent.Cell
          (Hstar.Observation.Completion.Reflection.Finite.Program a)),
      Hstar.Observation.Completion.Reflection.Board.Entails p q ↔
        Hstar.Observation.Completion.Reflection.Finite.Proves a p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.exact_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.exact_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.sound : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  (h : a.Valid)
  {p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a)},
  Hstar.Observation.Completion.Reflection.Board.Entails p q →
    Hstar.Observation.Completion.Reflection.Finite.Implies h p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.sound

/-! ## Hstar.Oracle.BoardRules -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.demand_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (n : ℕ)
  (x : Hstar.Observation.Completion.Reflection.Finite.Program a),
  Hstar.Observation.Completion.Reflection.Board.demand (Hstar.Observation.Completion.Reflection.Board.stage a n) x =
    Hstar.Observation.Completion.Reflection.Board.send (Hstar.Observation.Completion.Reflection.Sequent.challenge n x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.demand_at
/--
info: 'Hstar.Observation.Completion.Reflection.Board.demand_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.demand_at

/-! ## Hstar.Oracle.BoardShortcut -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.fast_consistent : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ¬Hstar.Observation.Completion.Reflection.Board.Fast
        (Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
              (Hstar.Observation.Completion.Reflection.Finite.Program a))).key
        (Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
              (Hstar.Observation.Completion.Reflection.Finite.Program a))).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fast_consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fast_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fast_consistent
/--
info: Hstar.Observation.Completion.Reflection.Board.fast_full : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Fast
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.env
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) Γ))
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.query a
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fast_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fast_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fast_full
/--
info: @Hstar.Observation.Completion.Reflection.Board.fast_sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Fast x y →
    Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Implies h) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.fast_sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.fast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.fast_sound
/--
info: @Hstar.Observation.Completion.Reflection.Board.replace_initial : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Initial x y → Hstar.Observation.Completion.Reflection.Board.Fast x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.replace_initial
/--
info: 'Hstar.Observation.Completion.Reflection.Board.replace_initial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.replace_initial
/--
info: @Hstar.Observation.Completion.Reflection.Board.smaller : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below a f g →
    Hstar.Observation.Completion.Reflection.Board.Fast
        (Hstar.Observation.Completion.Reflection.Board.address a
          (Hstar.Observation.Completion.Reflection.Finite.shortStep a g))
        (Hstar.Observation.Completion.Reflection.Board.address a
          (Hstar.Observation.Completion.Reflection.Finite.shortGoal a)) →
      Hstar.Observation.Completion.Reflection.Board.Fast
        (Hstar.Observation.Completion.Reflection.Board.address a
          (Hstar.Observation.Completion.Reflection.Finite.shortStep a f))
        (Hstar.Observation.Completion.Reflection.Board.address a
          (Hstar.Observation.Completion.Reflection.Finite.shortGoal a))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.smaller
/--
info: 'Hstar.Observation.Completion.Reflection.Board.smaller' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.smaller

/-! ## Hstar.Oracle.BoardSolvable -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.named_contains : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Plus x y → Hstar.Observation.Completion.Reflection.Board.Named x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.named_contains
/--
info: 'Hstar.Observation.Completion.Reflection.Board.named_contains' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.named_contains
/--
info: @Hstar.Observation.Completion.Reflection.Board.named_discard : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  Hstar.Observation.Completion.Reflection.Board.Discard a Hstar.Observation.Completion.Reflection.Board.Named
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.named_discard
/--
info: 'Hstar.Observation.Completion.Reflection.Board.named_discard' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.named_discard
/--
info: Hstar.Observation.Completion.Reflection.Board.named_full : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Named
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.env
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) Γ))
    (Hstar.Observation.Completion.Reflection.Board.address a
      (Hstar.Observation.Completion.Reflection.Spelling.query a
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.named_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.named_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.named_full
/--
info: @Hstar.Observation.Completion.Reflection.Board.named_sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Named x y →
    Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Implies h) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.named_sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.named_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.named_sound

/-! ## Hstar.Oracle.BoardTable -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.check_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (d q z : Hstar.Observation.Completion.Reflection.Board.Entry a),
      Hstar.Observation.Completion.Reflection.Board.Table.Check d q z ↔
        Hstar.Observation.Completion.Reflection.Board.Agree d q z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.check_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.check_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.marked_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (x : Hstar.Observation.Completion.Reflection.Finite.Program a),
      Hstar.Observation.Completion.Reflection.Board.Table.Marked x ↔
        Hstar.Observation.Completion.Reflection.Board.Level x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.marked_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.marked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.marked_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.product_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (p q z : Hstar.Observation.Completion.Reflection.Board.Entry a),
      Hstar.Observation.Completion.Reflection.Board.Table.Product p q z ↔
        Hstar.Observation.Completion.Reflection.Board.Conj p q z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.product_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.product_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.product_iff

/-! ## Hstar.Oracle.BoardTight -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.direct_compile : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a)},
  Hstar.Observation.Completion.Reflection.Finite.Proves a p q →
    Hstar.Observation.Completion.Reflection.Board.Direct (Hstar.Observation.Completion.Reflection.Board.send p).key
      (Hstar.Observation.Completion.Reflection.Board.send q).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.direct_compile
/--
info: 'Hstar.Observation.Completion.Reflection.Board.direct_compile' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.direct_compile
/--
info: Hstar.Observation.Completion.Reflection.Board.direct_full : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Direct
    (Hstar.Observation.Completion.Reflection.Finite.code a
      (Hstar.Observation.Completion.Reflection.Spelling.env
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) Γ).key)
    (Hstar.Observation.Completion.Reflection.Finite.code a
      (Hstar.Observation.Completion.Reflection.Spelling.query a
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p).key)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.direct_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.direct_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.direct_full
/--
info: @Hstar.Observation.Completion.Reflection.Board.direct_sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Direct x y →
    Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Implies h) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.direct_sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.direct_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.direct_sound
/--
info: @Hstar.Observation.Completion.Reflection.Board.small_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (q : Hstar.Observation.Completion.Reflection.Spelling.Raw) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Board.small a q))
      e ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Sequent.agreement
        (Hstar.Observation.Completion.Reflection.Finite.guardCell a)
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q))
      e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.small_at
/--
info: 'Hstar.Observation.Completion.Reflection.Board.small_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.small_at

/-! ## Hstar.Oracle.BoardTwenty -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.full : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      Hstar.Observation.Completion.Reflection.Board.Table.Proof
        (Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Sequent.context
              (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)).key
        (Hstar.Observation.Completion.Reflection.Board.send
            (Hstar.Observation.Completion.Reflection.Finite.output a p)).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.full
/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.proof_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (x y : Hstar.Observation.Completion.Reflection.Finite.Program a),
      Hstar.Observation.Completion.Reflection.Board.Table.Proof x y ↔
        Hstar.Observation.Completion.Reflection.Board.Infer x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.proof_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.proof_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.proof_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.Table.sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {x y : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Table.Proof x y →
        Hstar.Observation.Completion.Reflection.Board.View (Hstar.Observation.Completion.Reflection.Finite.Proves a) x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Table.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Table.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Table.sound

/-! ## Hstar.Oracle.BoardZeros -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.extensional_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (f g : Hstar.Term),
      Hstar.Observation.Completion.Reflection.Board.Inclusion
          (Hstar.Observation.Completion.Reflection.Finite.extensional a) f g ↔
        Hstar.Observation.Completion.DataTerms.value g ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
            (Hstar.Observation.Completion.DataTerms.value f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.extensional_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.extensional_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.extensional_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.strict : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    Hstar.Observation.Completion.Reflection.Board.Inclusion
        (Hstar.Observation.Completion.Reflection.Finite.extensional a) Hstar.Term.identity Hstar.Term.div ∧
      Hstar.Observation.Completion.Reflection.Board.Inclusion
          (Hstar.Observation.Completion.Reflection.Finite.extensional a) Hstar.Term.div Hstar.Term.identity ∧
        ¬Hstar.Observation.Completion.DataTerms.value Hstar.Term.div ≤
            Hstar.Observation.Completion.DataTerms.value Hstar.Term.identity
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.strict
/--
info: 'Hstar.Observation.Completion.Reflection.Board.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.strict
/--
info: @Hstar.Observation.Completion.Reflection.Board.zero_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (f g : Hstar.Term),
      (Hstar.Observation.Completion.DataTerms.value g ≤
            (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
              (Hstar.Observation.Completion.DataTerms.value f) →
          Hstar.Observation.Completion.Reflection.Finite.Below a g (Hstar.Term.div.comp f)) →
        (Hstar.Observation.Completion.Reflection.Board.Inclusion a f g ↔
          Hstar.Observation.Completion.DataTerms.value g ≤
            (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
              (Hstar.Observation.Completion.DataTerms.value f))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.zero_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.zero_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.zero_order : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {f g : Hstar.Term},
      Hstar.Observation.Completion.Reflection.Board.Inclusion a f g →
        Hstar.Observation.Completion.DataTerms.value g ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
            (Hstar.Observation.Completion.DataTerms.value f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.zero_order
/--
info: 'Hstar.Observation.Completion.Reflection.Board.zero_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.zero_order

/-! ## Hstar.Oracle.BohmSeparation -/

/--
info: Hstar.Oracle.BohmSeparation.bohm_separate_finite : ∀ (t : Hstar.Oracle.PureNormal 0)
  (others : List (Hstar.Oracle.PureNormal 0)),
  (∀ u ∈ others, Hstar.Oracle.PureNormal.denote Fin.elim0 u ≠ Hstar.Oracle.PureNormal.denote Fin.elim0 t) →
    ∃ sep,
      sep.app (Hstar.Oracle.PureNormal.denote Fin.elim0 t) = Hstar.Algebra.denote Hstar.Term.identity ∧
        (∀ u ∈ others, sep.app (Hstar.Oracle.PureNormal.denote Fin.elim0 u) = ⊥) ∧ sep.app ⊥ = ⊥ ∧ sep.app TOP = TOP
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.bohm_separate_finite
/--
info: 'Hstar.Oracle.BohmSeparation.bohm_separate_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.bohm_separate_finite
/--
info: Hstar.Oracle.BohmSeparation.cLeTest_spec : Hstar.TestingLogic.IsTest Hstar.Oracle.BohmSeparation.cLeTest ∧
  Hstar.Oracle.BohmSeparation.cLeTest.app (Hstar.Algebra.denote Hstar.Term.c) =
      Hstar.Algebra.denote Hstar.Term.identity ∧
    ∀ (x : Hstar.Observation.Behavior),
      Hstar.Oracle.BohmSeparation.cLeTest.app x ≤ Hstar.Algebra.denote Hstar.Term.identity ↔
        x ≤ Hstar.Algebra.denote Hstar.Term.c
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.cLeTest_spec
/--
info: 'Hstar.Oracle.BohmSeparation.cLeTest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.cLeTest_spec
/--
info: Hstar.Oracle.BohmSeparation.ciLeTest_spec : Hstar.TestingLogic.IsTest Hstar.Oracle.BohmSeparation.ciLeTest ∧
  Hstar.Oracle.BohmSeparation.ciLeTest.app (Hstar.Algebra.denote Hstar.Term.box) =
      Hstar.Algebra.denote Hstar.Term.identity ∧
    ∀ (x : Hstar.Observation.Behavior),
      Hstar.Oracle.BohmSeparation.ciLeTest.app x ≤ Hstar.Algebra.denote Hstar.Term.identity ↔
        x ≤ Hstar.Algebra.denote Hstar.Term.box
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.ciLeTest_spec
/--
info: 'Hstar.Oracle.BohmSeparation.ciLeTest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.ciLeTest_spec
/--
info: Hstar.Oracle.BohmSeparation.no_eq_all_normal : ∀ (eq : Hstar.Observation.Behavior),
  ¬∀ (x y : Hstar.Observation.Behavior),
      Hstar.Oracle.IsNormal x →
        Hstar.Oracle.IsNormal y →
          (x = y → (eq.app x).app y = Hstar.Algebra.denote Hstar.Term.identity) ∧ (x ≠ y → (eq.app x).app y = ⊥)
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.no_eq_all_normal
/--
info: 'Hstar.Oracle.BohmSeparation.no_eq_all_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.no_eq_all_normal
/--
info: Hstar.Oracle.BohmSeparation.no_testable_all_normal : ∀ (cast test : Hstar.Observation.Behavior),
  Hstar.TypeConstruction.IsClosure cast →
    Hstar.TestingLogic.IsTest test →
      ¬∀ (x : Hstar.Observation.Behavior), cast.app x = x ∧ Hstar.TestingLogic.Passes test x ↔ Hstar.Oracle.IsNormal x
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.no_testable_all_normal
/--
info: 'Hstar.Oracle.BohmSeparation.no_testable_all_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.no_testable_all_normal
/--
info: Hstar.Oracle.BohmSeparation.not_top_le_foldJoin_pureNormal : ∀ (L : List (Hstar.Oracle.PureNormal 0)),
  ¬TOP ≤ Hstar.Oracle.BohmSeparation.foldJoin (List.map (fun t => Hstar.Oracle.PureNormal.denote Fin.elim0 t) L)
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.not_top_le_foldJoin_pureNormal
/--
info: 'Hstar.Oracle.BohmSeparation.not_top_le_foldJoin_pureNormal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.not_top_le_foldJoin_pureNormal
/--
info: Hstar.Oracle.BohmSeparation.projLeTest_spec : ∀ (k : ℕ) (i : Fin k),
  Hstar.TestingLogic.IsTest (Hstar.Oracle.BohmSeparation.projLeTest k i) ∧
    (Hstar.Oracle.BohmSeparation.projLeTest k i).app
          (Hstar.Oracle.PureNormal.denote Fin.elim0 (Hstar.Oracle.BohmSeparation.projNormal k i)) =
        Hstar.Algebra.denote Hstar.Term.identity ∧
      ∀ (x : Hstar.Observation.Behavior),
        (Hstar.Oracle.BohmSeparation.projLeTest k i).app x ≤ Hstar.Algebra.denote Hstar.Term.identity ↔
          x ≤ Hstar.Oracle.PureNormal.denote Fin.elim0 (Hstar.Oracle.BohmSeparation.projNormal k i)
-/
#guard_msgs in
#check @Hstar.Oracle.BohmSeparation.projLeTest_spec
/--
info: 'Hstar.Oracle.BohmSeparation.projLeTest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.BohmSeparation.projLeTest_spec

/-! ## Hstar.Oracle.BoundPairs -/

/--
info: Hstar.Observation.Completion.boundPairs_diagonal : Hstar.Observation.Completion.embed
    (Hstar.Algebra.denote
      (Hstar.Observation.Completion.boundPairs.app
        (Hstar.ClosedLambda.termOf Hstar.Observation.Completion.diagonalStep))) =
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_diagonal
/--
info: 'Hstar.Observation.Completion.boundPairs_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_diagonal
/--
info: Hstar.Observation.Completion.boundPairs_eq : Hstar.Observation.Completion.embed
    (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs) =
  ⨆ x, x.annihilator.pair x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_eq
/--
info: 'Hstar.Observation.Completion.boundPairs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_eq
/--
info: Hstar.Observation.Completion.boundPairs_inf : ∀ (f : Hstar.Observation.Completion)
  (g : Hstar.Observation.Completion → Hstar.Observation.Completion),
  (∀ (x : Hstar.Observation.Completion), (f.app x.annihilator).app x = (g x).annihilator) →
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app f =
      (⨅ x, g x).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_inf
/--
info: 'Hstar.Observation.Completion.boundPairs_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_inf
/--
info: Hstar.Observation.Completion.boundPairs_le_iff : ∀ (f z : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app f ≤ z ↔
    ∀ (h x : Hstar.Observation.Completion), h.app x = Hstar.Observation.Completion.embed ⊥ → (f.app h).app x ≤ z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_le_iff
/--
info: 'Hstar.Observation.Completion.boundPairs_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_le_iff
/--
info: Hstar.Observation.Completion.boundPairs_order : ∀ (t y : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app
            ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.orderStep).app t)).app
        y =
      Hstar.Observation.Completion.embed ⊥ ↔
    ∀ (x : Hstar.Observation.Completion), (t.app x).app y ≤ x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_order
/--
info: 'Hstar.Observation.Completion.boundPairs_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_order
/--
info: Hstar.Observation.Completion.boundPairs_residual : ∀ (t : Hstar.Observation.Completion),
  (∀ (x : Hstar.Observation.Completion), (t.app x).Additive) →
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app
        ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.orderStep).app t) =
      (⨅ x, Hstar.Observation.Completion.ruleStep Set.univ (t.app x) x).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boundPairs_residual
/--
info: 'Hstar.Observation.Completion.boundPairs_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boundPairs_residual
/--
info: Hstar.Observation.Completion.no_annihilator_program : ¬∃ f,
    ∀ (x : Hstar.Observation.Completion), f.app x = x.annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_annihilator_program
/--
info: 'Hstar.Observation.Completion.no_annihilator_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_annihilator_program

/-! ## Hstar.Oracle.Boundedness -/

/--
info: @Hstar.QLess.ComputesPredicate.bounded : ∀ {t : Hstar.Term} {P : ℕ → Prop},
  Hstar.QLess.ComputesPredicate t P →
    ∃ o,
      Hstar.EffectiveHierarchy.Presented o ∧
        ∀ (n : ℕ),
          Hstar.QLess.sem (Hstar.QLess.stage o) (t.app (Hstar.PartrecCompiler.numTerm n)) =
            Hstar.QLess.sem Hstar.QLess.qlessTable (t.app (Hstar.PartrecCompiler.numTerm n))
-/
#guard_msgs in
#check @Hstar.QLess.ComputesPredicate.bounded
/--
info: 'Hstar.QLess.ComputesPredicate.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.ComputesPredicate.bounded
/--
info: @Hstar.QLess.Refutation.delay : ∀ {e : ℕ → ℕ → Prop} {root : ℕ → ℕ} {x : Hstar.QLess.Refutation.Node}
  (hx : Acc (Hstar.QLess.Refutation.move e root) x) {j : Ordinal.{0}},
  0 < x.1 → ¬Acc e x.2.1 → (∀ b ∈ x.2.2, Hstar.QLess.Refutation.Active j b) → j ≤ hx.rank
-/
#guard_msgs in
#check @Hstar.QLess.Refutation.delay
/--
info: 'Hstar.QLess.Refutation.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Refutation.delay
/--
info: @Hstar.QLess.bounded_rows : ∀ {S : Set ℕ},
  S ⊆ Hstar.QLess.Trees.tableIndex →
    (Hstar.EffectiveHierarchy.Coanalytic fun k => k ∉ S) →
      ∃ o, Hstar.EffectiveHierarchy.Presented o ∧ S ⊆ Hstar.QLess.rows o
-/
#guard_msgs in
#check @Hstar.QLess.bounded_rows
/--
info: 'Hstar.QLess.bounded_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.bounded_rows

/-! ## Hstar.Oracle.Callback -/

/--
info: Hstar.Observation.Completion.enumeration_callback : ∀ (p : Hstar.Observation.Behavior → Prop)
  (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.enumeration p).app f = ⨆ x, ⨆ (_ : p x), f.app (Hstar.Observation.Completion.embed x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.enumeration_callback
/--
info: 'Hstar.Observation.Completion.enumeration_callback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.enumeration_callback
/--
info: Hstar.Observation.Completion.enumeration_not_closure : ∀ (p : Hstar.Observation.Behavior → Prop),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
      (Hstar.Observation.Completion.enumeration p) ≠
    Hstar.Observation.Completion.enumeration p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.enumeration_not_closure
/--
info: 'Hstar.Observation.Completion.enumeration_not_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.enumeration_not_closure
/--
info: @Hstar.Observation.Completion.enumeration_surjective : ∀ {p : Hstar.Observation.Behavior → Prop},
  (∃ x, p x) →
    ∀ (a : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.enumeration p).app
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app a) =
        a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.enumeration_surjective
/--
info: 'Hstar.Observation.Completion.enumeration_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.enumeration_surjective
/--
info: Hstar.Observation.Completion.wellFoundedPart_additive : ∀ (r : Hstar.Observation.Behavior),
  (Hstar.Observation.Completion.wellFoundedPart r).Additive
-/
#guard_msgs in
#check @Hstar.Observation.Completion.wellFoundedPart_additive
/--
info: 'Hstar.Observation.Completion.wellFoundedPart_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.wellFoundedPart_additive
/--
info: Hstar.Observation.Completion.wellFoundedPart_boox : ∀ (r : Hstar.Observation.Behavior),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app
      (Hstar.Observation.Completion.wellFoundedPart r) =
    Hstar.Observation.Completion.wellFoundedPart r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.wellFoundedPart_boox
/--
info: 'Hstar.Observation.Completion.wellFoundedPart_boox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.wellFoundedPart_boox

/-! ## Hstar.Oracle.CanonicalNames -/

/--
info: Hstar.Observation.Completion.Cut.canonical_dual : ∀ (p : ℕ → Prop) (n : ℕ),
  (Hstar.Observation.Completion.Cut.name p).annihilator.app
        (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.eqC.app (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed ⊥ ↔
    ¬p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.canonical_dual
/--
info: 'Hstar.Observation.Completion.Cut.canonical_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.canonical_dual
/--
info: Hstar.Observation.Completion.Cut.no_canonical_totality : ¬∃ f,
    ∀ (p : ℕ → Prop),
      Hstar.Observation.Completion.Cut.act f (Hstar.Observation.Completion.Cut.name p) ≠
          Hstar.Observation.Completion.embed ⊥ ↔
        ∀ (n : ℕ), p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.no_canonical_totality
/--
info: 'Hstar.Observation.Completion.Cut.no_canonical_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.no_canonical_totality
/--
info: Hstar.Observation.Completion.Cut.no_normalizer : ¬∃ f,
    ∀ (x : Hstar.Observation.Completion), f.app x = Hstar.Observation.Completion.Cut.normalize x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.no_normalizer
/--
info: 'Hstar.Observation.Completion.Cut.no_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.no_normalizer

/-! ## Hstar.Oracle.CertificateLimits -/

/--
info: @Hstar.QLess.certificate_bound : ∀ {e : ℕ → Bool},
  Computable e →
    ∀ {accept : ℕ → ℕ → Prop},
      (Hstar.EffectiveHierarchy.Arithmetical fun x p => accept p.1 p.2) →
        ∀ (sound : ∀ (n c : ℕ), accept n c → Acc (fun i j => e (Nat.pair j i) = true) n),
          ∃ o, Hstar.EffectiveHierarchy.Presented o ∧ ∀ (n c : ℕ) (h : accept n c), ⋯.rank < o
-/
#guard_msgs in
#check @Hstar.QLess.certificate_bound
/--
info: 'Hstar.QLess.certificate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.certificate_bound
/--
info: Hstar.QLess.incomplete_certificates : ∃ e root,
  Primrec e ∧
    Primrec root ∧
      ∀ (accept : ℕ → ℕ → Prop),
        (Hstar.EffectiveHierarchy.Arithmetical fun x p => accept p.1 p.2) →
          (∀ (k c : ℕ), accept k c → Acc (fun i j => e (Nat.pair j i) = true) (root k)) →
            ∃ k, Acc (fun i j => e (Nat.pair j i) = true) (root k) ∧ ∀ (c : ℕ), ¬accept k c
-/
#guard_msgs in
#check @Hstar.QLess.incomplete_certificates
/--
info: 'Hstar.QLess.incomplete_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.incomplete_certificates

/-! ## Hstar.Oracle.Certificates -/

/--
info: @Hstar.Observation.Completion.Additive.eq_annihilator : ∀ {h : Hstar.Observation.Completion},
  h.Additive →
    (∀ (y : Hstar.Observation.Completion),
        h.app y = Hstar.Observation.Completion.embed ⊥ ∨ h.app y = Hstar.Observation.Completion.embed TOP) →
      h = (Hstar.Observation.Completion.ruleStep Set.univ h (Hstar.Observation.Completion.embed ⊥)).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.eq_annihilator
/--
info: 'Hstar.Observation.Completion.Additive.eq_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.eq_annihilator
/--
info: @Hstar.Observation.Completion.Additive.greatest_fixed_test : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    IsGreatest {h | h.Additive ∧ h.comp f = h} (Hstar.Observation.Completion.inductiveSup Set.univ f).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.greatest_fixed_test
/--
info: 'Hstar.Observation.Completion.Additive.greatest_fixed_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.greatest_fixed_test
/--
info: @Hstar.Observation.Completion.Additive.pullback : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    ∀ (x : Hstar.Observation.Completion),
      x.annihilator.comp f = (Hstar.Observation.Completion.ruleStep Set.univ f x).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.pullback
/--
info: 'Hstar.Observation.Completion.Additive.pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.pullback
/--
info: Hstar.Observation.Completion.annihilator_inf : ∀ (x y : Hstar.Observation.Completion),
  (x ⊓ y).annihilator = x.annihilator ⊔ y.annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.annihilator_inf
/--
info: 'Hstar.Observation.Completion.annihilator_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.annihilator_inf
/--
info: @Hstar.Observation.Completion.annihilator_le_iff : ∀ {x y : Hstar.Observation.Completion},
  x.annihilator ≤ y.annihilator ↔ y ≤ x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.annihilator_le_iff
/--
info: 'Hstar.Observation.Completion.annihilator_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.annihilator_le_iff
/--
info: Hstar.Observation.Completion.greatest_certificate : ∀ (f a : Hstar.Observation.Completion),
  IsGreatest {h | h.Additive ∧ h.comp a ≤ h ∧ h ≤ h.comp f} (f.mixedSup a).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.greatest_certificate
/--
info: 'Hstar.Observation.Completion.greatest_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.greatest_certificate

/-! ## Hstar.Oracle.ChurchAlias -/

/--
info: Hstar.Observation.Completion.GoalCode.Church.false_leaf : Hstar.Observation.Completion.GoalCode.Church.index.app
      Hstar.Observation.Completion.GoalCode.Church.forged =
    Hstar.PartrecCompiler.num (Hstar.PartrecCompiler.encodeTerm Hstar.Term.k) ∧
  Hstar.Observation.Completion.GoalCode.Church.eval.app Hstar.Observation.Completion.GoalCode.Church.forged = ⊥ ∧
    Hstar.Observation.Completion.GoalCode.Church.kit.code Hstar.Term.k ≤
        Hstar.Observation.Completion.GoalCode.Church.kit.cast.app Hstar.Observation.Completion.GoalCode.Church.forged ∧
      ¬Hstar.Observation.Completion.embed (Hstar.Observation.Completion.GoalCode.Church.kit.code Hstar.Term.k).box ≤
          Hstar.Observation.Completion.GoalCode.Church.kit.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.false_leaf
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.false_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.false_leaf
/--
info: Hstar.Observation.Completion.GoalCode.Church.forged_rejected : ¬Hstar.Observation.Completion.embed
      Hstar.Observation.Completion.GoalCode.Church.forged.box ≤
    Hstar.Observation.Completion.GoalCode.Church.kit.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.forged_rejected
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.forged_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.forged_rejected
/--
info: Hstar.Observation.Completion.GoalCode.Church.larger_fixed : ∃ x,
  Hstar.Observation.Completion.GoalCode.Church.kit.code Hstar.Term.k < x ∧
    Hstar.Observation.Completion.GoalCode.Church.kit.cast.app x = x ∧
      Hstar.Observation.Completion.GoalCode.Church.kit.tag.app x =
        Hstar.PartrecCompiler.num (Hstar.PartrecCompiler.encodeTerm Hstar.Term.k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.larger_fixed
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.larger_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.larger_fixed

/-! ## Hstar.Oracle.ChurchArithmetic -/

/--
info: @Hstar.Power.Native.faithful : ∀ {Γ : Hstar.Power.Ctx} {k : Hstar.Power.Kind} (a : Hstar.Power.Expr Γ k)
  {σ : Hstar.Power.Native.Assignment Γ} {ρ : Hstar.Power.Env Γ},
  (Hstar.Power.Native.Agrees (fun {s} => σ) fun {s} => ρ) →
    Hstar.Power.Native.Matches k (Hstar.Power.Native.denote (fun {s} => σ) a) (Hstar.Power.eval (fun {s} => ρ) a)
-/
#guard_msgs in
#check @Hstar.Power.Native.faithful
/--
info: 'Hstar.Power.Native.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.faithful

/-! ## Hstar.Oracle.ChurchExport -/

/--
info: @Hstar.Power.Native.Export.Rules.reflect : ∀ {db ok : Hstar.Observation.Completion → Prop},
  Hstar.Power.Native.Export.Rules db ok →
    Hstar.Observation.Completion.Cut.Basis.concrete.Closed db →
      ∀ {a b : Hstar.Power.Native.Export.Arg} (d : Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Expr.eq a b)),
        Hstar.Observation.Completion.Church.guard
            (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet a)) =
          Hstar.Observation.Completion.Church.guard
            (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet b))
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.Rules.reflect
/--
info: 'Hstar.Power.Native.Export.Rules.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.Rules.reflect
/--
info: Hstar.Power.Native.Export.add_zero : Hstar.Observation.Completion.Church.guard
    (Hstar.Power.Native.Export.prog
      (Hstar.Power.Native.Export.packet (Hstar.Power.Expr.add Hstar.Power.head Hstar.Power.Expr.zero))) =
  Hstar.Observation.Completion.Church.guard
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.add_zero
/--
info: 'Hstar.Power.Native.Export.add_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.add_zero
/--
info: Hstar.Power.Native.Export.checked : Hstar.Power.Native.Export.Rules Hstar.Observation.Completion.Cut.Basis.valid
  Hstar.Power.Native.Export.certified
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.checked
/--
info: 'Hstar.Power.Native.Export.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.checked

/-! ## Hstar.Oracle.ChurchGoal -/

/--
info: Hstar.Observation.Completion.GoalCode.Church.execute : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.GoalCode.Church.eval.app (Hstar.Observation.Completion.GoalCode.Church.tree t) =
    Hstar.Algebra.denote t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.execute
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.execute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.execute
/--
info: Hstar.Observation.Completion.GoalCode.Church.number : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.GoalCode.Church.index.app (Hstar.Observation.Completion.GoalCode.Church.tree t) =
    Hstar.PartrecCompiler.num (Hstar.PartrecCompiler.encodeTerm t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.number
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.number' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.number
/--
info: Hstar.Observation.Completion.GoalCode.Church.reflect : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.embed (Hstar.Observation.Completion.GoalCode.Church.tree t).box ≤
      Hstar.Observation.Completion.GoalCode.Church.kit.W ↔
    Hstar.Observation.Completion.embed
        (Hstar.Observation.Completion.GoalCode.Church.eval.app (Hstar.Observation.Completion.GoalCode.Church.tree t)) ≤
      Hstar.Observation.Completion.GoalCode.Church.kit.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.Church.reflect
/--
info: 'Hstar.Observation.Completion.GoalCode.Church.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.Church.reflect

/-! ## Hstar.Oracle.ChurchInduction -/

/--
info: Hstar.Observation.Completion.Church.cast_V : (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.cast_V
/--
info: 'Hstar.Observation.Completion.Church.cast_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.cast_V
/--
info: Hstar.Observation.Completion.Church.greatest : IsGreatest
  {c |
    (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c = c ∧
      (c.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
          (Hstar.Observation.Completion.embed ⊥) =
        Hstar.Observation.Completion.embed ⊥}
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.greatest
/--
info: 'Hstar.Observation.Completion.Church.greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.greatest
/--
info: Hstar.Observation.Completion.Church.induction_iff : ∀ (c : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c).app
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
        (Hstar.Observation.Completion.embed ⊥) =
      Hstar.Observation.Completion.embed ⊥ ↔
    ∀ (f x : Hstar.Observation.Completion), f.app x ≤ x → (c.app f).app x ≤ x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.induction_iff
/--
info: 'Hstar.Observation.Completion.Church.induction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.induction_iff
/--
info: Hstar.Observation.Completion.Church.test_Y : ∀ (f : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app
              ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp f)).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
      (Hstar.Observation.Completion.embed ⊥) =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).annihilator.app f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.test_Y
/--
info: 'Hstar.Observation.Completion.Church.test_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.test_Y
/--
info: Hstar.Observation.Completion.Church.test_eq : ∀ (c : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
      (Hstar.Observation.Completion.embed ⊥) =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).annihilator.app c
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.test_eq
/--
info: 'Hstar.Observation.Completion.Church.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.test_eq
/--
info: Hstar.Observation.Completion.Church.uncast_counterexample : ∃ c,
  (c.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
        (Hstar.Observation.Completion.embed ⊥) =
      Hstar.Observation.Completion.embed ⊥ ∧
    ¬c ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.uncast_counterexample
/--
info: 'Hstar.Observation.Completion.Church.uncast_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.uncast_counterexample

/-! ## Hstar.Oracle.ChurchIntervals -/

/--
info: Hstar.Observation.Completion.Church.down_name : ∀ (m : ℕ) (s : Set ℕ),
  Hstar.Observation.Completion.Church.atom m ≤
      Hstar.Observation.Completion.Church.down (Hstar.Observation.Completion.Church.name s) ↔
    ∃ n ∈ s, m ≤ n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.down_name
/--
info: 'Hstar.Observation.Completion.Church.down_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.down_name
/--
info: Hstar.Observation.Completion.Church.down_order : ∀ (m n : ℕ),
  Hstar.Observation.Completion.Church.down (Hstar.Observation.Completion.Church.atom m) ≤
      Hstar.Observation.Completion.Church.down (Hstar.Observation.Completion.Church.atom n) ↔
    m ≤ n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.down_order
/--
info: 'Hstar.Observation.Completion.Church.down_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.down_order
/--
info: Hstar.Observation.Completion.Church.triple_strict : Hstar.Observation.Completion.Church.atom 0 ⊔
      Hstar.Observation.Completion.Church.atom 1 ⊔
    Hstar.Observation.Completion.Church.atom 2 <
  Hstar.Observation.Completion.Church.down (Hstar.Observation.Completion.Church.atom 2)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.triple_strict
/--
info: 'Hstar.Observation.Completion.Church.triple_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.triple_strict

/-! ## Hstar.Oracle.ChurchPower -/

/--
info: Hstar.Observation.Completion.Church.envelope : ∀ (p : ℕ → Prop) (m : ℕ),
  (∀ (x : Hstar.Observation.Completion),
      (∀ (n : ℕ), p n → Hstar.Observation.Completion.Church.atom n ≤ x) →
        Hstar.Observation.Completion.Church.atom m ≤ x) ↔
    p m
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.envelope
/--
info: 'Hstar.Observation.Completion.Church.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.envelope
/--
info: Hstar.Observation.Completion.Church.forall_support : ∀ (p : Set ℕ → Prop),
  (∀ (x : Hstar.Observation.Completion), p (Hstar.Observation.Completion.Church.support x)) ↔ ∀ (s : Set ℕ), p s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.forall_support
/--
info: 'Hstar.Observation.Completion.Church.forall_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.forall_support
/--
info: Hstar.Observation.Completion.Church.inclusion : ∀ (s t : Set ℕ),
  Hstar.Observation.Completion.Church.name s ≤ Hstar.Observation.Completion.Church.name t ↔ s ⊆ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.inclusion
/--
info: 'Hstar.Observation.Completion.Church.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.inclusion
/--
info: Hstar.Observation.Completion.Church.test_comprehension : ∀ (p : ℕ → Prop),
  ∃ x ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure),
    ∀ (n : ℕ),
      (Hstar.Observation.Completion.Church.principalTest x).holds (Hstar.SystemF.Certificate.church n)
          (Hstar.SystemF.Certificate.church n) ↔
        p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.test_comprehension
/--
info: 'Hstar.Observation.Completion.Church.test_comprehension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.test_comprehension

/-! ## Hstar.Oracle.ChurchReadback -/

/--
info: Hstar.Observation.Completion.Church.exact_iff : ∀ (c : Hstar.Observation.Completion) (n : ℕ),
  (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c = c ∧
      (c.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) =
        Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n) ↔
    c = Hstar.Observation.Completion.embed (Hstar.SystemF.Certificate.church n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.exact_iff
/--
info: 'Hstar.Observation.Completion.Church.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.exact_iff
/--
info: Hstar.Observation.Completion.Church.numeral_iff : ∀ (c : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c = c ∧
      (Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.natType).app
            ((Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app c) =
          (Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app c ∧
        (Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.natTest).app
            ((Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app c) =
          Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ↔
    ∃ n, c = Hstar.Observation.Completion.embed (Hstar.SystemF.Certificate.church n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.numeral_iff
/--
info: 'Hstar.Observation.Completion.Church.numeral_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.numeral_iff
/--
info: @Hstar.Observation.Completion.Church.reflect : ∀ {a b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app a = a →
    (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app b = b →
      ((a.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))).app
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ≤
          (b.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))).app
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ↔
        a ≤ b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.reflect
/--
info: 'Hstar.Observation.Completion.Church.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.reflect
/--
info: Hstar.Observation.Completion.Church.relational_iff : ∀ (c : Hstar.Observation.Behavior),
  Hstar.SystemF.Certificate.interp Fin.elim0 Hstar.SystemF.Certificate.natTy c c ↔
    (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app (Hstar.Observation.Completion.embed c) =
        Hstar.Observation.Completion.embed c ∧
      (Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.natType).app
            ((Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app
              (Hstar.Observation.Completion.embed c)) =
          (Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app
            (Hstar.Observation.Completion.embed c) ∧
        (Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.natTest).app
            ((Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app
              (Hstar.Observation.Completion.embed c)) =
          Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.relational_iff
/--
info: 'Hstar.Observation.Completion.Church.relational_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.relational_iff
/--
info: Hstar.Observation.Completion.Church.roundtrip : ∀ (c : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.toChurch).app
      ((Hstar.Observation.Completion.embed Hstar.SystemF.Certificate.fromChurch).app
        ((Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c)) =
    (Hstar.Observation.Completion.embed Hstar.ChurchNumeral.raw).app c
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.roundtrip
/--
info: 'Hstar.Observation.Completion.Church.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.roundtrip
/--
info: Hstar.Observation.Completion.Church.total_iff : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Church.Total f ↔
    ∀ (n : ℕ),
      ∃ m,
        f.app (Hstar.Observation.Completion.embed (Hstar.SystemF.Certificate.church n)) =
          Hstar.Observation.Completion.embed (Hstar.SystemF.Certificate.church m)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.total_iff
/--
info: 'Hstar.Observation.Completion.Church.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.total_iff

/-! ## Hstar.Oracle.ChurchSearch -/

/--
info: Hstar.Observation.Completion.Orbit.search_at : ∀ (s f : Hstar.Observation.Completion)
  (x : ℕ → Hstar.Observation.Completion),
  (∀ (n : ℕ), s.app (x n) = x (n + 1)) → (Hstar.Observation.Completion.Orbit.search s f).app (x 0) = ⨆ n, f.app (x n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Orbit.search_at
/--
info: 'Hstar.Observation.Completion.Orbit.search_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Orbit.search_at
/--
info: Hstar.Power.Native.Export.range_iff : ∀ (a b : Hstar.Power.Native.Export.Arg),
  Hstar.Observation.Completion.Church.guard
        (Hstar.Power.Native.Export.rangeCheck (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet a))
          (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet b))) =
      Hstar.Observation.Completion.Church.guard
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))) ↔
    ∀ (n : ℕ), ∃ m, Hstar.Power.Native.Export.value a n = Hstar.Power.Native.Export.value b m
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.range_iff
/--
info: 'Hstar.Power.Native.Export.range_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.range_iff
/--
info: Hstar.Power.Native.Export.search_checked : Hstar.Power.Native.Export.SearchRule
  Hstar.Observation.Completion.Cut.Basis.valid Hstar.Power.Native.Export.certified
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.search_checked
/--
info: 'Hstar.Power.Native.Export.search_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.search_checked
/--
info: Hstar.Power.Native.Export.search_identity : Hstar.Observation.Completion.Church.guard
    (Hstar.Power.Native.Export.rangeCheck
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))) =
  Hstar.Observation.Completion.Church.guard
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.search_identity
/--
info: 'Hstar.Power.Native.Export.search_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.search_identity
/--
info: Hstar.Power.Native.Export.search_missing : Hstar.Observation.Completion.Church.guard
    (Hstar.Power.Native.Export.rangeCheck
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.Church.atom 0))) ≠
  Hstar.Observation.Completion.Church.guard
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.search_missing
/--
info: 'Hstar.Power.Native.Export.search_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.search_missing
/--
info: @Hstar.Power.Native.Export.search_reflect : ∀ {db ok : Hstar.Observation.Completion → Prop},
  Hstar.Power.Native.Export.Rules db ok →
    Hstar.Observation.Completion.Cut.Basis.concrete.Closed db →
      Hstar.Power.Native.Export.SearchRule db ok →
        ∀ {a b : Hstar.Power.Native.Export.Arg}
          (d : Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Native.Export.covers a b)),
          Hstar.Observation.Completion.Church.guard
              (Hstar.Power.Native.Export.rangeCheck
                (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet a))
                (Hstar.Power.Native.Export.prog (Hstar.Power.Native.Export.packet b))) =
            Hstar.Observation.Completion.Church.guard
              ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
                (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Power.Native.Export.search_reflect
/--
info: 'Hstar.Power.Native.Export.search_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Native.Export.search_reflect

/-! ## Hstar.Oracle.Clash -/

/--
info: Hstar.Observation.Completion.AllNum.not_additive : ¬Hstar.Observation.Completion.AllNum.oracle.Additive
-/
#guard_msgs in
#check @Hstar.Observation.Completion.AllNum.not_additive
/--
info: 'Hstar.Observation.Completion.AllNum.not_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.AllNum.not_additive

/-! ## Hstar.Oracle.ClassifierClosure -/

/--
info: @Hstar.Observation.Completion.lfpClass_eq_closure : ∀ {α : Type} (T : Hstar.Observation.Completion.DiscreteTestable α)
  (Φ : (α → Prop) → α → Prop) (f : Hstar.Observation.Completion),
  (∀ (p : α → Prop), f.app (Hstar.Observation.Completion.tableOf T p) = Hstar.Observation.Completion.tableOf T (Φ p)) →
    Hstar.Observation.Completion.PosInd.lfpClass T Φ =
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).app
        (Hstar.Observation.Completion.tableOf T fun x => False)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.lfpClass_eq_closure
/--
info: 'Hstar.Observation.Completion.lfpClass_eq_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.lfpClass_eq_closure
/--
info: @Hstar.Observation.Completion.lfpClass_reach : ∀ {α : Type} (T : Hstar.Observation.Completion.DiscreteTestable α)
  (b : α → Prop) {R : α → α → Prop} {r : Hstar.Observation.Completion},
  Hstar.Observation.Completion.RepresentsTrans₂ T.toTestable T.toTestable R r →
    (Hstar.Observation.Completion.PosInd.lfpClass T fun p y => b y ∨ ∃ x, p x ∧ R y x) =
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
            (Hstar.Observation.Completion.forwardMap T r)).app
        (Hstar.Observation.Completion.tableOf T b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.lfpClass_reach
/--
info: 'Hstar.Observation.Completion.lfpClass_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.lfpClass_reach
/--
info: Hstar.Observation.Completion.no_table_forall : ∀ (f : Hstar.Observation.Completion),
  ¬∀ (p : ℕ → Prop),
      f.app (Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat p) =
        Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat fun x => ∀ (n : ℕ), p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_table_forall
/--
info: 'Hstar.Observation.Completion.no_table_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_table_forall
/--
info: Hstar.Observation.Completion.principal_comp : ∀ (x y : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app x).comp
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app y) =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app (x ⊔ y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.principal_comp
/--
info: 'Hstar.Observation.Completion.principal_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.principal_comp
/--
info: Hstar.Observation.Completion.principal_intersection : ∀ (x y : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.intersection)).app
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app x)).app
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app y) =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app (x ⊔ y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.principal_intersection
/--
info: 'Hstar.Observation.Completion.principal_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.principal_intersection
/--
info: @Hstar.Observation.Completion.principal_le_iff : ∀ {c : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app c = c →
    ∀ (x : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app x ≤ c ↔
        x ≤ c.app (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.principal_le_iff
/--
info: 'Hstar.Observation.Completion.principal_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.principal_le_iff
/--
info: @Hstar.Observation.Completion.principal_table_le_iff : ∀ {α : Type}
  (T : Hstar.Observation.Completion.DiscreteTestable α) (p q : α → Prop),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app
        (Hstar.Observation.Completion.tableOf T p) ≤
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.j)).app
        (Hstar.Observation.Completion.tableOf T q) ↔
    ∀ (x : α), p x → q x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.principal_table_le_iff
/--
info: 'Hstar.Observation.Completion.principal_table_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.principal_table_le_iff
/--
info: @Hstar.Power.least_section_closure : ∀ {Γ : Hstar.Power.Ctx} (ρ : Hstar.Power.Env Γ) (g : Hstar.Power.Operator Γ)
  (f : Hstar.Observation.Completion),
  (∀ (p : ℕ → Prop),
      f.app (Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat p) =
        Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat
          (Hstar.Power.eval (fun {s} => Hstar.Power.push (fun {s} => ρ) p) g)) →
    Hstar.Power.sectionClass (fun {s} => ρ) (Hstar.Power.extn (Hstar.Power.least g)) =
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).app
        (Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat fun x => False)
-/
#guard_msgs in
#check @Hstar.Power.least_section_closure
/--
info: 'Hstar.Power.least_section_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.least_section_closure

/-! ## Hstar.Oracle.ClosureOrdinal -/

/--
info: Hstar.QLess.cutoff_spec : IsLUB {i | Hstar.EffectiveHierarchy.Presented i} Hstar.QLess.cutoff
-/
#guard_msgs in
#check @Hstar.QLess.cutoff_spec
/--
info: 'Hstar.QLess.cutoff_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.cutoff_spec
/--
info: Hstar.QLess.preserves_true_iff : ∀ (o : Ordinal.{0}),
  (∀ (t : Hstar.Term),
      (Hstar.QLess.ComputesPredicate t fun x => True) →
        Hstar.QLess.sem (Hstar.QLess.stage o) (t.app (Hstar.PartrecCompiler.numTerm 0)) =
          Hstar.QLess.sem Hstar.QLess.qlessTable (t.app (Hstar.PartrecCompiler.numTerm 0))) ↔
    Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.QLess.preserves_true_iff
/--
info: 'Hstar.QLess.preserves_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.preserves_true_iff
/--
info: Hstar.QLess.stage_eq_iff : ∀ (o : Ordinal.{0}), Hstar.QLess.stage o = Hstar.QLess.qlessTable ↔ Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.QLess.stage_eq_iff
/--
info: 'Hstar.QLess.stage_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.stage_eq_iff
/--
info: @Hstar.QLess.stage_strict : ∀ {i j : Ordinal.{0}},
  i < Hstar.QLess.cutoff → i < j → Hstar.QLess.stage i ⊂ Hstar.QLess.stage j
-/
#guard_msgs in
#check @Hstar.QLess.stage_strict
/--
info: 'Hstar.QLess.stage_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.stage_strict

/-! ## Hstar.Oracle.CodeIndex -/

/--
info: @Hstar.Semiset.Index.limit_iff : ∀ {α ι : Type} (stage : ι → Hstar.Semiset.Index α) (key : ι → α)
  (x : Hstar.Observation.Behavior),
  (∀ (n : ι), (stage n).value (key n) = x) →
    (⨆ n, (stage n).view (key n) = Hstar.Semiset.name x ↔
      ∀ (t : Hstar.Term), Hstar.Algebra.denote t = x → ∃ n, (stage n).lookup t = some (key n))
-/
#guard_msgs in
#check @Hstar.Semiset.Index.limit_iff
/--
info: 'Hstar.Semiset.Index.limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.limit_iff
/--
info: @Hstar.Semiset.Index.merge_view : ∀ {α β : Type} (g : Hstar.Semiset.Index α) (g' : Hstar.Semiset.Index β) (m : α → β),
  (∀ (t : Hstar.Term), g'.lookup t = Option.map m (g.lookup t)) → ∀ (j : β), g'.view j = ⨆ i, ⨆ (_ : m i = j), g.view i
-/
#guard_msgs in
#check @Hstar.Semiset.Index.merge_view
/--
info: 'Hstar.Semiset.Index.merge_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.merge_view
/--
info: @Hstar.Semiset.Index.view_mono : ∀ {α β : Type} (g : Hstar.Semiset.Index α) {g' : Hstar.Semiset.Index β} {m : α → β},
  g.Extends g' m → ∀ (i : α), g.view i ≤ g'.view (m i)
-/
#guard_msgs in
#check @Hstar.Semiset.Index.view_mono
/--
info: 'Hstar.Semiset.Index.view_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.view_mono

/-! ## Hstar.Oracle.CodeInduction -/

/--
info: @Hstar.Observation.Completion.codeGuard_para_induct : ∀ {a b s : Hstar.Observation.Completion},
  Hstar.Observation.Completion.codeGuard.app a ≤ Hstar.Observation.Completion.codeGuard.app (s.comp a.paraMap) →
    Hstar.Observation.Completion.codeGuard.app (s.comp b.paraMap) ≤ Hstar.Observation.Completion.codeGuard.app b →
      Hstar.Observation.Completion.codeGuard.app a ≤ Hstar.Observation.Completion.codeGuard.app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.codeGuard_para_induct
/--
info: 'Hstar.Observation.Completion.codeGuard_para_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.codeGuard_para_induct
/--
info: @Hstar.Observation.Completion.codeGuard_struct_induct : ∀ {a b : Hstar.Observation.Completion},
  a.app (Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QBOT) ≤
      b.app (Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QBOT) →
    a.app (Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QTOP) ≤
        b.app (Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QTOP) →
      (∀ (i : Fin 3),
          a.app
              (Hstar.Observation.Completion.embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i).inr) ≤
            b.app
              (Hstar.Observation.Completion.embed
                (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i).inr)) →
        (∀ (l r : Hstar.HuffmanCode.CodeTerm Hstar.Pomagma.CompletedHybridCodes.codeShape),
            a.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l)) ≤
                b.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l)) →
              a.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)) ≤
                  b.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)) →
                a.app
                    (((Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QJOIN).app
                          (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l))).app
                      (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r))) ≤
                  b.app
                    (((Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QJOIN).app
                          (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l))).app
                      (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)))) →
          (∀ (l r : Hstar.HuffmanCode.CodeTerm Hstar.Pomagma.CompletedHybridCodes.codeShape),
              a.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l)) ≤
                  b.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l)) →
                a.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)) ≤
                    b.app (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)) →
                  a.app
                      (((Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QAPP).app
                            (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l))).app
                        (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r))) ≤
                    b.app
                      (((Hstar.Observation.Completion.embed Hstar.Pomagma.CompletedHybridCodes.QAPP).app
                            (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code l))).app
                        (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code r)))) →
            Hstar.Observation.Completion.codeGuard.app a ≤ Hstar.Observation.Completion.codeGuard.app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.codeGuard_struct_induct
/--
info: 'Hstar.Observation.Completion.codeGuard_struct_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.codeGuard_struct_induct
/--
info: Hstar.Observation.Completion.representsRel_subtermCode : Hstar.Observation.Completion.RepresentsRel
  Hstar.Observation.Completion.codeBase.toTestable Hstar.Observation.Completion.SubtermCode
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.subtermCodeRel)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.representsRel_subtermCode
/--
info: 'Hstar.Observation.Completion.representsRel_subtermCode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.representsRel_subtermCode
/--
info: Hstar.Observation.Completion.wf_subtermCode : WellFounded Hstar.Observation.Completion.SubtermCode
-/
#guard_msgs in
#check @Hstar.Observation.Completion.wf_subtermCode
/--
info: 'Hstar.Observation.Completion.wf_subtermCode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.wf_subtermCode

/-! ## Hstar.Oracle.CodeObstruction -/

/--
info: @Hstar.Quoting.extra_fixed_of_fixes_QUOTE : ∀ {ι : Sort u_1} [Nonempty ι] {X : ι → Hstar.Observation.Behavior},
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {c : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.IsClosure X c →
        (∀ (a : Hstar.Observation.Behavior),
            Hstar.Observation.OTerm.osem X (c.app (Hstar.Observation.OTerm.const (Hstar.Quoting.QUOTE a))) =
              Hstar.Observation.Completion.embed (Hstar.Quoting.QUOTE a)) →
          ∃ x,
            Hstar.Observation.OTerm.osem X (c.app x) = Hstar.Observation.OTerm.osem X x ∧
              Hstar.Observation.OTerm.osem X x ≠ Hstar.Observation.Completion.embed ⊥ ∧
                Hstar.Observation.OTerm.osem X x ≠ Hstar.Observation.Completion.embed TOP ∧
                  ∀ (t : Hstar.Term),
                    Hstar.Observation.OTerm.osem X x ≠ Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t)
-/
#guard_msgs in
#check @Hstar.Quoting.extra_fixed_of_fixes_QUOTE
/--
info: 'Hstar.Quoting.extra_fixed_of_fixes_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.extra_fixed_of_fixes_QUOTE

/-! ## Hstar.Oracle.CombinedInduction -/

/--
info: Hstar.Observation.Completion.Y_sup : ∀ (f g : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app (f ⊔ g) =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Y_sup
/--
info: 'Hstar.Observation.Completion.Y_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Y_sup
/--
info: @Hstar.Observation.Completion.closure_comp_absorb : ∀ {f a : Hstar.Observation.Completion},
  f.comp a ≤ a → ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp a = a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.closure_comp_absorb
/--
info: 'Hstar.Observation.Completion.closure_comp_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.closure_comp_absorb
/--
info: @Hstar.Observation.Completion.comp_closure_absorb : ∀ {a f : Hstar.Observation.Completion},
  (∀ (x y : Hstar.Observation.Completion), a.app (x ⊔ y) = a.app x ⊔ a.app y) →
    a.comp f ≤ a → a.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f) = a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.comp_closure_absorb
/--
info: 'Hstar.Observation.Completion.comp_closure_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.comp_closure_absorb
/--
info: Hstar.Observation.Completion.intersection_split : ∀ (f g : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.intersection)).app f).app g =
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
        (g.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.intersection_split
/--
info: 'Hstar.Observation.Completion.intersection_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.intersection_split
/--
info: Hstar.Observation.Completion.mixedSup_backward : ∀ (f : Hstar.Observation.Completion),
  f.mixedSup (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) =
    Hstar.Observation.Completion.inductiveSup Set.univ f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.mixedSup_backward
/--
info: 'Hstar.Observation.Completion.mixedSup_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.mixedSup_backward
/--
info: Hstar.Observation.Completion.mixedSup_forward : ∀ (a : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)).mixedSup a =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.mixedSup_forward
/--
info: 'Hstar.Observation.Completion.mixedSup_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.mixedSup_forward
/--
info: Hstar.Observation.Completion.mixedSup_horn_iff : ∀ (f a w : Hstar.Observation.Completion),
  w = f.mixedSup a ↔
    (∀ (y : Hstar.Observation.Completion), f.app y ≤ w → y ≤ w) ∧
      a.app w ≤ w ∧
        ∀ (h : Hstar.Observation.Completion),
          h.Additive → h.comp a ≤ h → h ≤ h.comp f → h.app w = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.mixedSup_horn_iff
/--
info: 'Hstar.Observation.Completion.mixedSup_horn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.mixedSup_horn_iff
/--
info: @Hstar.Observation.Completion.observe_Y : ∀ {a f : Hstar.Observation.Completion},
  a.comp f ≤ a →
    a.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f) =
      a.app (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.observe_Y
/--
info: 'Hstar.Observation.Completion.observe_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.observe_Y

/-! ## Hstar.Oracle.Compact -/

/--
info: Hstar.Observation.Completion.boxes_eq_below : ∀ (w : Set Hstar.Observation.Completion),
  Hstar.Observation.Completion.boxes w =
    ⨆ b, ⨆ (_ : ∃ x ∈ w, Hstar.Observation.Completion.embed b ≤ x), Hstar.Observation.Completion.embed b.box
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boxes_eq_below
/--
info: 'Hstar.Observation.Completion.boxes_eq_below' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boxes_eq_below
/--
info: Hstar.Observation.Completion.compact_downset_counterexample : ∃ u v,
  {b | IsCompactElement b ∧ ∃ x ∈ u, b ≤ x} = {b | IsCompactElement b ∧ ∃ x ∈ v, b ≤ x} ∧
    Hstar.Observation.Completion.boxes u ≠ Hstar.Observation.Completion.boxes v
-/
#guard_msgs in
#check @Hstar.Observation.Completion.compact_downset_counterexample
/--
info: 'Hstar.Observation.Completion.compact_downset_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.compact_downset_counterexample
/--
info: Hstar.Observation.Completion.isCompactElement_iff_bot : ∀ (x : Hstar.Observation.Completion), IsCompactElement x ↔ x = ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.isCompactElement_iff_bot
/--
info: 'Hstar.Observation.Completion.isCompactElement_iff_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.isCompactElement_iff_bot

/-! ## Hstar.Oracle.CompactGuard -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.all_eq : ∀ {D : Hstar.Observation.Completion → Prop}
  {g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Guards D g →
    ∀ (f t : Hstar.Observation.Completion),
      g.app f = g.app t ↔ ∀ (x : Hstar.Observation.Completion), D x → f.app x = t.app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.all_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.all_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.all_eq
/--
info: @Hstar.Observation.Completion.Reflection.Finite.all_imp : ∀ {D : Hstar.Observation.Completion → Prop}
  {g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Guards D g →
    ∀ (p q : Hstar.Observation.Completion),
      g.app q ≤ g.app ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp p) ↔
        ∀ (x : Hstar.Observation.Completion),
          D x → p.app x = Hstar.Observation.Completion.embed ⊥ → q.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.all_imp
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.all_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.all_imp
/--
info: @Hstar.Observation.Completion.Reflection.Finite.compact_total : ∀ {D : Hstar.Observation.Completion → Prop}
  {e g : Hstar.Observation.Completion} {d : Hstar.Observation.Completion.Reflection.Query},
  d.Accepts = D →
    Hstar.Observation.Completion.Generation.Enumerates D e →
      Hstar.Observation.Completion.Guards D g →
        ∀ (f : Hstar.Observation.Completion),
          Hstar.Observation.Completion.Reflection.Small.Total Hstar.Observation.Completion.Reflection.Small.Implies d
              f ↔
            Hstar.Observation.Completion.Reflection.Entails g
              (Hstar.Observation.Completion.Reflection.Finite.kernelStep g f) e (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.compact_total
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.compact_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.compact_total

/-! ## Hstar.Oracle.CompactTerms -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.shortGoal_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortGoal a))
      p ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Sequent.bound
        (Hstar.Observation.Completion.Reflection.Finite.guardCell a)
        (Hstar.Observation.Completion.Reflection.Sequent.test
          ((Hstar.Observation.Completion.Reflection.Sequent.basis
                (Hstar.Observation.Completion.Reflection.Finite.Program a)).i
            none)))
      p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.shortGoal_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.shortGoal_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.shortGoal_at
/--
info: @Hstar.Observation.Completion.Reflection.Finite.shortStep_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (f : Hstar.Term)
  (p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortStep a f))
      p ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Sequent.step (Hstar.Observation.Completion.Reflection.Finite.guardCell a)
        (Hstar.Observation.Completion.Reflection.Finite.code a f))
      p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.shortStep_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.shortStep_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.shortStep_at
/--
info: @Hstar.Observation.Completion.Reflection.Finite.short_total : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (f : Hstar.Term),
  Hstar.Observation.Completion.Reflection.Finite.Implies h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortStep a f))
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortGoal a)) ↔
    Hstar.Observation.Completion.Reflection.Sequent.Total (Hstar.Observation.Completion.Reflection.Finite.Implies h)
      (Hstar.Observation.Completion.Reflection.Finite.guardCell a)
      (Hstar.Observation.Completion.Reflection.Finite.code a f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.short_total
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.short_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.short_total
/--
info: @Hstar.Observation.Completion.Reflection.Finite.step_mono : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below a f g →
    Hstar.Observation.Completion.Reflection.Finite.Implies h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortStep a f))
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.shortStep a g))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.step_mono
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.step_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.step_mono
/--
info: @Hstar.Observation.Completion.Reflection.Finite.zero_mono : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below a g (Hstar.Term.div.comp f) →
    Hstar.Observation.Completion.Reflection.Finite.Implies h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.zeroTest f))
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Finite.zeroTest g))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.zero_mono
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.zero_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.zero_mono

/-! ## Hstar.Oracle.ComplementExistence -/

/--
info: @Hstar.Observation.Completion.complements_iff : ∀ {D : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Complements D ↔ Hstar.Observation.Completion.HasKernels D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.complements_iff
/--
info: 'Hstar.Observation.Completion.complements_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.complements_iff
/--
info: @Hstar.Observation.Completion.no_uniform_complement : ∀ {D : Hstar.Observation.Completion → Prop}
  {x : Hstar.Observation.Completion},
  D x →
    ¬∃ c,
        ∀ (p y : Hstar.Observation.Completion),
          D y →
            ((c.app p).app y = Hstar.Observation.Completion.embed ⊥ ↔ p.app y ≠ Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_uniform_complement
/--
info: 'Hstar.Observation.Completion.no_uniform_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_uniform_complement
/--
info: @Hstar.Observation.Completion.principalComplements_iff : ∀ {D : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.PrincipalComplements D ↔ Hstar.Observation.Completion.HasKernels D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.principalComplements_iff
/--
info: 'Hstar.Observation.Completion.principalComplements_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.principalComplements_iff

/-! ## Hstar.Oracle.ComplementMask -/

/--
info: @Hstar.Observation.Completion.Reflection.Complement.check_iff : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (w f : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Reflection.Complement.check e w f =
            (Hstar.Observation.Completion.Generation.guard e).app (Hstar.Observation.Completion.embed TOP) ↔
          ∀ (x : Hstar.Observation.Completion),
            D x → Hstar.Observation.Completion.Reflection.Complement.Mask (w.app x) (f.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.check_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.check_iff
/--
info: @Hstar.Observation.Completion.Reflection.Complement.exists_check : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (f : Hstar.Observation.Completion),
        ∃ w,
          Hstar.Observation.Completion.Reflection.Complement.check e w f =
            (Hstar.Observation.Completion.Generation.guard e).app (Hstar.Observation.Completion.embed TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.exists_check
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.exists_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.exists_check
/--
info: @Hstar.Observation.Completion.Reflection.Complement.fuse : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    ∀ (p q t : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app t ⊔
            (Hstar.Observation.Completion.Generation.guard e).app p =
          (Hstar.Observation.Completion.Generation.guard e).app q ↔
        t = Hstar.Observation.Completion.embed ⊥ ∧
          (Hstar.Observation.Completion.Generation.guard e).app p =
            (Hstar.Observation.Completion.Generation.guard e).app q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.fuse
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.fuse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.fuse
/--
info: Hstar.Observation.Completion.Reflection.Complement.mask_iff : ∀ (w f : Hstar.Observation.Completion),
  w.app ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app f) =
        Hstar.Observation.Completion.embed ⊥ ∧
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app (w ⊔ f) =
        Hstar.Observation.Completion.embed TOP ↔
    Hstar.Observation.Completion.Reflection.Complement.Mask w f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.mask_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.mask_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.mask_iff
/--
info: Hstar.Observation.Completion.Reflection.Complement.strict_needed : (Hstar.Observation.Completion.embed TOP =
      Hstar.Observation.Completion.embed ⊥ ↔
    Hstar.Observation.Completion.embed ⊥ ≠ Hstar.Observation.Completion.embed ⊥) ∧
  ¬Hstar.Observation.Completion.Reflection.Complement.Mask (Hstar.Observation.Completion.embed TOP)
      (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.strict_needed
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.strict_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.strict_needed

/-! ## Hstar.Oracle.ComplementTables -/

/--
info: @Hstar.Observation.Completion.Reflection.Complement.HasChecks.arithmetic : ∀ {M : Hstar.Observation.Completion → Prop}
  {e z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.Complement.HasChecks M
                (Hstar.Observation.Completion.Generation.orbit z s) →
              ∀ {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)),
                Hstar.Power.arith p = true →
                  M e →
                    Hstar.Observation.Completion.Reflection.Fits z s Γ e →
                      ∃ w,
                        M w ∧
                          ∀ (x : Hstar.Observation.Completion),
                            Hstar.Observation.Completion.Reflection.Data z s x →
                              (w.app x = Hstar.Observation.Completion.embed ⊥ ↔
                                (Hstar.Observation.Completion.Reflection.lower z s k p).Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.HasChecks.arithmetic
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.HasChecks.arithmetic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.HasChecks.arithmetic
/--
info: @Hstar.Observation.Completion.Reflection.Complement.HasChecks.complements : ∀
  {D M : Hstar.Observation.Completion → Prop} {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Complement.HasChecks M e →
    Hstar.Observation.Completion.Generation.Enumerates D e →
      Hstar.Observation.Completion.Generation.Selectable D →
        Hstar.Observation.Completion.Reflection.RelativeComplements M D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.HasChecks.complements
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.HasChecks.complements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.HasChecks.complements
/--
info: @Hstar.Observation.Completion.Reflection.Complement.HasChecks.tables : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.Complement.HasChecks M
                (Hstar.Observation.Completion.Generation.orbit z s) →
              Hstar.Observation.Completion.Reflection.RelativeTables M z s k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.HasChecks.tables
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.HasChecks.tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.HasChecks.tables
/--
info: @Hstar.Observation.Completion.Reflection.Complement.no_choice : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ {x : Hstar.Observation.Completion},
        D x →
          ¬∃ r,
              ∀ (f : Hstar.Observation.Completion),
                Hstar.Observation.Completion.Reflection.Complement.check e (r.app f) f =
                  (Hstar.Observation.Completion.Generation.guard e).app (Hstar.Observation.Completion.embed TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.no_choice
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.no_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.no_choice

/-! ## Hstar.Oracle.ComplementTerms -/

/--
info: @Hstar.Observation.Completion.Reflection.Complement.condition_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (e w f : Hstar.Term)
  (p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Complement.condition e w f))
      p ↔
    Hstar.Observation.Completion.Reflection.Complement.check (Hstar.Observation.Completion.DataTerms.value e)
        ((Hstar.Observation.Completion.DataTerms.value w).app p)
        ((Hstar.Observation.Completion.DataTerms.value f).app p) =
      (Hstar.Observation.Completion.Generation.guard (Hstar.Observation.Completion.DataTerms.value e)).app
        (Hstar.Observation.Completion.embed TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.condition_at
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.condition_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.condition_at
/--
info: @Hstar.Observation.Completion.Reflection.Complement.discard : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Term},
  Hstar.Observation.Completion.Generation.Enumerates D (Hstar.Observation.Completion.DataTerms.value e) →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (f : Hstar.Term) (q : Hstar.Observation.Completion.Reflection.Spelling.Raw),
        Hstar.Observation.Completion.Reflection.Finite.Implies h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (Hstar.Observation.Completion.Reflection.Complement.request e f))
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (q.pull Hstar.Observation.Completion.Reflection.Formal.second)) →
          Hstar.Observation.Completion.Reflection.Finite.Implies h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              Hstar.Observation.Completion.Reflection.Spelling.Raw.unit)
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.discard
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.discard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.discard
/--
info: @Hstar.Observation.Completion.Reflection.Complement.request_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (e f : Hstar.Term)
  (w p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Complement.request e f))
      (w.pair p) ↔
    Hstar.Observation.Completion.Reflection.Complement.check (Hstar.Observation.Completion.DataTerms.value e) w
        ((Hstar.Observation.Completion.DataTerms.value f).app p) =
      (Hstar.Observation.Completion.Generation.guard (Hstar.Observation.Completion.DataTerms.value e)).app
        (Hstar.Observation.Completion.embed TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.request_at
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.request_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.request_at
/--
info: @Hstar.Observation.Completion.Reflection.Complement.witness : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Term},
  Hstar.Observation.Completion.Generation.Enumerates D (Hstar.Observation.Completion.DataTerms.value e) →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (f : Hstar.Term) (p : Hstar.Observation.Completion),
        ∃ w,
          Hstar.Observation.Completion.Reflection.Finite.Sat h
            (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
              (Hstar.Observation.Completion.Reflection.Complement.request e f))
            (w.pair p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Complement.witness
/--
info: 'Hstar.Observation.Completion.Reflection.Complement.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Complement.witness

/-! ## Hstar.Oracle.CompletedApplication -/

/--
info: Hstar.Observation.Completion.app_embed : ∀ (f x : Hstar.Observation.Behavior),
  (Hstar.Observation.Completion.embed f).app (Hstar.Observation.Completion.embed x) =
    Hstar.Observation.Completion.embed (f.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.app_embed
/--
info: 'Hstar.Observation.Completion.app_embed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.app_embed
/--
info: @Hstar.Observation.Completion.app_iSup_embed : ∀ {ι : Sort u_1} {κ : Sort u_2} [Nonempty ι] [Nonempty κ]
  (F : ι → Hstar.Observation.Behavior) (X : κ → Hstar.Observation.Behavior),
  Directed (fun x1 x2 => x1 ≤ x2) F →
    Directed (fun x1 x2 => x1 ≤ x2) X →
      (⨆ i, Hstar.Observation.Completion.embed (F i)).app (⨆ j, Hstar.Observation.Completion.embed (X j)) =
        ⨆ i, ⨆ j, Hstar.Observation.Completion.embed ((F i).app (X j))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.app_iSup_embed
/--
info: 'Hstar.Observation.Completion.app_iSup_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.app_iSup_embed
/--
info: @Hstar.Observation.Completion.app_osem : ∀ {ι : Sort u_1} [Nonempty ι] {X : ι → Hstar.Observation.Behavior},
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (f x : Hstar.Observation.OTerm),
      (Hstar.Observation.OTerm.osem X f).app (Hstar.Observation.OTerm.osem X x) =
        Hstar.Observation.OTerm.osem X (f.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.app_osem
/--
info: 'Hstar.Observation.Completion.app_osem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.app_osem

/-! ## Hstar.Oracle.CompletedCast -/

/--
info: @Hstar.Observation.OTerm.osem_cast_closure_of_absorbs : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) ≤
          Hstar.Observation.OTerm.osem X g.castTerm →
        Hstar.Observation.OTerm.JoinPreserving X g.castTerm →
          (∀ (r s t u : Hstar.Observation.Behavior),
              Hstar.Algebra.Admissible r s →
                Hstar.Algebra.Admissible t u →
                  Hstar.Observation.OTerm.osem X
                      ((g.instanceTerm (Hstar.Observation.OTerm.const r) (Hstar.Observation.OTerm.const s)).compTerm
                        (g.instanceTerm (Hstar.Observation.OTerm.const t) (Hstar.Observation.OTerm.const u))) ≤
                    Hstar.Observation.OTerm.osem X g.castTerm) →
            Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app g.castTerm) =
              Hstar.Observation.OTerm.osem X g.castTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_cast_closure_of_absorbs
/--
info: 'Hstar.Observation.OTerm.osem_cast_closure_of_absorbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_cast_closure_of_absorbs

/-! ## Hstar.Oracle.CompletedClosureLaws -/

/--
info: @Hstar.Observation.OTerm.PreservesClosures.arrowSubs : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {f g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.PreservesClosures X f →
        Hstar.Observation.OTerm.PreservesClosures X g →
          Hstar.Observation.OTerm.PreservesClosures X
            (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.s)).app
                  ((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.typeArrow)).compTerm f)).app
              g)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.PreservesClosures.arrowSubs
/--
info: 'Hstar.Observation.OTerm.PreservesClosures.arrowSubs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.PreservesClosures.arrowSubs
/--
info: @Hstar.Observation.OTerm.PreservesClosures.mu_unfold : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  {f : Hstar.Observation.OTerm},
  Hstar.Observation.OTerm.PreservesClosures X f →
    Hstar.Observation.OTerm.osem X f.muTerm = Hstar.Observation.OTerm.osem X (f.app f.muTerm)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.PreservesClosures.mu_unfold
/--
info: 'Hstar.Observation.OTerm.PreservesClosures.mu_unfold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.PreservesClosures.mu_unfold
/--
info: @Hstar.Observation.OTerm.PreservesClosures.semiSubs : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {f g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.PreservesClosures X f →
        Hstar.Observation.OTerm.PreservesClosures X g →
          Hstar.Observation.OTerm.PreservesClosures X
            (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.s)).app
                  ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.rawSemi).compTerm f)).app
              g)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.PreservesClosures.semiSubs
/--
info: 'Hstar.Observation.OTerm.PreservesClosures.semiSubs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.PreservesClosures.semiSubs
/--
info: @Hstar.Observation.OTerm.osem_closure_comp_le_comp_closure : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a f : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (f.compTerm a) ≤ Hstar.Observation.OTerm.osem X (a.compTerm f) →
        Hstar.Observation.OTerm.osem X (f.closureTerm.compTerm a) ≤
          Hstar.Observation.OTerm.osem X (a.compTerm f.closureTerm)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_closure_comp_le_comp_closure
/--
info: 'Hstar.Observation.OTerm.osem_closure_comp_le_comp_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_closure_comp_le_comp_closure
/--
info: @Hstar.Observation.OTerm.osem_comp_closure_le_closure_comp : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a f : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.JoinPreserving X a →
        Hstar.Observation.OTerm.osem X (a.compTerm f) ≤ Hstar.Observation.OTerm.osem X (f.compTerm a) →
          Hstar.Observation.OTerm.osem X (a.compTerm f.closureTerm) ≤
            Hstar.Observation.OTerm.osem X (f.closureTerm.compTerm a)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_comp_closure_le_closure_comp
/--
info: 'Hstar.Observation.OTerm.osem_comp_closure_le_closure_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_comp_closure_le_closure_comp

/-! ## Hstar.Oracle.CompletedConstants -/

/--
info: @Hstar.Observation.Completion.embed_app_le_iSup : ∀ {ι : Sort u_1} [Nonempty ι] {X : ι → Hstar.Observation.Behavior},
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (g : Hstar.Observation.Behavior) {y : Hstar.Observation.Behavior},
      Hstar.Observation.Completion.embed y ≤ ⨆ i, Hstar.Observation.Completion.embed (X i) →
        Hstar.Observation.Completion.embed (g.app y) ≤ ⨆ i, Hstar.Observation.Completion.embed (g.app (X i))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.embed_app_le_iSup
/--
info: 'Hstar.Observation.Completion.embed_app_le_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.embed_app_le_iSup
/--
info: @Hstar.Observation.OTerm.osem_fill_le : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {t u : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X t ≤ Hstar.Observation.OTerm.osem X u →
        ∀ (c : Hstar.Observation.OTerm.Ctx),
          Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.Ctx.fill t c) ≤
            Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.Ctx.fill u c)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_fill_le
/--
info: 'Hstar.Observation.OTerm.osem_fill_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_fill_le
/--
info: @Hstar.Observation.OTerm.osem_le_iff_contextual : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (t u : Hstar.Observation.OTerm),
      Hstar.Observation.OTerm.osem X t ≤ Hstar.Observation.OTerm.osem X u ↔
        ∀ (c : Hstar.Observation.OTerm.Ctx),
          Hstar.Observation.OTerm.Converges X (Hstar.Observation.OTerm.Ctx.fill t c) →
            Hstar.Observation.OTerm.Converges X (Hstar.Observation.OTerm.Ctx.fill u c)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_le_iff_contextual
/--
info: 'Hstar.Observation.OTerm.osem_le_iff_contextual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_le_iff_contextual

/-! ## Hstar.Oracle.CompletedGenerators -/

/--
info: @Hstar.Observation.OTerm.CastGenerator.cast_isClosure : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.CastGenerator X g → Hstar.Observation.OTerm.IsClosure X g.castTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.CastGenerator.cast_isClosure
/--
info: 'Hstar.Observation.OTerm.CastGenerator.cast_isClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.CastGenerator.cast_isClosure
/--
info: @Hstar.Observation.OTerm.CastGenerator.cast_isStrict : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.CastGenerator X g → Hstar.Observation.OTerm.IsStrict X g.castTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.CastGenerator.cast_isStrict
/--
info: 'Hstar.Observation.OTerm.CastGenerator.cast_isStrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.CastGenerator.cast_isStrict
/--
info: @Hstar.Observation.OTerm.CastGenerator.cast_joinPreserving : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.CastGenerator X g → Hstar.Observation.OTerm.JoinPreserving X g.castTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.CastGenerator.cast_joinPreserving
/--
info: 'Hstar.Observation.OTerm.CastGenerator.cast_joinPreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.CastGenerator.cast_joinPreserving
/--
info: @Hstar.Observation.OTerm.Functor.cast_isClosure_of_joinPreserving : ∀ {ι : Sort u_1}
  {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {pol : Bool} {g : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.Functor X pol g →
        Hstar.Observation.OTerm.JoinPreserving X g.castTerm → Hstar.Observation.OTerm.IsClosure X g.castTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.Functor.cast_isClosure_of_joinPreserving
/--
info: 'Hstar.Observation.OTerm.Functor.cast_isClosure_of_joinPreserving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.Functor.cast_isClosure_of_joinPreserving

/-! ## Hstar.Oracle.CompletedTesting -/

/--
info: @Hstar.Observation.OTerm.no_osem_negation : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (n : Hstar.Observation.OTerm),
      ¬(Hstar.Observation.OTerm.osem X (n.app (Hstar.Observation.OTerm.const ⊥)) =
            Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ∧
          Hstar.Observation.OTerm.osem X
              (n.app (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity))) =
            Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.no_osem_negation
/--
info: 'Hstar.Observation.OTerm.no_osem_negation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.no_osem_negation
/--
info: @Hstar.Observation.OTerm.osem_guarded_elim : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {s t u x : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (s.testedTerm t) = Hstar.Observation.OTerm.osem X (s.testedTerm u) →
        Hstar.Observation.OTerm.osem X (s.app x) =
            Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) →
          Hstar.Observation.OTerm.osem X (t.app x) = Hstar.Observation.OTerm.osem X (u.app x)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_guarded_elim
/--
info: 'Hstar.Observation.OTerm.osem_guarded_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_guarded_elim

/-! ## Hstar.Oracle.CompletedTypes -/

/--
info: @Hstar.Observation.OTerm.osem_aConstructor_comp_test : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior},
  Hstar.Observation.OTerm.osem X
      ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app
        (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b))) ≤
    Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity))
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_aConstructor_comp_test
/--
info: 'Hstar.Observation.OTerm.osem_aConstructor_comp_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_aConstructor_comp_test
/--
info: @Hstar.Observation.OTerm.osem_aConstructor_natural : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  (g f : Hstar.Observation.OTerm),
  Hstar.Observation.OTerm.osem X
      ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app
        (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b)).app g).compTerm f)) ≤
    Hstar.Observation.OTerm.osem X
      (g.app ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app f))
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_aConstructor_natural
/--
info: 'Hstar.Observation.OTerm.osem_aConstructor_natural' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_aConstructor_natural
/--
info: @Hstar.Observation.OTerm.osem_aConstructor_sup : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  (f g : Hstar.Observation.OTerm),
  Hstar.Observation.OTerm.osem X
      ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app
        (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.j)).app f).app g)) =
    Hstar.Observation.OTerm.osem X
      (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.j)).app
            ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app f)).app
        ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor).app g))
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_aConstructor_sup
/--
info: 'Hstar.Observation.OTerm.osem_aConstructor_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_aConstructor_sup
/--
info: @Hstar.Observation.OTerm.osem_arrow_closure : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a b : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app a) =
          Hstar.Observation.OTerm.osem X a →
        Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app b) =
            Hstar.Observation.OTerm.osem X b →
          Hstar.Observation.OTerm.osem X
              ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app (a.arrowTerm b)) =
            Hstar.Observation.OTerm.osem X (a.arrowTerm b)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_arrow_closure
/--
info: 'Hstar.Observation.OTerm.osem_arrow_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_arrow_closure
/--
info: @Hstar.Observation.OTerm.osem_eq_A_of_closed_laws : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a : Hstar.Observation.OTerm},
      (∃ b, Hstar.Observation.OTerm.osem X a = Hstar.Observation.Completion.embed b) →
        Hstar.Observation.OTerm.osem X (a.app (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b))) ≤
            Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) →
          (∀ (g f : Hstar.Observation.OTerm),
              Hstar.Observation.OTerm.osem X
                  (a.app (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b)).app g).compTerm f)) ≤
                Hstar.Observation.OTerm.osem X (g.app (a.app f))) →
            (∀ (r s : Hstar.Observation.OTerm),
                Hstar.Observation.OTerm.osem X (r.compTerm s) ≤
                    Hstar.Observation.OTerm.osem X
                      (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) →
                  Hstar.Observation.OTerm.osem X (r.pairTerm s) ≤ Hstar.Observation.OTerm.osem X a) →
              Hstar.Observation.OTerm.osem X a = Hstar.Observation.Completion.A
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_eq_A_of_closed_laws
/--
info: 'Hstar.Observation.OTerm.osem_eq_A_of_closed_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_eq_A_of_closed_laws
/--
info: @Hstar.Observation.OTerm.osem_eq_A_of_laws : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (a.app (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b))) ≤
          Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) →
        (∀ (g f : Hstar.Observation.OTerm),
            Hstar.Observation.OTerm.osem X
                (a.app (((Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.b)).app g).compTerm f)) ≤
              Hstar.Observation.OTerm.osem X (g.app (a.app f))) →
          (∀ (r s : Hstar.Observation.OTerm),
              Hstar.Observation.OTerm.osem X (r.compTerm s) ≤
                  Hstar.Observation.OTerm.osem X
                    (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) →
                Hstar.Observation.OTerm.osem X (r.pairTerm s) ≤ Hstar.Observation.OTerm.osem X a) →
            Hstar.Observation.OTerm.osem X a = Hstar.Observation.Completion.A
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_eq_A_of_laws
/--
info: 'Hstar.Observation.OTerm.osem_eq_A_of_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_eq_A_of_laws
/--
info: @Hstar.Observation.OTerm.osem_intersection_eq_comp : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {a b : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app a) =
          Hstar.Observation.OTerm.osem X a →
        Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app b) =
            Hstar.Observation.OTerm.osem X b →
          Hstar.Observation.OTerm.osem X (b.compTerm a) ≤ Hstar.Observation.OTerm.osem X (a.compTerm b) →
            Hstar.Observation.OTerm.osem X (a.intersectionTerm b) = Hstar.Observation.OTerm.osem X (a.compTerm b)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_intersection_eq_comp
/--
info: 'Hstar.Observation.OTerm.osem_intersection_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_intersection_eq_comp
/--
info: @Hstar.Observation.OTerm.osem_mu_le : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {f t : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app t) =
          Hstar.Observation.OTerm.osem X t →
        Hstar.Observation.OTerm.osem X (f.app t) ≤ Hstar.Observation.OTerm.osem X t →
          Hstar.Observation.OTerm.osem X f.muTerm ≤ Hstar.Observation.OTerm.osem X t
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_mu_le
/--
info: 'Hstar.Observation.OTerm.osem_mu_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_mu_le
/--
info: @Hstar.Observation.OTerm.osem_mu_prefixed : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  (f : Hstar.Observation.OTerm),
  Hstar.Observation.OTerm.osem X (f.app f.muTerm) ≤ Hstar.Observation.OTerm.osem X f.muTerm
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_mu_prefixed
/--
info: 'Hstar.Observation.OTerm.osem_mu_prefixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_mu_prefixed
/--
info: @Hstar.Observation.OTerm.osem_pair_le_aConstructor : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι]
  {r s : Hstar.Observation.OTerm},
  Hstar.Observation.OTerm.osem X (r.compTerm s) ≤
      Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const (Hstar.Algebra.denote Hstar.Term.identity)) →
    Hstar.Observation.OTerm.osem X (r.pairTerm s) ≤
      Hstar.Observation.OTerm.osem X (Hstar.Observation.OTerm.const Hstar.Observation.Behavior.aConstructor)
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_pair_le_aConstructor
/--
info: 'Hstar.Observation.OTerm.osem_pair_le_aConstructor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_pair_le_aConstructor

/-! ## Hstar.Oracle.ComputableOrdinal -/

/--
info: @Hstar.EffectiveHierarchy.exists_presented_gt_rank : ∀ {α : Type} [inst : Primcodable α] [Inhabited α]
  {r : α → α → Prop}, PrimrecRel r → ∀ {a : α} (ha : Acc r a), ∃ o, Hstar.EffectiveHierarchy.Presented o ∧ ha.rank < o
-/
#guard_msgs in
#check @Hstar.EffectiveHierarchy.exists_presented_gt_rank
/--
info: 'Hstar.EffectiveHierarchy.exists_presented_gt_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.EffectiveHierarchy.exists_presented_gt_rank

/-! ## Hstar.Oracle.ConversionCheck -/

/--
info: Hstar.Observation.Completion.Reflection.Formal.Certificate.exact_conversion : ∀ (x y : Hstar.Term),
  Hstar.Observation.Completion.Reflection.Formal.code x = Hstar.Observation.Completion.Reflection.Formal.code y ↔
    ∃ c, c.check x y = true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.Certificate.exact_conversion
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.Certificate.exact_conversion' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.Certificate.exact_conversion

/-! ## Hstar.Oracle.CountablePrograms -/

/--
info: Hstar.Observation.Completion.Reflection.countable_closure : ∀ (a : ℕ → Hstar.Observation.Completion)
  (f : ℕ → Hstar.Observation.Completion → Hstar.Observation.Completion),
  ∃ M,
    M.Countable ∧
      Hstar.Observation.Completion.Reflection.ClosedPrograms M ∧
        (∀ (i : ℕ), M (a i)) ∧ ∀ (i : ℕ) (x : Hstar.Observation.Completion), M x → M (f i x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.countable_closure
/--
info: 'Hstar.Observation.Completion.Reflection.countable_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.countable_closure
/--
info: @Hstar.Observation.Completion.Reflection.small_tables : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (a : ℕ → Hstar.Observation.Completion),
      ∃ M,
        M.Countable ∧
          Hstar.Observation.Completion.Reflection.ClosedPrograms M ∧
            (∀ (i : ℕ), M (a i)) ∧
              M z ∧
                M s ∧
                  M k ∧
                    Hstar.Observation.Completion.Reflection.RelativeTables M z s k ∧
                      ∃ P,
                        ¬∃ q,
                            M q ∧
                              ∀ (x : Hstar.Observation.Completion),
                                Hstar.Observation.Completion.Reflection.Data z s x →
                                  (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ P x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.small_tables
/--
info: 'Hstar.Observation.Completion.Reflection.small_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.small_tables

/-! ## Hstar.Oracle.Coupled -/

/--
info: Hstar.Observation.Completion.A_eq_exact : Hstar.Observation.Completion.A =
  sSup
    {p | ∃ r s, r.comp s = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ∧ p = r.pair s}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.A_eq_exact
/--
info: 'Hstar.Observation.Completion.A_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.A_eq_exact
/--
info: Hstar.Observation.Completion.disjointTerm_eq : Hstar.Observation.Completion.embed
    (Hstar.Algebra.denote Hstar.Observation.Completion.disjointTerm) =
  sSup
    {z |
      ∃ p q,
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app p).app q =
            Hstar.Observation.Completion.embed ⊥ ∧
          z = p.pair q}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.disjointTerm_eq
/--
info: 'Hstar.Observation.Completion.disjointTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.disjointTerm_eq

/-! ## Hstar.Oracle.CutArithmetic -/

/--
info: @Hstar.Power.lower_correct : ∀ {Γ : Hstar.Power.Ctx} {k : Hstar.Power.Kind} (a : Hstar.Power.Expr Γ k)
  (σ : Hstar.Observation.Completion.Cut.Store) (ρ : Hstar.Power.Env Γ),
  (Hstar.Power.Related σ fun {s} => ρ) →
    Hstar.Power.Matches k (Hstar.Observation.Completion.Cut.Raw.run σ (Hstar.Power.lower a))
      (Hstar.Power.eval (fun {s} => ρ) a)
-/
#guard_msgs in
#check @Hstar.Power.lower_correct
/--
info: 'Hstar.Power.lower_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lower_correct
/--
info: Hstar.Power.lower_sentence : ∀ (p : Hstar.Power.Pred []) (σ : Hstar.Observation.Completion.Cut.Store),
  Hstar.Observation.Completion.Cut.Raw.run σ (Hstar.Power.lower p) = Hstar.Observation.Completion.embed ⊥ ↔
    Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.lower_sentence
/--
info: 'Hstar.Power.lower_sentence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lower_sentence
/--
info: @Hstar.Power.lower_sub : ∀ {Γ Δ : Hstar.Power.Ctx} {k : Hstar.Power.Kind} (a : Hstar.Power.Expr Γ k)
  (r : Hstar.Power.Sub Γ Δ) (f : ℕ → Hstar.Observation.Completion.Cut.Raw),
  (∀ {t : Hstar.Power.Base} (i : Hstar.Power.Var Γ t), Hstar.Power.lower (r i) = f (Hstar.Power.index i)) →
    Hstar.Power.lower (Hstar.Power.sub (fun {s} => r) a) =
      Hstar.Observation.Completion.Cut.Raw.sub f (Hstar.Power.lower a)
-/
#guard_msgs in
#check @Hstar.Power.lower_sub
/--
info: 'Hstar.Power.lower_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lower_sub

/-! ## Hstar.Oracle.CutCalculus -/

/--
info: @Hstar.Observation.Completion.Cut.Seq.sound : ∀ {Γ : Hstar.Observation.Completion.Cut.Context}
  {p q : Hstar.Observation.Completion.Cut.Raw} (d : Hstar.Observation.Completion.Cut.Seq Γ p q)
  (ρ : Hstar.Observation.Completion.Cut.Store),
  Hstar.Observation.Completion.Cut.Admits Γ ρ →
    Hstar.Observation.Completion.Cut.Raw.run ρ p = Hstar.Observation.Completion.embed ⊥ →
      Hstar.Observation.Completion.Cut.Raw.run ρ q = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Seq.sound
/--
info: 'Hstar.Observation.Completion.Cut.Seq.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Seq.sound

/-! ## Hstar.Oracle.CutCompiler -/

/--
info: @Hstar.Power.lowerProof : {Γ : Hstar.Power.Ctx} →
  {p : Hstar.Power.Pred Γ} →
    Hstar.Power.Deriv Hstar.Power.Scope.full p →
      Hstar.Observation.Completion.Cut.Seq (Hstar.Power.Guards Γ) Hstar.Observation.Completion.Cut.Raw.unit
        (Hstar.Power.lower p)
-/
#guard_msgs in
#check @Hstar.Power.lowerProof
/--
info: 'Hstar.Power.lowerProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lowerProof
/--
info: @Hstar.Power.lowerProof_zero : ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p)
  (ρ : Hstar.Observation.Completion.Cut.Store),
  Hstar.Observation.Completion.Cut.Raw.run ρ (Hstar.Power.lower p) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Power.lowerProof_zero
/--
info: 'Hstar.Power.lowerProof_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lowerProof_zero

/-! ## Hstar.Oracle.CutDerivation -/

/--
info: @Hstar.Observation.Completion.Cut.Seq.betaL : {Γ : Hstar.Observation.Completion.Cut.Context} →
  (p : Hstar.Observation.Completion.Cut.Raw) →
    Hstar.Observation.Completion.Cut.Seq (true :: Γ) (Hstar.Observation.Completion.Cut.ext p.collect) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Seq.betaL
/--
info: 'Hstar.Observation.Completion.Cut.Seq.betaL' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Seq.betaL
/--
info: @Hstar.Observation.Completion.Cut.Seq.betaR : {Γ : Hstar.Observation.Completion.Cut.Context} →
  (p : Hstar.Observation.Completion.Cut.Raw) →
    Hstar.Observation.Completion.Cut.Seq (true :: Γ) p (Hstar.Observation.Completion.Cut.ext p.collect)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Seq.betaR
/--
info: 'Hstar.Observation.Completion.Cut.Seq.betaR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Seq.betaR
/--
info: @Hstar.Observation.Completion.Cut.Seq.comprehend : {Γ : Hstar.Observation.Completion.Cut.Context} →
  (p : Hstar.Observation.Completion.Cut.Raw) →
    Hstar.Observation.Completion.Cut.Seq Γ Hstar.Observation.Completion.Cut.Raw.unit
      (Hstar.Observation.Completion.Cut.deny
        (Hstar.Observation.Completion.Cut.deny (Hstar.Observation.Completion.Cut.agrees p)).all)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Seq.comprehend
/--
info: 'Hstar.Observation.Completion.Cut.Seq.comprehend' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Seq.comprehend

/-! ## Hstar.Oracle.CutPairs -/

/--
info: Hstar.Observation.Completion.Cut.Raw.pairs_inf : ∀ (f : Hstar.Observation.Completion.Cut.Raw)
  (ρ : Hstar.Observation.Completion.Cut.Store) (g : (ℕ → Prop) → Hstar.Observation.Completion),
  (∀ (p : ℕ → Prop),
      ((Hstar.Observation.Completion.Cut.Raw.run ρ f).app (Hstar.Observation.Completion.Cut.name p).annihilator).app
          (Hstar.Observation.Completion.Cut.name p) =
        (g p).annihilator) →
    Hstar.Observation.Completion.Cut.Raw.run ρ f.pairs = (⨅ p, g p).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.pairs_inf
/--
info: 'Hstar.Observation.Completion.Cut.Raw.pairs_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.pairs_inf
/--
info: Hstar.Observation.Completion.Cut.Raw.run_pairs : ∀ (f : Hstar.Observation.Completion.Cut.Raw)
  (ρ : Hstar.Observation.Completion.Cut.Store),
  Hstar.Observation.Completion.Cut.Raw.run ρ f.pairs =
    ⨆ p,
      ((Hstar.Observation.Completion.Cut.Raw.run ρ f).app (Hstar.Observation.Completion.Cut.name p).annihilator).app
        (Hstar.Observation.Completion.Cut.name p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.run_pairs
/--
info: 'Hstar.Observation.Completion.Cut.Raw.run_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.run_pairs

/-! ## Hstar.Oracle.CutSize -/

/--
info: Hstar.Observation.Completion.Cut.Raw.nodes_all : ∀ (p : Hstar.Observation.Completion.Cut.Raw), p.all.nodes = p.nodes + 2
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.nodes_all
/--
info: 'Hstar.Observation.Completion.Cut.Raw.nodes_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.nodes_all
/--
info: Hstar.Observation.Completion.Cut.Raw.nodes_allNat : ∀ (p : Hstar.Observation.Completion.Cut.Raw),
  p.allNat.nodes = p.nodes + 48
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.nodes_allNat
/--
info: 'Hstar.Observation.Completion.Cut.Raw.nodes_allNat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.nodes_allNat
/--
info: Hstar.Observation.Completion.Cut.Raw.nodes_collect : ∀ (p : Hstar.Observation.Completion.Cut.Raw),
  p.collect.nodes = p.nodes + 57
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.nodes_collect
/--
info: 'Hstar.Observation.Completion.Cut.Raw.nodes_collect' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.nodes_collect
/--
info: @Hstar.Power.lower_nodes : ∀ {Γ : Hstar.Power.Ctx} {k : Hstar.Power.Kind} (a : Hstar.Power.Expr Γ k),
  (Hstar.Power.lower a).nodes ≤ 57 * Hstar.Power.nodes a
-/
#guard_msgs in
#check @Hstar.Power.lower_nodes
/--
info: 'Hstar.Power.lower_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.lower_nodes

/-! ## Hstar.Oracle.CutTerms -/

/--
info: Hstar.Observation.Completion.Cut.Raw.collect_beta : ∀ (ρ : Hstar.Observation.Completion.Cut.Store)
  (p : Hstar.Observation.Completion.Cut.Raw) (n : ℕ),
  (Hstar.Observation.Completion.Cut.Raw.run ρ p.collect).app (Hstar.Observation.Completion.Cut.numeral n) =
      Hstar.Observation.Completion.embed ⊥ ↔
    Hstar.Observation.Completion.Cut.Raw.run
        (Hstar.Observation.Completion.Cut.cons (Hstar.Observation.Completion.Cut.numeral n) ρ) p =
      Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Raw.collect_beta
/--
info: 'Hstar.Observation.Completion.Cut.Raw.collect_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Raw.collect_beta

/-! ## Hstar.Oracle.CutVerdict -/

/--
info: Hstar.Observation.Completion.Cuts.additive_premises : ∀ (e : Hstar.Observation.Behavior),
  (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Cuts.premises e)).Additive
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.additive_premises
/--
info: 'Hstar.Observation.Completion.Cuts.additive_premises' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.additive_premises
/--
info: @Hstar.Observation.Completion.Cuts.inductive_exact : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ {s : Set Hstar.Observation.Completion},
      Hstar.Observation.Completion.allPairs ⊆ s →
        ∀ (n : ℕ),
          (Hstar.Observation.Completion.inductiveSup s
                  (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Cuts.premises e))).app
              (Hstar.Observation.Completion.embed
                (Hstar.Observation.Completion.Cuts.probe.app (Hstar.PartrecCompiler.num n))) =
            if Acc r n then Hstar.Observation.Completion.embed Hstar.Plotkin.idB
            else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.inductive_exact
/--
info: 'Hstar.Observation.Completion.Cuts.inductive_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.inductive_exact

/-! ## Hstar.Oracle.Cuts -/

/--
info: Hstar.Observation.Completion.Cuts.lower_mono : Monotone Hstar.Observation.Completion.Cuts.lower
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.lower_mono
/--
info: 'Hstar.Observation.Completion.Cuts.lower_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.lower_mono
/--
info: Hstar.Observation.Completion.Cuts.upper_anti : Antitone Hstar.Observation.Completion.Cuts.upper
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.upper_anti
/--
info: 'Hstar.Observation.Completion.Cuts.upper_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.upper_anti

/-! ## Hstar.Oracle.DataTerms -/

/--
info: @Hstar.Observation.Completion.DataTerms.Spells.prod : ∀ {α β : Type} {a b : Hstar.Observation.Completion.DataTerms}
  {A : Hstar.Observation.Completion.DataPrograms α} {D : Hstar.Observation.Completion.DataPrograms β},
  a.Spells A → b.Spells D → (a.prod b).Spells (A.prod D)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataTerms.Spells.prod
/--
info: 'Hstar.Observation.Completion.DataTerms.Spells.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataTerms.Spells.prod
/--
info: @Hstar.Observation.Completion.DataTerms.Spells.project : ∀ {α : Type} {a : Hstar.Observation.Completion.DataTerms}
  {A : Hstar.Observation.Completion.DataPrograms α},
  a.Spells A → Hstar.Observation.Completion.DataTerms.value a.project = A.project
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataTerms.Spells.project
/--
info: 'Hstar.Observation.Completion.DataTerms.Spells.project' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataTerms.Spells.project
/--
info: @Hstar.Observation.Completion.DataTerms.Spells.sum : ∀ {α β : Type} {a b : Hstar.Observation.Completion.DataTerms}
  {A : Hstar.Observation.Completion.DataPrograms α} {D : Hstar.Observation.Completion.DataPrograms β},
  a.Spells A → b.Spells D → (a.sum b).Spells (A.sum D)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataTerms.Spells.sum
/--
info: 'Hstar.Observation.Completion.DataTerms.Spells.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataTerms.Spells.sum
/--
info: @Hstar.Observation.Completion.DataTerms.Spells.trees : ∀ {α : Type} {a : Hstar.Observation.Completion.DataTerms}
  {A : Hstar.Observation.Completion.DataPrograms α}, a.Spells A → a.trees.Spells A.trees
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataTerms.Spells.trees
/--
info: 'Hstar.Observation.Completion.DataTerms.Spells.trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataTerms.Spells.trees

/-! ## Hstar.Oracle.Deferred -/

/--
info: @Hstar.Forward.deferred_eventually : ∀ {α : Type} {rules : Hstar.Forward.Rules α} {axioms facts : ℕ → Set α}
  {pending : Finset α} {p : α},
  Hstar.Forward.Fair rules axioms facts →
    Hstar.Forward.Derives rules ((⋃ n, axioms n) ∪ ↑pending) p →
      (∀ q ∈ pending, Hstar.Forward.Derives rules (⋃ n, axioms n) q) → ∃ n, p ∈ facts n
-/
#guard_msgs in
#check @Hstar.Forward.deferred_eventually
/--
info: 'Hstar.Forward.deferred_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Forward.deferred_eventually

/-! ## Hstar.Oracle.DiagonalGuard -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.compare_diagonal : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.Finite.Diagonal (Hstar.Observation.Completion.Reflection.Data z s)
      (Hstar.Observation.Completion.Reflection.Finite.compareData k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.compare_diagonal
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.compare_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.compare_diagonal
/--
info: @Hstar.Observation.Completion.Reflection.Finite.orbit_recognize : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s)
            ((Hstar.Observation.Completion.Reflection.Finite.compareData k).app x) =
          Hstar.Observation.Completion.Generation.box.app x ↔
        Hstar.Observation.Completion.Reflection.Data z s x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.orbit_recognize
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.orbit_recognize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.orbit_recognize
/--
info: @Hstar.Observation.Completion.Reflection.Finite.recognize : ∀ {D : Hstar.Observation.Completion → Prop}
  {e u : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Reflection.Finite.Diagonal D u →
      ∀ (x : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Generation.select e (u.app x) = Hstar.Observation.Completion.Generation.box.app x ↔
          D x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.recognize
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.recognize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.recognize
/--
info: Hstar.Observation.Completion.Reflection.Finite.value_compare : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.DataTerms.value a.compareTerm =
    Hstar.Observation.Completion.Reflection.Finite.compareData (Hstar.Observation.Completion.DataTerms.value a.k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.value_compare
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.value_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.value_compare

/-! ## Hstar.Oracle.DiscreteComprehension -/

/--
info: @Hstar.Observation.Completion.Shallow.Basis.comprehension_iff : ∀ {D : Hstar.Observation.Completion → Prop}
  {d : Hstar.Observation.Completion},
  (∀ (x : Hstar.Observation.Completion), Hstar.Observation.Completion.Shallow.Basis.Decodes (d.app x) (D x)) →
    ((∀ (φ : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Shallow.Basis.concrete.Form Hstar.Observation.Completion.Shallow.Basis.Valid φ →
          Hstar.Observation.Completion.Shallow.Basis.Valid
            (Hstar.Observation.Completion.Shallow.Basis.concrete.collect d φ)) ↔
      Hstar.Observation.Completion.Shallow.Basis.Valid
        (Hstar.Observation.Completion.Shallow.Basis.concrete.collect d
          Hstar.Observation.Completion.Shallow.Basis.concrete.unequal))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.comprehension_iff
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.comprehension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.comprehension_iff
/--
info: @Hstar.Observation.Completion.Shallow.Basis.unequal_iff_isolated : ∀ {D : Hstar.Observation.Completion → Prop}
  {d : Hstar.Observation.Completion},
  (∀ (x : Hstar.Observation.Completion), Hstar.Observation.Completion.Shallow.Basis.Decodes (d.app x) (D x)) →
    (Hstar.Observation.Completion.Shallow.Basis.Valid
        (Hstar.Observation.Completion.Shallow.Basis.concrete.collect d
          Hstar.Observation.Completion.Shallow.Basis.concrete.unequal) ↔
      Hstar.Observation.Completion.Isolated D)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.unequal_iff_isolated
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.unequal_iff_isolated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.unequal_iff_isolated
/--
info: @Hstar.Observation.Completion.hasKernels_iff : ∀ {D : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.HasKernels D ↔ Hstar.Observation.Completion.Isolated D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.hasKernels_iff
/--
info: 'Hstar.Observation.Completion.hasKernels_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.hasKernels_iff
/--
info: Hstar.Observation.Completion.kernels_fixed_iff : ∀ (c : Hstar.Observation.Completion),
  (∀ (x : Hstar.Observation.Completion), x ≤ c.app x) →
    (∀ (x : Hstar.Observation.Completion), c.app (c.app x) = c.app x) →
      ((Hstar.Observation.Completion.HasKernels fun x => c.app x = x) ↔
        ∀ (x : Hstar.Observation.Completion), c.app x = Hstar.Observation.Completion.embed TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.kernels_fixed_iff
/--
info: 'Hstar.Observation.Completion.kernels_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.kernels_fixed_iff

/-! ## Hstar.Oracle.DomainAlgebra -/

/--
info: @Hstar.Observation.Completion.DomainAlg.DomProof.sound : ∀ {Γ : Hstar.Observation.Completion.DomainAlg.DomTheory}
  {env : Hstar.Observation.Completion.RelHorn.RelEnv},
  Hstar.Observation.Completion.RelHorn.RelModels env Γ.compile →
    ∀ {p q : Hstar.Observation.Completion.DomainAlg.FPred} (d : Hstar.Observation.Completion.DomainAlg.DomProof Γ p q),
      Hstar.Observation.Completion.RelHorn.RPred.sem env p.compile ≤
        Hstar.Observation.Completion.RelHorn.RPred.sem env q.compile
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.DomProof.sound
/--
info: 'Hstar.Observation.Completion.DomainAlg.DomProof.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.DomProof.sound

/-! ## Hstar.Oracle.DomainDiscovery -/

/--
info: Hstar.Observation.Completion.DomainAlg.ackFix_total_discovered : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackFix_total_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackFix_total_discovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackFix_total_discovered
/--
info: Hstar.Observation.Completion.DomainAlg.ackermann_discovered : Hstar.Observation.Completion.DomainAlg.discover 4
    Hstar.Observation.Completion.DomainAlg.ackDomTheory
    (Hstar.Observation.Completion.DomainAlg.FPred.top, Hstar.Observation.Completion.DomainAlg.ackT) =
  true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackermann_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackermann_discovered' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackermann_discovered
/--
info: Hstar.Observation.Completion.DomainAlg.add_discovered : Hstar.Observation.Completion.DomainAlg.discover 3
    Hstar.Observation.Completion.DomainAlg.addTheory
    (Hstar.Observation.Completion.DomainAlg.FPred.top,
      Hstar.Observation.Completion.DomainAlg.FPred.dom Hstar.Observation.Completion.DomainAlg.addR) =
  true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.add_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.add_discovered' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.add_discovered
/--
info: Hstar.Observation.Completion.DomainAlg.countdown_discovered : Hstar.Observation.Completion.DomainAlg.discover 2
    Hstar.Observation.Completion.DomainAlg.countdownTheory
    (Hstar.Observation.Completion.DomainAlg.FPred.top,
      Hstar.Observation.Completion.DomainAlg.FPred.dom Hstar.Observation.Completion.DomainAlg.countR) =
  true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.countdown_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.countdown_discovered' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.countdown_discovered
/--
info: @Hstar.Observation.Completion.DomainAlg.discover_sound : ∀ {fuel : ℕ}
  {Γ : Hstar.Observation.Completion.DomainAlg.DomTheory}
  {goal : Hstar.Observation.Completion.DomainAlg.FPred × Hstar.Observation.Completion.DomainAlg.FPred},
  Hstar.Observation.Completion.DomainAlg.discover fuel Γ goal = true →
    Nonempty (Hstar.Observation.Completion.DomainAlg.DomProof Γ goal.1 goal.2)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.discover_sound
/--
info: 'Hstar.Observation.Completion.DomainAlg.discover_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.discover_sound
/--
info: Hstar.Observation.Completion.DomainAlg.partial_never_discovered : ∀ (n : ℕ),
  Hstar.Observation.Completion.DomainAlg.discover n Hstar.Observation.Completion.DomainAlg.partialTheory
      (Hstar.Observation.Completion.DomainAlg.FPred.top,
        Hstar.Observation.Completion.DomainAlg.FPred.dom Hstar.Observation.Completion.DomainAlg.countR) =
    false
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.partial_never_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.partial_never_discovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.partial_never_discovered
/--
info: Hstar.Observation.Completion.DomainAlg.seqComp_discovered : Hstar.Observation.Completion.DomainAlg.discover 4
    Hstar.Observation.Completion.DomainAlg.seqCompTheory
    (Hstar.Observation.Completion.DomainAlg.FPred.top,
      Hstar.Observation.Completion.DomainAlg.FPred.dom Hstar.Observation.Completion.DomainAlg.progH) =
  true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.seqComp_discovered
/--
info: 'Hstar.Observation.Completion.DomainAlg.seqComp_discovered' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.seqComp_discovered

/-! ## Hstar.Oracle.DomainGuard -/

/--
info: @Hstar.Observation.Completion.Classifies.guard_comp_comm : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α}
  {P₁ P₂ : α → Prop} {d₁ d₂ : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P₁ d₁ →
    Hstar.Observation.Completion.Classifies T P₂ d₂ →
      (Hstar.Observation.Completion.guardOp T.cast d₁).comp (Hstar.Observation.Completion.guardOp T.cast d₂) =
        (Hstar.Observation.Completion.guardOp T.cast d₂).comp (Hstar.Observation.Completion.guardOp T.cast d₁)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Classifies.guard_comp_comm
/--
info: 'Hstar.Observation.Completion.Classifies.guard_comp_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Classifies.guard_comp_comm
/--
info: @Hstar.Observation.Completion.Classifies.guard_comp_eq_and : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α}
  {P₁ P₂ : α → Prop} {d₁ d₂ : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P₁ d₁ →
    Hstar.Observation.Completion.Classifies T P₂ d₂ →
      (Hstar.Observation.Completion.guardOp T.cast d₁).comp (Hstar.Observation.Completion.guardOp T.cast d₂) =
        Hstar.Observation.Completion.guardOp T.cast
          (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app d₁).app d₂)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Classifies.guard_comp_eq_and
/--
info: 'Hstar.Observation.Completion.Classifies.guard_comp_eq_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Classifies.guard_comp_eq_and
/--
info: @Hstar.Observation.Completion.Classifies.guard_idem : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α} {P : α → Prop}
  {d : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P d →
    (Hstar.Observation.Completion.guardOp T.cast d).comp (Hstar.Observation.Completion.guardOp T.cast d) =
      Hstar.Observation.Completion.guardOp T.cast d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Classifies.guard_idem
/--
info: 'Hstar.Observation.Completion.Classifies.guard_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Classifies.guard_idem
/--
info: @Hstar.Observation.Completion.Classifies.guard_le_iff : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α} {P : α → Prop}
  {d : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P d →
    ∀ {a b : Hstar.Observation.Completion},
      (Hstar.Observation.Completion.guardOp T.cast d).app a ≤ (Hstar.Observation.Completion.guardOp T.cast d).app b ↔
        ∀ (x : α),
          P x →
            a.app (Hstar.Observation.Completion.embed (T.encode x)) ≤
              b.app (Hstar.Observation.Completion.embed (T.encode x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Classifies.guard_le_iff
/--
info: 'Hstar.Observation.Completion.Classifies.guard_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Classifies.guard_le_iff
/--
info: Hstar.Observation.Completion.NoGo.no_bool_nwf : ¬∃ W,
    ∀ (R : ℕ → ℕ → Prop) (r : Hstar.Observation.Completion),
      Hstar.Observation.Completion.NoGo.RepresentsBool R r →
        (WellFounded R → W.app r = Hstar.Observation.Completion.embed Hstar.Observation.Behavior.falseSelector) ∧
          (¬WellFounded R → W.app r = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.NoGo.no_bool_nwf
/--
info: 'Hstar.Observation.Completion.NoGo.no_bool_nwf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.NoGo.no_bool_nwf
/--
info: Hstar.Observation.Completion.NoGo.no_bool_wf : ¬∃ W,
    ∀ (R : ℕ → ℕ → Prop) (r : Hstar.Observation.Completion),
      Hstar.Observation.Completion.NoGo.RepresentsBool R r →
        (WellFounded R → W.app r = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ∧
          (¬WellFounded R → W.app r = Hstar.Observation.Completion.embed Hstar.Observation.Behavior.falseSelector)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.NoGo.no_bool_wf
/--
info: 'Hstar.Observation.Completion.NoGo.no_bool_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.NoGo.no_bool_wf
/--
info: Hstar.Observation.Completion.NoGo.no_semi_nwf : ¬∃ W,
    ∀ (R : ℕ → ℕ → Prop) (r : Hstar.Observation.Completion),
      Hstar.Observation.Completion.NoGo.RepresentsSemi R r →
        (¬WellFounded R → W.app r = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ∧
          (WellFounded R → W.app r = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.NoGo.no_semi_nwf
/--
info: 'Hstar.Observation.Completion.NoGo.no_semi_nwf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.NoGo.no_semi_nwf
/--
info: Hstar.Observation.Completion.NoGo.no_semi_wf : ¬∃ W,
    ∀ (R : ℕ → ℕ → Prop) (r : Hstar.Observation.Completion),
      Hstar.Observation.Completion.NoGo.RepresentsSemi R r →
        (WellFounded R → W.app r = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ∧
          (¬WellFounded R → W.app r = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.NoGo.no_semi_wf
/--
info: 'Hstar.Observation.Completion.NoGo.no_semi_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.NoGo.no_semi_wf
/--
info: Hstar.Observation.Completion.cycle_union_counterexample : ∃ f₁ f₂,
  f₁.Additive ∧
    f₂.Additive ∧
      Hstar.Observation.Completion.inductiveSup Set.univ (f₁ ⊔ f₂) <
          Hstar.Observation.Completion.inductiveSup Set.univ f₁ ⊓
            Hstar.Observation.Completion.inductiveSup Set.univ f₂ ∧
        Hstar.Observation.Completion.enumGuard Hstar.Observation.Completion.DiscreteTestable.nat
            (Hstar.Observation.Completion.inductiveSup Set.univ (f₁ ⊔ f₂)) <
          (Hstar.Observation.Completion.enumGuard Hstar.Observation.Completion.DiscreteTestable.nat
                (Hstar.Observation.Completion.inductiveSup Set.univ f₁)).comp
            (Hstar.Observation.Completion.enumGuard Hstar.Observation.Completion.DiscreteTestable.nat
              (Hstar.Observation.Completion.inductiveSup Set.univ f₂))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.cycle_union_counterexample
/--
info: 'Hstar.Observation.Completion.cycle_union_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.cycle_union_counterexample
/--
info: @Hstar.Observation.Completion.enumGuard_acceleration : ∀ {α : Type}
  (T : Hstar.Observation.Completion.DiscreteTestable α) {f : Hstar.Observation.Completion},
  f.Additive →
    Hstar.Observation.Completion.enumGuard T
        (Hstar.Observation.Completion.inductiveSup Set.univ
          (f.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f))) =
      Hstar.Observation.Completion.enumGuard T (Hstar.Observation.Completion.inductiveSup Set.univ f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.enumGuard_acceleration
/--
info: 'Hstar.Observation.Completion.enumGuard_acceleration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.enumGuard_acceleration
/--
info: @Hstar.Observation.Completion.graphToGuard_guardedGraph : ∀ {α : Type}
  (T : Hstar.Observation.Completion.DiscreteTestable α) (P : α → Prop) (a : Hstar.Observation.Completion),
  Hstar.Observation.Completion.graphToGuard T
      (Hstar.Observation.Completion.guardedGraph T.toTestable (Hstar.Observation.Completion.domStates T.toTestable P)
        a) =
    (Hstar.Observation.Completion.enumGuard T (Hstar.Observation.Completion.domStates T.toTestable P)).app a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.graphToGuard_guardedGraph
/--
info: 'Hstar.Observation.Completion.graphToGuard_guardedGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.graphToGuard_guardedGraph

/-! ## Hstar.Oracle.DomainSaturation -/

/--
info: Hstar.Observation.Completion.DomainAlg.ablation_no_diaParam_fails : Hstar.Observation.Completion.DomainAlg.discoversAckTotal
    7
    (Hstar.Observation.Completion.DomainAlg.ackFullUniverse.without
      (Hstar.Observation.Completion.DomainAlg.DTerm.fpred
        (Hstar.Observation.Completion.DomainAlg.FPred.dia Hstar.Observation.Completion.DomainAlg.ackE'
          (Hstar.Observation.Completion.DomainAlg.FPred.param Hstar.Observation.Completion.DomainAlg.ackAll)))) =
  false
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ablation_no_diaParam_fails
/--
info: 'Hstar.Observation.Completion.DomainAlg.ablation_no_diaParam_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ablation_no_diaParam_fails
/--
info: Hstar.Observation.Completion.DomainAlg.ablation_no_dia_fails : Hstar.Observation.Completion.DomainAlg.discoversAckTotal
    7
    (Hstar.Observation.Completion.DomainAlg.ackFullUniverse.without
      (Hstar.Observation.Completion.DomainAlg.DTerm.fpred
        (Hstar.Observation.Completion.DomainAlg.FPred.dia Hstar.Observation.Completion.DomainAlg.ackE'
          Hstar.Observation.Completion.DomainAlg.ackT))) =
  false
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ablation_no_dia_fails
/--
info: 'Hstar.Observation.Completion.DomainAlg.ablation_no_dia_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ablation_no_dia_fails
/--
info: Hstar.Observation.Completion.DomainAlg.ablation_no_domE'_fails : Hstar.Observation.Completion.DomainAlg.discoversAckTotal
    7
    (Hstar.Observation.Completion.DomainAlg.ackFullUniverse.without
      (Hstar.Observation.Completion.DomainAlg.DTerm.fpred
        (Hstar.Observation.Completion.DomainAlg.FPred.dom Hstar.Observation.Completion.DomainAlg.ackE'))) =
  false
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ablation_no_domE'_fails
/--
info: 'Hstar.Observation.Completion.DomainAlg.ablation_no_domE'_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ablation_no_domE'_fails
/--
info: Hstar.Observation.Completion.DomainAlg.ablation_no_forall_fails : Hstar.Observation.Completion.DomainAlg.discoversAckTotal
    7
    (Hstar.Observation.Completion.DomainAlg.ackFullUniverse.without
      (Hstar.Observation.Completion.DomainAlg.DTerm.ipred Hstar.Observation.Completion.DomainAlg.ackAll)) =
  false
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ablation_no_forall_fails
/--
info: 'Hstar.Observation.Completion.DomainAlg.ablation_no_forall_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ablation_no_forall_fails
/--
info: Hstar.Observation.Completion.DomainAlg.ackFix_total_from_saturation : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackFix_total_from_saturation
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackFix_total_from_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackFix_total_from_saturation
/--
info: Hstar.Observation.Completion.DomainAlg.ackFull_saturated : Hstar.Observation.Completion.DomainAlg.discoversAckTotal 6
    Hstar.Observation.Completion.DomainAlg.ackFullUniverse =
  true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.ackFull_saturated
/--
info: 'Hstar.Observation.Completion.DomainAlg.ackFull_saturated' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.ackFull_saturated
/--
info: Hstar.Observation.Completion.DomainAlg.saturate_sound : ∀ (fuel : ℕ)
  (U : Hstar.Observation.Completion.DomainAlg.TermUniverse) (Γ : Hstar.Observation.Completion.DomainAlg.DomTheory),
  Hstar.Observation.Completion.DomainAlg.SatState.Sound Γ U (Hstar.Observation.Completion.DomainAlg.saturate fuel U Γ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DomainAlg.saturate_sound
/--
info: 'Hstar.Observation.Completion.DomainAlg.saturate_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DomainAlg.saturate_sound

/-! ## Hstar.Oracle.EGraph -/

/--
info: Hstar.Semiset.EGraph.Example.many_spellings : ∀ (n : ℕ),
  ∃ s,
    s.card = 2 ^ 2 ^ n ∧
      ∀ t ∈ s, t ∈ Hstar.Semiset.EGraph.Example.eGraph.stage (n + 4) Hstar.Semiset.EGraph.Example.EClassId.identity
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.Example.many_spellings
/--
info: 'Hstar.Semiset.EGraph.Example.many_spellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.Example.many_spellings
/--
info: @Hstar.Semiset.EGraph.extends_of_entries : ∀ {α : Type} (g : Hstar.Semiset.EGraph α)
  {value : α → Hstar.Observation.Behavior} {β : Type} {g' : Hstar.Semiset.EGraph β}
  {value' : β → Hstar.Observation.Behavior} (h : g.Sound value) (h' : g'.Sound value') (m : α → β),
  g'.sKey = m g.sKey →
    g'.kKey = m g.kKey →
      g'.jKey = m g.jKey →
        (∀ (i j k : α), g.applyKey i j = some k → g'.applyKey (m i) (m j) = some (m k)) →
          (g.index h).Extends (g'.index h') m
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.extends_of_entries
/--
info: 'Hstar.Semiset.EGraph.extends_of_entries' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.extends_of_entries
/--
info: @Hstar.Semiset.EGraph.loop_unbounded : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {e i : α} {t : Hstar.Term},
  g.lookup Hstar.Term.identity = some e →
    g.lookup t = some i → g.applyKey e i = some i → ∀ (n : ℕ), ∃ u, g.lookup u = some i ∧ n ≤ Hstar.PlotkinFlat.depth u
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.loop_unbounded
/--
info: 'Hstar.Semiset.EGraph.loop_unbounded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.loop_unbounded
/--
info: @Hstar.Semiset.EGraph.missing_spelling : ∀ {α : Type} (g : Hstar.Semiset.EGraph α)
  {value : α → Hstar.Observation.Behavior} [Finite α],
  g.Sound value → ∀ (x : Hstar.Observation.Behavior), ∃ t, Hstar.Algebra.denote t = x ∧ g.lookup t = none
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.missing_spelling
/--
info: 'Hstar.Semiset.EGraph.missing_spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.missing_spelling
/--
info: @Hstar.Semiset.EGraph.quotedApp_spec : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {t u : Hstar.Term} {i j : α},
  g.lookup t = some i →
    g.lookup u = some j →
      g.quotedApp { key := i } { key := j } = Option.map Hstar.Semiset.EGraph.Handle.mk (g.lookup (t.app u))
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.quotedApp_spec
/--
info: 'Hstar.Semiset.EGraph.quotedApp_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.quotedApp_spec
/--
info: @Hstar.Semiset.EGraph.stage_limit : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {value : α → Hstar.Observation.Behavior}
  (h : g.Sound value) (i : α), ⨆ n, Hstar.Semiset.pack (g.stage n i) = (g.index h).view i
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.stage_limit
/--
info: 'Hstar.Semiset.EGraph.stage_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.stage_limit

/-! ## Hstar.Oracle.EffectiveBasis -/

/--
info: @Hstar.Observation.Completion.Additive.effective_iff : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    ∀ (g : Hstar.Observation.Completion),
      (∃ b, f.covariantSup g = Hstar.Observation.Completion.embed b) ↔
        ∃ p,
          REPred p ∧
            (∀ (n : ℕ),
                p n →
                  f.app (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Profile.val n)) ≤
                    g.app (f.covariantSup g)) ∧
              ∀ (y : Hstar.Observation.Completion),
                f.app y ≤ g.app (Hstar.Observation.Completion.generated p) →
                  y ≤ Hstar.Observation.Completion.generated p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.effective_iff
/--
info: 'Hstar.Observation.Completion.Additive.effective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.effective_iff
/--
info: @Hstar.Observation.Completion.Additive.not_re : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    ∀ {g : Hstar.Observation.Completion},
      (∀ (b : Hstar.Observation.Behavior), f.covariantSup g ≠ Hstar.Observation.Completion.embed b) →
        ¬REPred fun n =>
            f.app (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Profile.val n)) ≤
              g.app (f.covariantSup g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.not_re
/--
info: 'Hstar.Observation.Completion.Additive.not_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.not_re

/-! ## Hstar.Oracle.EffectiveTree -/

/--
info: @Hstar.EffectiveHierarchy.Coanalytic.has_computable_accessibility : ∀ {P : ℕ → Prop},
  Hstar.EffectiveHierarchy.Coanalytic P →
    ∃ e r, Primrec e ∧ Primrec r ∧ ∀ (n : ℕ), P n ↔ Acc (fun i j => e (Nat.pair j i) = true) (r n)
-/
#guard_msgs in
#check @Hstar.EffectiveHierarchy.Coanalytic.has_computable_accessibility
/--
info: 'Hstar.EffectiveHierarchy.Coanalytic.has_computable_accessibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.EffectiveHierarchy.Coanalytic.has_computable_accessibility

/-! ## Hstar.Oracle.EnumRecursion -/

/--
info: @Hstar.Observation.Completion.DataEnum.body_collect : ∀ {d : Hstar.Observation.Completion},
  d.DataEnum →
    ∀ (e : Hstar.Observation.Completion),
      Hstar.Observation.Completion.DataEnum.body d e Hstar.Observation.Completion.DataEnum.collect =
        Hstar.Observation.Completion.DataEnum.scan d e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataEnum.body_collect
/--
info: 'Hstar.Observation.Completion.DataEnum.body_collect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataEnum.body_collect
/--
info: @Hstar.Observation.Completion.DataEnum.seeded : ∀ {d e : Hstar.Observation.Completion},
  d.DataEnum →
    d.app ((Hstar.Observation.Completion.DataEnum.scan d e).app (Hstar.Observation.Completion.embed ⊥)) =
        Hstar.Observation.Completion.embed ⊥ →
      (Hstar.Observation.Completion.DataEnum.scan d e).UniqueFix →
        ∀ (f : Hstar.Observation.Completion), (Hstar.Observation.Completion.DataEnum.body d e f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataEnum.seeded
/--
info: 'Hstar.Observation.Completion.DataEnum.seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataEnum.seeded
/--
info: @Hstar.Observation.Completion.DataEnum.universal : ∀ {d e : Hstar.Observation.Completion},
  d.DataEnum →
    d.app ((Hstar.Observation.Completion.DataEnum.scan d e).app (Hstar.Observation.Completion.embed ⊥)) =
        Hstar.Observation.Completion.embed ⊥ →
      ((Hstar.Observation.Completion.DataEnum.scan d e).UniqueFix ↔
        ∀ (f : Hstar.Observation.Completion), (Hstar.Observation.Completion.DataEnum.body d e f).UniqueFix)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataEnum.universal
/--
info: 'Hstar.Observation.Completion.DataEnum.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataEnum.universal

/-! ## Hstar.Oracle.EnumRecursionTerms -/

/--
info: Hstar.Observation.Completion.DataEnum.body_value : ∀ (d e f : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.DataEnum.bodyTerm).app d).app e).app f =
    Hstar.Observation.Completion.DataEnum.body d e f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataEnum.body_value
/--
info: 'Hstar.Observation.Completion.DataEnum.body_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataEnum.body_value
/--
info: Hstar.Observation.Completion.DataEnum.scan_value : ∀ (d e : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.DataEnum.scanTerm).app d).app e =
    Hstar.Observation.Completion.DataEnum.scan d e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataEnum.scan_value
/--
info: 'Hstar.Observation.Completion.DataEnum.scan_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataEnum.scan_value

/-! ## Hstar.Oracle.EnumeratedProjection -/

/--
info: @Hstar.Observation.Completion.DataPrograms.normalizes : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α),
  Hstar.Observation.Completion.Normalizes A.point A.project
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.normalizes
/--
info: 'Hstar.Observation.Completion.DataPrograms.normalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.normalizes
/--
info: @Hstar.Observation.Completion.DataPrograms.project_mem : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  {M : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M → M A.enum → M A.test → M A.project
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.project_mem
/--
info: 'Hstar.Observation.Completion.DataPrograms.project_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.project_mem

/-! ## Hstar.Oracle.EnumerationBasis -/

/--
info: Hstar.Observation.Completion.Shallow.Enumerated.checked : (Hstar.Observation.Completion.Shallow.Enumerated.language
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))
      Hstar.Observation.Completion.Shallow.ScottFold.program).Closed
  Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Enumerated.checked
/--
info: 'Hstar.Observation.Completion.Shallow.Enumerated.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Enumerated.checked
/--
info: @Hstar.Observation.Completion.Shallow.Enumerated.export_eq : ∀
  {x y : Hstar.Power.Term [Hstar.Power.Base.num] Hstar.Power.Base.num}
  (proof :
    Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Expr.all Hstar.Power.Base.num (Hstar.Power.Expr.eq x y))),
  (Hstar.Observation.Completion.Generation.guard
          (Hstar.Observation.Completion.Generation.orbit
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))).app
      (Hstar.Observation.Completion.Shallow.prog
        (Hstar.Observation.Completion.Shallow.Enumerated.language
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))
          Hstar.Observation.Completion.Shallow.ScottFold.program)
        x) =
    (Hstar.Observation.Completion.Generation.guard
          (Hstar.Observation.Completion.Generation.orbit
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))).app
      (Hstar.Observation.Completion.Shallow.prog
        (Hstar.Observation.Completion.Shallow.Enumerated.language
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))
          Hstar.Observation.Completion.Shallow.ScottFold.program)
        y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Enumerated.export_eq
/--
info: 'Hstar.Observation.Completion.Shallow.Enumerated.export_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Enumerated.export_eq
/--
info: @Hstar.Observation.Completion.Shallow.Enumerated.model : ∀ {z s r : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.Generation.Selectable fun x =>
      ∃ n, Hstar.Observation.Completion.Generation.run z s n = x) →
    Hstar.Observation.Completion.Shallow.Basis.IsFold z s r →
      ∀ {back tag : Hstar.Observation.Completion},
        back.comp s = Hstar.Observation.Completion.Shallow.Basis.concrete.i none →
          tag.app z = Hstar.Observation.Completion.Shallow.Basis.concrete.bot none →
            tag.comp s =
                (Hstar.Observation.Completion.Shallow.Basis.concrete.k none).app
                  (Hstar.Observation.Completion.Shallow.Basis.concrete.top none) →
              (Hstar.Observation.Completion.Shallow.Enumerated.language z s r).Closed
                Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Enumerated.model
/--
info: 'Hstar.Observation.Completion.Shallow.Enumerated.model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Enumerated.model
/--
info: @Hstar.Observation.Completion.Shallow.Enumerated.translation : ∀ {z s r : Hstar.Observation.Completion}
  {V : Hstar.Observation.Completion → Prop} {back tag : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Basis.concrete.FoldRules V
      (Hstar.Observation.Completion.Generation.member (Hstar.Observation.Completion.Generation.orbit z s))
      (Hstar.Observation.Completion.Generation.guard (Hstar.Observation.Completion.Generation.orbit z s)) z s
      (Hstar.Observation.Completion.Generation.orbit z s) r →
    Hstar.Observation.Completion.Shallow.Basis.concrete.FreeData V
        (Hstar.Observation.Completion.Generation.member (Hstar.Observation.Completion.Generation.orbit z s))
        (Hstar.Observation.Completion.Generation.guard (Hstar.Observation.Completion.Generation.orbit z s)) z s
        (Hstar.Observation.Completion.Generation.orbit z s) back tag →
      ∀ {q : Hstar.Power.Pred []} (proof : Hstar.Power.Deriv Hstar.Power.Scope.full q),
        V
          (Hstar.Observation.Completion.Shallow.transPred
            (Hstar.Observation.Completion.Shallow.Enumerated.language z s r) q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Enumerated.translation
/--
info: 'Hstar.Observation.Completion.Shallow.Enumerated.translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Enumerated.translation

/-! ## Hstar.Oracle.EquationReflection -/

/--
info: Hstar.Observation.Completion.Reflection.entails_iff : ∀ (a b f g : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Entails a b f g ↔
    Hstar.Observation.Completion.Reflection.NoRoot (Hstar.Observation.Completion.Reflection.counterexample a b f g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.entails_iff
/--
info: 'Hstar.Observation.Completion.Reflection.entails_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.entails_iff
/--
info: Hstar.Observation.Completion.Reflection.order_iff : ∀ (f g : Hstar.Observation.Completion),
  f ≤ g ↔
    Hstar.Observation.Completion.Reflection.NoRoot
      (Hstar.Observation.Completion.Shallow.Basis.concrete.push (Hstar.Observation.Completion.Reflection.probe f g)
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
          ((Hstar.Observation.Completion.embed TOP).pair (Hstar.Observation.Completion.embed ⊥))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.order_iff
/--
info: 'Hstar.Observation.Completion.Reflection.order_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.order_iff
/--
info: Hstar.Observation.Completion.Reflection.separated_iff : ∀ (x y : Hstar.Observation.Completion),
  (∃ p, p.app x = Hstar.Observation.Completion.embed TOP ∧ p.app y = Hstar.Observation.Completion.embed ⊥) ↔ ¬x ≤ y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.separated_iff
/--
info: 'Hstar.Observation.Completion.Reflection.separated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.separated_iff

/-! ## Hstar.Oracle.ExclusionCollection -/

/--
info: @Hstar.Observation.Completion.Reflection.complementCheck_at : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (p q : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.Reflection.complementCheck (Hstar.Observation.Completion.Generation.orbit z s)
              p).Accepts
          q ↔
        ∀ (x : Hstar.Observation.Completion),
          Hstar.Observation.Completion.Reflection.Data z s x →
            (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ p.app x ≠ Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.complementCheck_at
/--
info: 'Hstar.Observation.Completion.Reflection.complementCheck_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.complementCheck_at
/--
info: @Hstar.Observation.Completion.Reflection.reflects_tables : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
              Hstar.Observation.Completion.Reflection.RelativeTables M z s k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.reflects_tables
/--
info: 'Hstar.Observation.Completion.Reflection.reflects_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.reflects_tables

/-! ## Hstar.Oracle.ExplicitMath -/

/--
info: Hstar.Observation.Completion.brouwerIG_verdicts : Hstar.Observation.Completion.brouwerIG.app
      (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num 2)) =
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ∧
  Hstar.Observation.Completion.brouwerIG.app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num 4)) =
    Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.brouwerIG_verdicts
/--
info: 'Hstar.Observation.Completion.brouwerIG_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.brouwerIG_verdicts
/--
info: @Hstar.Observation.Completion.classifies_djoinOn : ∀ {α β : Type} {T₁ : Hstar.TestingLogic.Testable α}
  {T₂ : Hstar.TestingLogic.Testable β} {P : α → Prop} {Q : α → β → Prop} {d e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T₁ P d →
    (∀ (a : α),
        P a →
          Hstar.Observation.Completion.Classifies T₂ (Q a) (e.app (Hstar.Observation.Completion.embed (T₁.encode a)))) →
      Hstar.Observation.Completion.Classifies (T₁.prod T₂) (fun p => P p.1 ∧ Q p.1 p.2)
        (Hstar.Observation.Completion.djoinOn T₁ T₂ d e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_djoinOn
/--
info: 'Hstar.Observation.Completion.classifies_djoinOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_djoinOn
/--
info: @Hstar.Observation.Completion.classifies_djoin_ig : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {P : α → Prop} {Q : α → β → Prop} {R : α → β → β → Prop} {d : Hstar.Observation.Completion}
  {E trans : α → Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T₁.toTestable P d →
    (∀ (a : α), P a → Hstar.Observation.Completion.Classifies T₂.toTestable (Q a) (E a)) →
      (∀ (a : α), P a → Hstar.Observation.Completion.RepresentsTrans T₂.toTestable (R a) (trans a)) →
        Hstar.Observation.Completion.Classifies (T₁.prod T₂).toTestable
          (fun p => P p.1 ∧ Hstar.Observation.Completion.AccIn (Q p.1) (R p.1) p.2)
          (Hstar.Observation.Completion.djoinOn T₁.toTestable T₂.toTestable d
            (Hstar.Observation.Completion.familyOf T₁ fun a => Hstar.Observation.Completion.igClass T₂ (E a) (trans a)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_djoin_ig
/--
info: 'Hstar.Observation.Completion.classifies_djoin_ig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_djoin_ig
/--
info: @Hstar.Observation.Completion.classifies_igClass : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P : α → Prop} {R : α → α → Prop} {d trans : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R trans →
      Hstar.Observation.Completion.Classifies T.toTestable (Hstar.Observation.Completion.AccIn P R)
        (Hstar.Observation.Completion.igClass T d trans)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_igClass
/--
info: 'Hstar.Observation.Completion.classifies_igClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_igClass
/--
info: @Hstar.Observation.Completion.classifies_igClass_iter : ∀ {α : Type}
  {T : Hstar.Observation.Completion.DiscreteTestable α} {P : α → Prop} {R₁ R₂ : α → α → Prop}
  {d trans₁ trans₂ : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R₁ trans₁ →
      Hstar.Observation.Completion.RepresentsTrans T.toTestable R₂ trans₂ →
        Hstar.Observation.Completion.Classifies T.toTestable
          (Hstar.Observation.Completion.AccIn (Hstar.Observation.Completion.AccIn P R₁) R₂)
          (Hstar.Observation.Completion.igClass T (Hstar.Observation.Completion.igClass T d trans₁) trans₂)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_igClass_iter
/--
info: 'Hstar.Observation.Completion.classifies_igClass_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_igClass_iter
/--
info: @Hstar.Observation.Completion.classifies_ig_of_djoin_ig : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {P : α → Prop} {Q : α → β → Prop} {R : α → β → β → Prop} {Srel : α × β → α × β → Prop}
  {d transOuter : Hstar.Observation.Completion} {E trans : α → Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T₁.toTestable P d →
    (∀ (a : α), P a → Hstar.Observation.Completion.Classifies T₂.toTestable (Q a) (E a)) →
      (∀ (a : α), P a → Hstar.Observation.Completion.RepresentsTrans T₂.toTestable (R a) (trans a)) →
        Hstar.Observation.Completion.RepresentsTrans (T₁.prod T₂).toTestable Srel transOuter →
          Hstar.Observation.Completion.Classifies (T₁.prod T₂).toTestable
            (Hstar.Observation.Completion.AccIn
              (fun p => P p.1 ∧ Hstar.Observation.Completion.AccIn (Q p.1) (R p.1) p.2) Srel)
            (Hstar.Observation.Completion.igClass (T₁.prod T₂)
              (Hstar.Observation.Completion.djoinOn T₁.toTestable T₂.toTestable d
                (Hstar.Observation.Completion.familyOf T₁ fun a =>
                  Hstar.Observation.Completion.igClass T₂ (E a) (trans a)))
              transOuter)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_ig_of_djoin_ig
/--
info: 'Hstar.Observation.Completion.classifies_ig_of_djoin_ig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_ig_of_djoin_ig
/--
info: @Hstar.Observation.Completion.igClass_fix_unique : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P : α → Prop} {R : α → α → Prop} {d trans rel s a : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R trans →
      Hstar.Observation.Completion.RepresentsRel T.toTestable R rel →
        (Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans)).app a =
            (Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans)).app
              ((Hstar.Observation.Completion.Restricted.op
                    (Hstar.Observation.Completion.filterRel T.toTestable (d.relIn rel)) s).app
                ((Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans)).app
                  a)) →
          (Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans)).app a =
            Hstar.Observation.Completion.Restricted.fix
              (Hstar.Observation.Completion.filterRel T.toTestable (d.relIn rel))
              ((Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans)).app s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igClass_fix_unique
/--
info: 'Hstar.Observation.Completion.igClass_fix_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igClass_fix_unique
/--
info: @Hstar.Observation.Completion.igClass_induct : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P Q : α → Prop} {R : α → α → Prop} {d trans c : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R trans →
      Hstar.Observation.Completion.Classifies T.toTestable Q c →
        (∀ (x : α), P x → (∀ (y : α), P y → R y x → Q y) → Q x) →
          Hstar.Observation.Completion.igClass T d trans ≤ c ∧
            Hstar.Observation.Completion.guardOp T.cast (Hstar.Observation.Completion.igClass T d trans) ≤
              Hstar.Observation.Completion.guardOp T.cast c
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igClass_induct
/--
info: 'Hstar.Observation.Completion.igClass_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igClass_induct

/-! ## Hstar.Oracle.ExtensionalCodes -/

/--
info: Hstar.Quoting.CODE_QUOTE : ∀ (x : Hstar.Observation.Behavior),
  Hstar.Quoting.CODE.app (Hstar.Quoting.QUOTE x) = Hstar.Quoting.QUOTE x
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_QUOTE
/--
info: 'Hstar.Quoting.CODE_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_QUOTE
/--
info: @Hstar.Quoting.CODE_QUOTE_pair : ∀ {x y : Hstar.Observation.Behavior},
  x ≠ y → Hstar.Quoting.CODE.app (Hstar.Quoting.QUOTE x ⊔ Hstar.Quoting.QUOTE y) = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_QUOTE_pair
/--
info: 'Hstar.Quoting.CODE_QUOTE_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_QUOTE_pair
/--
info: Hstar.Quoting.EVAL_QUOTE : ∀ (x : Hstar.Observation.Behavior), Hstar.Quoting.EVAL.app (Hstar.Quoting.QUOTE x) = x
-/
#guard_msgs in
#check @Hstar.Quoting.EVAL_QUOTE
/--
info: 'Hstar.Quoting.EVAL_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.EVAL_QUOTE
/--
info: Hstar.Quoting.EVAL_top : Hstar.Quoting.EVAL.app TOP = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.EVAL_top
/--
info: 'Hstar.Quoting.EVAL_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.EVAL_top
/--
info: Hstar.Quoting.QAPP_top_left : ∀ (b : Hstar.Observation.Behavior), (Hstar.Quoting.QAPP.app TOP).app b = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.QAPP_top_left
/--
info: 'Hstar.Quoting.QAPP_top_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QAPP_top_left
/--
info: Hstar.Quoting.QQUOTE_top : Hstar.Quoting.QQUOTE.app TOP = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.QQUOTE_top
/--
info: 'Hstar.Quoting.QQUOTE_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QQUOTE_top
/--
info: Hstar.Quoting.QUOTE_injective : Function.Injective Hstar.Quoting.QUOTE
-/
#guard_msgs in
#check @Hstar.Quoting.QUOTE_injective
/--
info: 'Hstar.Quoting.QUOTE_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QUOTE_injective
/--
info: Hstar.Quoting.QUOTE_le_QUOTE_iff : ∀ (x y : Hstar.Observation.Behavior),
  Hstar.Quoting.QUOTE x ≤ Hstar.Quoting.QUOTE y ↔ x = y
-/
#guard_msgs in
#check @Hstar.Quoting.QUOTE_le_QUOTE_iff
/--
info: 'Hstar.Quoting.QUOTE_le_QUOTE_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QUOTE_le_QUOTE_iff
/--
info: Hstar.Quoting.eqC_QUOTE : ∀ (x y : Hstar.Observation.Behavior),
  (Hstar.PlotkinFlat.eqC.app (Hstar.Quoting.QUOTE x)).app (Hstar.Quoting.QUOTE y) =
    if x = y then Hstar.Plotkin.idB else ⊥
-/
#guard_msgs in
#check @Hstar.Quoting.eqC_QUOTE
/--
info: 'Hstar.Quoting.eqC_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.eqC_QUOTE
/--
info: Hstar.Quoting.not_CODE1_idem : ¬∀ (x : Hstar.Observation.Behavior),
    Hstar.Quoting.CODE1.app (Hstar.Quoting.CODE1.app x) = Hstar.Quoting.CODE1.app x
-/
#guard_msgs in
#check @Hstar.Quoting.not_CODE1_idem
/--
info: 'Hstar.Quoting.not_CODE1_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.not_CODE1_idem
/--
info: Hstar.Quoting.not_QUOTE_le_bot : ∀ (x : Hstar.Observation.Behavior), ¬Hstar.Quoting.QUOTE x ≤ ⊥
-/
#guard_msgs in
#check @Hstar.Quoting.not_QUOTE_le_bot
/--
info: 'Hstar.Quoting.not_QUOTE_le_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.not_QUOTE_le_bot
/--
info: Hstar.Quoting.not_monotone_QUOTE : ¬Monotone Hstar.Quoting.QUOTE
-/
#guard_msgs in
#check @Hstar.Quoting.not_monotone_QUOTE
/--
info: 'Hstar.Quoting.not_monotone_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.not_monotone_QUOTE
/--
info: Hstar.Quoting.not_top_le_QUOTE : ∀ (x : Hstar.Observation.Behavior), ¬TOP ≤ Hstar.Quoting.QUOTE x
-/
#guard_msgs in
#check @Hstar.Quoting.not_top_le_QUOTE
/--
info: 'Hstar.Quoting.not_top_le_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.not_top_le_QUOTE
/--
info: Hstar.Quoting.quote_le_quote_iff : ∀ (a b : Hstar.Term), Hstar.PlotkinFlat.quote a ≤ Hstar.PlotkinFlat.quote b ↔ a = b
-/
#guard_msgs in
#check @Hstar.Quoting.quote_le_quote_iff
/--
info: 'Hstar.Quoting.quote_le_quote_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.quote_le_quote_iff

/-! ## Hstar.Oracle.FiniteAdequacy -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.context_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (Γ : Hstar.Power.Ctx)
  (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Sequent.context
        (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)
      e ↔
    Hstar.Observation.Completion.Reflection.Fits (Hstar.Observation.Completion.DataTerms.value a.z)
      (Hstar.Observation.Completion.DataTerms.value a.s) Γ e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.context_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.context_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.context_at
/--
info: @Hstar.Observation.Completion.Reflection.Finite.exact_output : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {Γ : Hstar.Power.Ctx}
  (p : Hstar.Power.Pred Γ) {e : Hstar.Observation.Completion} {ρ : Hstar.Power.Env Γ},
  (Hstar.Observation.Completion.Shallow.Splits.Matches (Hstar.Observation.Completion.DataTerms.value a.z)
      (Hstar.Observation.Completion.DataTerms.value a.s) (Hstar.Observation.Completion.DataTerms.value a.k) e fun {s} =>
      ρ) →
    (Hstar.Observation.Completion.Reflection.Finite.Sat h
        ((Hstar.Observation.Completion.Reflection.Sequent.language
              (Hstar.Observation.Completion.Reflection.Finite.guardCell a)).translate
          p)
        e ↔
      Hstar.Power.eval (fun {s} => ρ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.exact_output
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.exact_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.exact_output
/--
info: @Hstar.Observation.Completion.Reflection.Finite.translated : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) {Γ : Hstar.Power.Ctx}
  (p : Hstar.Power.Pred Γ) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      ((Hstar.Observation.Completion.Reflection.Sequent.language
            (Hstar.Observation.Completion.Reflection.Finite.guardCell a)).translate
        p)
      e ↔
    (Hstar.Observation.Completion.Reflection.lower (Hstar.Observation.Completion.DataTerms.value a.z)
          (Hstar.Observation.Completion.DataTerms.value a.s) (Hstar.Observation.Completion.DataTerms.value a.k)
          p).Accepts
      e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.translated
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.translated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.translated

/-! ## Hstar.Oracle.FiniteAlphabet -/

/--
info: Hstar.Observation.Completion.Reflection.Finite.unc_at : ∀ (p x y : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.Reflection.Finite.unc).app p).app x).app
      y =
    p.app (y.pair x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.unc_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.unc_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.unc_at
/--
info: Hstar.Observation.Completion.Reflection.Finite.value_choose : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.DataTerms.value a.choose =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
      (Hstar.Observation.Completion.Generation.guard
        (Hstar.Observation.Completion.Generation.orbit (Hstar.Observation.Completion.DataTerms.value a.z)
          (Hstar.Observation.Completion.DataTerms.value a.s)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.value_choose
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.value_choose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.value_choose
/--
info: Hstar.Observation.Completion.Reflection.Finite.value_prev : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.DataTerms.value a.prev =
    Hstar.Observation.Completion.Reflection.Small.previous (Hstar.Observation.Completion.DataTerms.value a.k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.value_prev
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.value_prev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.value_prev

/-! ## Hstar.Oracle.FiniteConversion -/

/--
info: @Hstar.Observation.Completion.Reflection.Formal.Converts.sound : ∀ {x y : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Formal.Converts x y →
    Hstar.Observation.Completion.DataTerms.value x = Hstar.Observation.Completion.DataTerms.value y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.Converts.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.Converts.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.Converts.sound
/--
info: Hstar.Observation.Completion.Reflection.Formal.code_eq : ∀ (x y : Hstar.Term),
  Hstar.Observation.Completion.Reflection.Formal.code x = Hstar.Observation.Completion.Reflection.Formal.code y ↔
    Hstar.Observation.Completion.Reflection.Formal.Converts x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.code_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.code_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.code_eq
/--
info: Hstar.Observation.Completion.Reflection.Formal.iterates : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program),
  Hstar.Observation.Completion.Reflection.Iterates (Hstar.Observation.Completion.Reflection.Formal.basis z s k)
    (Hstar.Observation.Completion.Reflection.Formal.fold k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.iterates
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.iterates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.iterates

/-! ## Hstar.Oracle.FiniteEquations -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.Converts.sound : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} {x y : Hstar.Term},
  a.Valid →
    Hstar.Observation.Completion.Reflection.Finite.Converts a x y →
      Hstar.Observation.Completion.DataTerms.value x = Hstar.Observation.Completion.DataTerms.value y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.Converts.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.Converts.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.Converts.sound

/-! ## Hstar.Oracle.FiniteMeaning -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.direct_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (p : Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a))
  (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Finite.someDirect a p)
      e ↔
    ∃ x, Hstar.Observation.Completion.Reflection.Finite.Sat h p (x.pair e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.direct_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.direct_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.direct_at
/--
info: @Hstar.Observation.Completion.Reflection.Finite.guardAt_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (s : Hstar.Observation.Completion.Reflection.Finite.GuardStyle) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Finite.guardAt a s) e ↔
    Hstar.Observation.Completion.Reflection.Data (Hstar.Observation.Completion.DataTerms.value a.z)
      (Hstar.Observation.Completion.DataTerms.value a.s) e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.guardAt_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.guardAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.guardAt_iff
/--
info: @Hstar.Observation.Completion.Reflection.Finite.guard_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Finite.guardCell a) e ↔
    Hstar.Observation.Completion.Reflection.Data (Hstar.Observation.Completion.DataTerms.value a.z)
      (Hstar.Observation.Completion.DataTerms.value a.s) e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.guard_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.guard_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.guard_at
/--
info: @Hstar.Observation.Completion.Reflection.Finite.meet_at : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid)
  (p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a))
  (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h (p.meet q) e ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h p e ∧ Hstar.Observation.Completion.Reflection.Finite.Sat h q e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.meet_at
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.meet_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.meet_at

/-! ## Hstar.Oracle.FiniteProjection -/

/--
info: @Hstar.Observation.Completion.StreamOrder.finite_iff : ∀ {s : ℕ → Bool} {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Names Hstar.Observation.Completion.StreamOrder.bit s x →
    (s ∈ Hstar.Observation.Completion.StreamOrder.recurringᶜ ↔
      ∃ y,
        Hstar.Observation.Completion.StreamOrder.finiteLeft.app (x.pair y) =
          Hstar.Observation.Completion.StreamOrder.finiteRight.app (x.pair y))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.finite_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.finite_iff
/--
info: Hstar.Observation.Completion.StreamOrder.finite_programs : (∃ t,
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) = Hstar.Observation.Completion.StreamOrder.finiteLeft) ∧
  ∃ t,
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) = Hstar.Observation.Completion.StreamOrder.finiteRight
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.finite_programs
/--
info: 'Hstar.Observation.Completion.StreamOrder.finite_programs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.finite_programs
/--
info: Hstar.Observation.Completion.StreamOrder.projection_strict : Hstar.Observation.Completion.StreamOrder.Solvable
    Hstar.Observation.Completion.StreamOrder.bit Hstar.Observation.Completion.StreamOrder.recurringᶜ ∧
  ¬Hstar.Observation.Completion.StreamOrder.Expresses Hstar.Observation.Completion.StreamOrder.bit
      Hstar.Observation.Completion.StreamOrder.recurringᶜ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.projection_strict
/--
info: 'Hstar.Observation.Completion.StreamOrder.projection_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.projection_strict
/--
info: @Hstar.Observation.Completion.StreamOrder.recurring_iff : ∀ {s : ℕ → Bool} {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Names Hstar.Observation.Completion.StreamOrder.bit s x →
    (s ∈ Hstar.Observation.Completion.StreamOrder.recurring ↔
      Hstar.Observation.Completion.StreamOrder.allTails.app x ≤
        Hstar.Observation.Completion.StreamOrder.positiveTails.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.recurring_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.recurring_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.recurring_iff

/-! ## Hstar.Oracle.FiniteRange -/

/--
info: Hstar.Observation.Completion.bool_fixed_iff : ∀ (X : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.boolCast).app X = X ↔
    ∃ x,
      X = Hstar.Observation.Completion.embed x ∧
        (x = ⊥ ∨ x = Hstar.Algebra.denote Hstar.Term.k ∨ x = Hstar.Observation.Behavior.falseSelector ∨ x = TOP)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.bool_fixed_iff
/--
info: 'Hstar.Observation.Completion.bool_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.bool_fixed_iff
/--
info: Hstar.Observation.Completion.semi_fixed_iff : ∀ (X : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi).app X = X ↔
    ∃ x, X = Hstar.Observation.Completion.embed x ∧ Hstar.TestingLogic.IsSemi x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.semi_fixed_iff
/--
info: 'Hstar.Observation.Completion.semi_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.semi_fixed_iff

/-! ## Hstar.Oracle.FiniteReflection -/

/--
info: Hstar.Observation.Completion.Reflection.finitePrograms : Hstar.Observation.Completion.Reflection.ClosedPrograms
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.finitePrograms
/--
info: 'Hstar.Observation.Completion.Reflection.finitePrograms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.finitePrograms
/--
info: @Hstar.Observation.Completion.Reflection.finite_lower : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm z →
    Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm s →
      Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm k →
        ∀ {Δ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Δ),
          Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm
            (Hstar.Observation.Completion.Reflection.lower z s k p).body
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.finite_lower
/--
info: 'Hstar.Observation.Completion.Reflection.finite_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.finite_lower
/--
info: @Hstar.Observation.Completion.Reflection.finite_translation : ∀ {z s k : Hstar.Observation.Completion}
  {Γ : Hstar.Power.Ctx},
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm z →
    Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm s →
      Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm k →
        Hstar.Observation.Completion.Shallow.Splits z s k →
          ∀ (p : Hstar.Power.Pred Γ),
            ∃ t,
              ∀ (e : Hstar.Observation.Completion) (ρ : Hstar.Power.Env Γ),
                (Hstar.Observation.Completion.Shallow.Splits.Matches z s k e fun {s} => ρ) →
                  (Hstar.Observation.Completion.Reflection.Holds
                      (Hstar.Observation.Completion.Reflection.lower z s k p).rank
                      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote t)).app e) ↔
                    Hstar.Power.eval (fun {s} => ρ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.finite_translation
/--
info: 'Hstar.Observation.Completion.Reflection.finite_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.finite_translation

/-! ## Hstar.Oracle.FiniteSemantics -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.consistent : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ¬Hstar.Observation.Completion.Reflection.Finite.Proves a
        (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
          (Hstar.Observation.Completion.Reflection.Finite.Program a))
        (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
          (Hstar.Observation.Completion.Reflection.Finite.Program a))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.consistent
/--
info: @Hstar.Observation.Completion.Reflection.Finite.sound : ∀ {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  (h : a.Valid)
  {p q :
    Hstar.Observation.Completion.Reflection.Sequent.Cell (Hstar.Observation.Completion.Reflection.Finite.Program a)},
  Hstar.Observation.Completion.Reflection.Finite.Proves a p q →
    Hstar.Observation.Completion.Reflection.Finite.Implies h p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.sound

/-! ## Hstar.Oracle.FiniteSequent -/

/--
info: Hstar.Observation.Completion.Reflection.Finite.code_eq : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (x y : Hstar.Term),
  Hstar.Observation.Completion.Reflection.Finite.code a x = Hstar.Observation.Completion.Reflection.Finite.code a y ↔
    Hstar.Observation.Completion.Reflection.Finite.Converts a x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.code_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.code_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.code_eq
/--
info: Hstar.Observation.Completion.Reflection.Finite.full : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Finite.Proves a
    (Hstar.Observation.Completion.Reflection.Sequent.context
      (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)
    ((Hstar.Observation.Completion.Reflection.Sequent.language
          (Hstar.Observation.Completion.Reflection.Finite.guardCell a)).translate
      p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.full
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.full
/--
info: Hstar.Observation.Completion.Reflection.Finite.guard_rank : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  (Hstar.Observation.Completion.Reflection.Finite.guardAt a
          Hstar.Observation.Completion.Reflection.Finite.GuardStyle.fold).rank =
      0 ∧
    (Hstar.Observation.Completion.Reflection.Finite.guardAt a
            Hstar.Observation.Completion.Reflection.Finite.GuardStyle.fixed).rank =
        0 ∧
      (Hstar.Observation.Completion.Reflection.Finite.guardAt a
              Hstar.Observation.Completion.Reflection.Finite.GuardStyle.witness).rank =
          4 ∧
        (Hstar.Observation.Completion.Reflection.Finite.guardAt a
              Hstar.Observation.Completion.Reflection.Finite.GuardStyle.direct).rank =
          2
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.guard_rank
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.guard_rank' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.guard_rank

/-! ## Hstar.Oracle.FiniteSpine -/

/--
info: Hstar.Observation.Completion.Reflection.Finite.constant_failure : ∀ (z dec : Hstar.Term),
  have t := { z := z, s := Hstar.Term.k.app z, k := dec };
  Hstar.Observation.Completion.Reflection.Finite.Proves t
    (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
      (Hstar.Observation.Completion.Reflection.Finite.Program t))
    (Hstar.Observation.Completion.Reflection.Sequent.absurdQ (Hstar.Observation.Completion.Reflection.Finite.Program t))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.constant_failure
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.constant_failure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.constant_failure
/--
info: @Hstar.Observation.Completion.Reflection.Finite.finite_translation : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      ∃ t,
        Hstar.Observation.Completion.Reflection.Finite.Proves a
            (Hstar.Observation.Completion.Reflection.Sequent.context
              (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)
            { rank := (Hstar.Observation.Completion.Reflection.Finite.output a p).rank,
              body := Hstar.Observation.Completion.Reflection.Finite.code a t } ∧
          ∀ (e : Hstar.Observation.Completion) (ρ : Hstar.Power.Env Γ),
            Hstar.Observation.Completion.Shallow.Splits.Matches (Hstar.Observation.Completion.DataTerms.value a.z)
                (Hstar.Observation.Completion.DataTerms.value a.s) (Hstar.Observation.Completion.DataTerms.value a.k) e
                ρ →
              (Hstar.Observation.Completion.Reflection.Holds
                  (Hstar.Observation.Completion.Reflection.Finite.output a p).rank
                  ((Hstar.Observation.Completion.DataTerms.value t).app e) ↔
                Hstar.Power.eval (fun {s} => ρ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.finite_translation
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.finite_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.finite_translation
/--
info: Hstar.Observation.Completion.Reflection.Finite.spine_consistent : ∀ (x l : Hstar.Term),
  have t := Hstar.Observation.Completion.Reflection.Finite.spine x l;
  ¬Hstar.Observation.Completion.Reflection.Finite.Proves t
      (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
        (Hstar.Observation.Completion.Reflection.Finite.Program t))
      (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
        (Hstar.Observation.Completion.Reflection.Finite.Program t))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.spine_consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.spine_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.spine_consistent

/-! ## Hstar.Oracle.FirstOrder -/

/--
info: @Hstar.GuardedExport.Formula.compile_spec : ∀ {a : Hstar.GuardedExport.Ty} (p : Hstar.GuardedExport.Formula a)
  (x : a.Value),
  Hstar.QLess.sem Hstar.QLess.qlessTable (p.compile.app (Hstar.PartrecCompiler.numTerm (Encodable.encode x))) =
    Hstar.QLess.verdict (p.holds x)
-/
#guard_msgs in
#check @Hstar.GuardedExport.Formula.compile_spec
/--
info: 'Hstar.GuardedExport.Formula.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.Formula.compile_spec
/--
info: @Hstar.GuardedExport.Formula.forall_agrees : ∀ {a : Hstar.GuardedExport.Ty}
  (e : Hstar.GuardedExport.Expr a Hstar.GuardedExport.Ty.bool),
  Hstar.QLess.sem Hstar.QLess.qlessTable
      (Hstar.GuardedExport.Formula.all a
          (Hstar.GuardedExport.Formula.atom
            (e.comp (Hstar.GuardedExport.Expr.second Hstar.GuardedExport.Ty.unit a)))).sentence =
    Hstar.Subtesting.meaning (Hstar.GuardedExport.forallOracle e)
-/
#guard_msgs in
#check @Hstar.GuardedExport.Formula.forall_agrees
/--
info: 'Hstar.GuardedExport.Formula.forall_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.Formula.forall_agrees

/-! ## Hstar.Oracle.FixedPointTest -/

/--
info: Hstar.Observation.Completion.eval_Y_inductive : Hstar.Observation.Completion.inductiveSup Set.univ
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint).box) =
  Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.eval_Y_inductive
/--
info: 'Hstar.Observation.Completion.eval_Y_inductive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.eval_Y_inductive
/--
info: Hstar.Observation.Completion.evaluation_dichotomy : ∀ (c : Hstar.Observation.Completion),
  have w :=
    Hstar.Observation.Completion.inductiveSup Set.univ
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.box)).app c);
  w = Hstar.Observation.Completion.embed TOP ∨ w = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.evaluation_dichotomy
/--
info: 'Hstar.Observation.Completion.evaluation_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.evaluation_dichotomy
/--
info: Hstar.Observation.Completion.yReject_eq_zeroFiber : Hstar.Observation.Completion.embed
    Hstar.Observation.Behavior.yReject =
  Hstar.Observation.Completion.zeroFiber Set.univ
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint).box)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.yReject_eq_zeroFiber
/--
info: 'Hstar.Observation.Completion.yReject_eq_zeroFiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.yReject_eq_zeroFiber

/-! ## Hstar.Oracle.FoldBasis -/

/--
info: @Hstar.Observation.Completion.Shallow.Basis.FoldRules.closed : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop} {e r back tag : U},
  b.FoldRules V (b.isNum b.i) b.natGuard b.zero b.inr e r →
    b.FreeData V (b.isNum b.i) b.natGuard b.zero b.inr e back tag → (b.byFolds r).Closed V
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.FoldRules.closed
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.FoldRules.closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.FoldRules.closed
/--
info: @Hstar.Observation.Completion.Shallow.Basis.FoldRules.export_eq : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop} {e r back tag : U},
  b.FoldRules V (b.isNum b.i) b.natGuard b.zero b.inr e r →
    b.FreeData V (b.isNum b.i) b.natGuard b.zero b.inr e back tag →
      ∀ {x y : Hstar.Power.Term [Hstar.Power.Base.num] Hstar.Power.Base.num}
        (proof :
          Hstar.Power.Deriv Hstar.Power.Scope.full
            (Hstar.Power.Expr.all Hstar.Power.Base.num (Hstar.Power.Expr.eq x y))),
        b.le (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog (b.byFolds r) x))
            (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog (b.byFolds r) y)) ∧
          b.le (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog (b.byFolds r) y))
            (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog (b.byFolds r) x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.FoldRules.export_eq
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.FoldRules.export_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.FoldRules.export_eq
/--
info: @Hstar.Observation.Completion.Shallow.Basis.FoldRules.translation : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop} {e r back tag : U},
  b.FoldRules V (b.isNum b.i) b.natGuard b.zero b.inr e r →
    b.FreeData V (b.isNum b.i) b.natGuard b.zero b.inr e back tag →
      ∀ {q : Hstar.Power.Pred []} (proof : Hstar.Power.Deriv Hstar.Power.Scope.full q),
        V (Hstar.Observation.Completion.Shallow.transPred (b.byFolds r) q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.FoldRules.translation
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.FoldRules.translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.FoldRules.translation

/-! ## Hstar.Oracle.FoldModel -/

/--
info: @Hstar.Observation.Completion.Shallow.Basis.FoldRules.sound : ∀ {D : Hstar.Observation.Completion → Prop}
  {d g z s r : Hstar.Observation.Completion},
  (∀ (x : Hstar.Observation.Completion), Hstar.Observation.Completion.Shallow.Basis.Decodes (d.app x) (D x)) →
    Hstar.Observation.Completion.Guards D g →
      Hstar.Observation.Completion.Isolated D →
        D z →
          (∀ (x : Hstar.Observation.Completion), D x → D (s.app x)) →
            Hstar.Observation.Completion.Shallow.Basis.IsFold z s r →
              Hstar.Observation.Completion.Shallow.Basis.concrete.FoldRules
                Hstar.Observation.Completion.Shallow.Basis.Valid d g z s
                (Hstar.Observation.Completion.Generation.orbit z s) r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.FoldRules.sound
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.FoldRules.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.FoldRules.sound

/-! ## Hstar.Oracle.ForallExists -/

/--
info: @Hstar.GuardedExport.forallExists_agrees : ∀ {a b : Hstar.GuardedExport.Ty}
  (e : Hstar.GuardedExport.Expr (a.prod b) Hstar.GuardedExport.Ty.bool),
  Hstar.QLess.sem Hstar.QLess.qlessTable (Hstar.GuardedExport.forallExistsFormula e).sentence =
    Hstar.Subtesting.meaning (Hstar.GuardedExport.forallExistsOracle e)
-/
#guard_msgs in
#check @Hstar.GuardedExport.forallExists_agrees
/--
info: 'Hstar.GuardedExport.forallExists_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.forallExists_agrees

/-! ## Hstar.Oracle.FormalAction -/

/--
info: Hstar.Observation.Completion.Reflection.Formal.exact_output : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program) {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Γ),
  Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k
      ((Hstar.Observation.Completion.Reflection.Formal.language z s k).translate p) =
    Hstar.Observation.Completion.Reflection.lower (Hstar.Observation.Completion.Reflection.Formal.run z)
      (Hstar.Observation.Completion.Reflection.Formal.run s) (Hstar.Observation.Completion.Reflection.Formal.run k) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.exact_output
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.exact_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.exact_output

/-! ## Hstar.Oracle.FormalInstances -/

/--
info: Hstar.Observation.Completion.Reflection.Formal.arithmetic_translation : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.arithmetic p),
  Nonempty
      (Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.Formal.language z s k)
        (Hstar.Observation.Completion.Reflection.Formal.fold k)
        (Hstar.Observation.Completion.Reflection.ByTable (Hstar.Observation.Completion.Reflection.Formal.language z s k)
          (Hstar.Observation.Completion.Reflection.Formal.fold k))
        Γ ((Hstar.Observation.Completion.Reflection.Formal.language z s k).translate p)) ∧
    Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k
        ((Hstar.Observation.Completion.Reflection.Formal.language z s k).translate p) =
      Hstar.Observation.Completion.Reflection.lower (Hstar.Observation.Completion.Reflection.Formal.run z)
        (Hstar.Observation.Completion.Reflection.Formal.run s) (Hstar.Observation.Completion.Reflection.Formal.run k) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.arithmetic_translation
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.arithmetic_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.arithmetic_translation
/--
info: Hstar.Observation.Completion.Reflection.Formal.constant_failure : ∀
  (z k : Hstar.Observation.Completion.Reflection.Formal.Program),
  have d :=
    Hstar.Observation.Completion.Reflection.Formal.language z
      (Hstar.Observation.Completion.Reflection.Formal.ap
        (Hstar.Observation.Completion.Reflection.Formal.code Hstar.Term.k) z)
      k;
  Nonempty
    (Hstar.Observation.Completion.Reflection.Proof d (Hstar.Observation.Completion.Reflection.Formal.fold k)
      Hstar.Observation.Completion.Reflection.Unrestricted [] d.absurd)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.constant_failure
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.constant_failure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.constant_failure
/--
info: Hstar.Observation.Completion.Reflection.Formal.eval_finite : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program)
  (p : Hstar.Observation.Completion.Reflection.Formal.Layout),
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm
    (Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k p).body
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.eval_finite
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.eval_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.eval_finite
/--
info: Hstar.Observation.Completion.Reflection.Formal.full_translation : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Nonempty
      (Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.Formal.language z s k)
        (Hstar.Observation.Completion.Reflection.Formal.fold k) Hstar.Observation.Completion.Reflection.Unrestricted Γ
        ((Hstar.Observation.Completion.Reflection.Formal.language z s k).translate p)) ∧
    Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k
        ((Hstar.Observation.Completion.Reflection.Formal.language z s k).translate p) =
      Hstar.Observation.Completion.Reflection.lower (Hstar.Observation.Completion.Reflection.Formal.run z)
        (Hstar.Observation.Completion.Reflection.Formal.run s) (Hstar.Observation.Completion.Reflection.Formal.run k) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.full_translation
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.full_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.full_translation
/--
info: Hstar.Observation.Completion.Reflection.Formal.tree_consistent : ∀ (a l : Hstar.Term),
  IsEmpty
    (Hstar.Observation.Completion.Reflection.Proof
      (Hstar.Observation.Completion.Reflection.Formal.language
        (Hstar.Observation.Completion.Reflection.Formal.treeSeed a)
        (Hstar.Observation.Completion.Reflection.Formal.treeStep l)
        Hstar.Observation.Completion.Reflection.Formal.decoder)
      (Hstar.Observation.Completion.Reflection.Formal.fold Hstar.Observation.Completion.Reflection.Formal.decoder)
      Hstar.Observation.Completion.Reflection.Unrestricted []
      (Hstar.Observation.Completion.Reflection.Formal.language
          (Hstar.Observation.Completion.Reflection.Formal.treeSeed a)
          (Hstar.Observation.Completion.Reflection.Formal.treeStep l)
          Hstar.Observation.Completion.Reflection.Formal.decoder).absurd)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.tree_consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.tree_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.tree_consistent

/-! ## Hstar.Oracle.FormalProof -/

/--
info: @Hstar.Observation.Completion.Reflection.Formal.sound : ∀
  {z s k : Hstar.Observation.Completion.Reflection.Formal.Program} {Γ : Hstar.Power.Ctx}
  {p : Hstar.Observation.Completion.Reflection.Formal.Layout},
  Hstar.Observation.Completion.Shallow.Splits (Hstar.Observation.Completion.Reflection.Formal.run z)
      (Hstar.Observation.Completion.Reflection.Formal.run s) (Hstar.Observation.Completion.Reflection.Formal.run k) →
    ∀
      (d :
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.Formal.language z s k)
          (Hstar.Observation.Completion.Reflection.Formal.fold k) Hstar.Observation.Completion.Reflection.Unrestricted Γ
          p)
      {e : Hstar.Observation.Completion},
      Hstar.Observation.Completion.Reflection.Fits (Hstar.Observation.Completion.Reflection.Formal.run z)
          (Hstar.Observation.Completion.Reflection.Formal.run s) Γ e →
        (Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k p).Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.sound

/-! ## Hstar.Oracle.FormalQuery -/

/--
info: Hstar.Observation.Completion.Reflection.Formal.Layout.eval_pull : ∀
  (z s k : Hstar.Observation.Completion.Reflection.Formal.Program)
  (p : Hstar.Observation.Completion.Reflection.Formal.Layout)
  (t : Hstar.Observation.Completion.Reflection.Formal.Program),
  Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k
      (Hstar.Observation.Completion.Reflection.Formal.Layout.pull t p) =
    (Hstar.Observation.Completion.Reflection.Formal.Layout.eval z s k p).pull
      (Hstar.Observation.Completion.Reflection.Formal.run t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Formal.Layout.eval_pull
/--
info: 'Hstar.Observation.Completion.Reflection.Formal.Layout.eval_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Formal.Layout.eval_pull

/-! ## Hstar.Oracle.ForwardLearning -/

/--
info: @Hstar.Forward.Derives.sound : ∀ {α : Type} {rules : Hstar.Forward.Rules α} {base model : Set α} {p : α},
  Hstar.Forward.Derives rules base p →
    base ⊆ model → (∀ (F : Finset α) (q : α), rules F q → (∀ r ∈ F, r ∈ model) → q ∈ model) → p ∈ model
-/
#guard_msgs in
#check @Hstar.Forward.Derives.sound
/--
info: 'Hstar.Forward.Derives.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Forward.Derives.sound
/--
info: @Hstar.Forward.Fair.eventually : ∀ {α : Type} {rules : Hstar.Forward.Rules α} {axioms facts : ℕ → Set α},
  Hstar.Forward.Fair rules axioms facts → ∀ {p : α}, Hstar.Forward.Derives rules (⋃ n, axioms n) p → ∃ n, p ∈ facts n
-/
#guard_msgs in
#check @Hstar.Forward.Fair.eventually
/--
info: 'Hstar.Forward.Fair.eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Forward.Fair.eventually
/--
info: @Hstar.Forward.derives_iUnion : ∀ {α : Type} {rules : Hstar.Forward.Rules α} {axioms : ℕ → Set α},
  Monotone axioms →
    ∀ (p : α), Hstar.Forward.Derives rules (⋃ n, axioms n) p ↔ ∃ n, Hstar.Forward.Derives rules (axioms n) p
-/
#guard_msgs in
#check @Hstar.Forward.derives_iUnion
/--
info: 'Hstar.Forward.derives_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Forward.derives_iUnion
/--
info: @Hstar.Semiset.Index.fair_limit : ∀ {β : Type} (g : ℕ → Hstar.Semiset.Index β) (key : ℕ → β) (t : Hstar.Term),
  (∀ (n : ℕ), (g n).lookup t = some (key n)) →
    ∀ {rules : Hstar.Forward.Rules (Hstar.Term × Hstar.Term)} {axioms : ℕ → Set (Hstar.Term × Hstar.Term)},
      (Hstar.Forward.Fair rules axioms fun n => (g n).known) →
        (∀ (u : Hstar.Term),
            Hstar.Algebra.denote u = Hstar.Algebra.denote t → Hstar.Forward.Derives rules (⋃ n, axioms n) (t, u)) →
          ⨆ n, (g n).view (key n) = Hstar.Semiset.name (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.Semiset.Index.fair_limit
/--
info: 'Hstar.Semiset.Index.fair_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.fair_limit

/-! ## Hstar.Oracle.FreshBinder -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.limit : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (p g q : Hstar.Observation.Completion.Reflection.Query),
      r p (Hstar.Observation.Completion.Reflection.Small.bound g q) ↔
        r
          ((p.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl).meet
            (g.pull Hstar.Observation.Completion.Shallow.Basis.concrete.hd))
          (q.pull Hstar.Observation.Completion.Reflection.Small.pack)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.limit
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.limit
/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.specializeBound : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ {p q g : Hstar.Observation.Completion.Reflection.Query},
      r p (Hstar.Observation.Completion.Reflection.Small.bound g q) →
        ∀ {x : Hstar.Observation.Completion},
          r p (g.pull x) → r p (q.pull (Hstar.Observation.Completion.Shallow.Basis.concrete.plug x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.specializeBound
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.specializeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.specializeBound
/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.universal : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (p q : Hstar.Observation.Completion.Reflection.Query),
      r p q.all ↔
        r (p.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl)
          (q.pull Hstar.Observation.Completion.Reflection.Small.pack)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.universal
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.universal

/-! ## Hstar.Oracle.FreshCalculus -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Derive.least : ∀ {z s k : Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion.Reflection.Query}
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop}
  {p q : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Reflection.Small.Derive z s k d p q →
    Hstar.Observation.Completion.Reflection.Small.Rules r z s k d → r p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Derive.least
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Derive.least' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Derive.least
/--
info: @Hstar.Observation.Completion.Reflection.Small.Derive.sound : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {p q : Hstar.Observation.Completion.Reflection.Query},
      Hstar.Observation.Completion.Reflection.Small.Derive z s k
          (Hstar.Observation.Completion.Reflection.Small.domain (Hstar.Observation.Completion.Generation.orbit z s)) p
          q →
        Hstar.Observation.Completion.Reflection.Small.Implies p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Derive.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Derive.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Derive.sound
/--
info: @Hstar.Observation.Completion.Reflection.Small.Rules.hilbert : ∀ {z s k : Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion.Reflection.Query}
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Rules r z s k d →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      ∀ {Γ : Hstar.Power.Ctx} {q : Hstar.Observation.Completion.Reflection.Query}
        (a :
          Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.Small.language z s k d)
            (Hstar.Observation.Completion.Shallow.Splits.fold k) Hstar.Observation.Completion.Reflection.Unrestricted Γ
            q),
        r (Hstar.Observation.Completion.Reflection.Small.context d Γ) q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Rules.hilbert
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Rules.hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Rules.hilbert
/--
info: @Hstar.Observation.Completion.Reflection.Small.closed : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (d : Hstar.Observation.Completion.Reflection.Query) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
      (a : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      Hstar.Observation.Completion.Reflection.Small.Derive z s k d Hstar.Observation.Completion.Reflection.Small.unit
        (Hstar.Observation.Completion.Reflection.Small.encoded
          (Hstar.Observation.Completion.Reflection.Small.context d Γ)
          ((Hstar.Observation.Completion.Reflection.Small.language z s k d).translate p))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.closed
/--
info: 'Hstar.Observation.Completion.Reflection.Small.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.closed
/--
info: @Hstar.Observation.Completion.Reflection.Small.consistent : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ¬Hstar.Observation.Completion.Reflection.Small.Derive z s k
        (Hstar.Observation.Completion.Reflection.Small.domain (Hstar.Observation.Completion.Generation.orbit z s))
        Hstar.Observation.Completion.Reflection.Small.unit Hstar.Observation.Completion.Reflection.Small.fail
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Small.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.consistent
/--
info: @Hstar.Observation.Completion.Reflection.Small.full : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (d : Hstar.Observation.Completion.Reflection.Query) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
      (a : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      Hstar.Observation.Completion.Reflection.Small.Derive z s k d
        (Hstar.Observation.Completion.Reflection.Small.context d Γ)
        ((Hstar.Observation.Completion.Reflection.Small.language z s k d).translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.full
/--
info: 'Hstar.Observation.Completion.Reflection.Small.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.full

/-! ## Hstar.Oracle.FreshEquality -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.flatten : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    ∀ (p q : Hstar.Observation.Completion.Reflection.Query),
      r Hstar.Observation.Completion.Reflection.Small.unit (Hstar.Observation.Completion.Reflection.Small.encoded p q) ↔
        r p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.flatten
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.flatten
/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.substitute : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    ∀ (x y : Hstar.Observation.Completion) (p : Hstar.Observation.Completion.Reflection.Query),
      r
        ((Hstar.Observation.Completion.Reflection.Query.eq x y).meet
          (p.pull (Hstar.Observation.Completion.Shallow.Basis.concrete.plug y)))
        (p.pull (Hstar.Observation.Completion.Shallow.Basis.concrete.plug x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.substitute
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.substitute
/--
info: Hstar.Observation.Completion.Reflection.Small.logicModel : Hstar.Observation.Completion.Reflection.Small.Logic
  Hstar.Observation.Completion.Reflection.Small.Implies
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.logicModel
/--
info: 'Hstar.Observation.Completion.Reflection.Small.logicModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.logicModel

/-! ## Hstar.Oracle.FreshFormation -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.foldClosed : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop}
  {d : Hstar.Observation.Completion.Reflection.Query} {z s k f a : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      Hstar.Observation.Completion.Reflection.Small.Constructors r d z s →
        Hstar.Observation.Completion.Reflection.Small.Inducts r d z s k →
          r d (d.pull f) →
            Hstar.Observation.Completion.Reflection.Small.Two r d a →
              Hstar.Observation.Completion.Reflection.Small.Covers r
                  (Hstar.Observation.Completion.Reflection.Small.agreement d
                    (d.pull (Hstar.Observation.Completion.Reflection.Small.foldOutput k f a))) →
                Hstar.Observation.Completion.Reflection.Small.Two r d
                  (Hstar.Observation.Completion.Shallow.Basis.concrete.foldWith
                    (Hstar.Observation.Completion.Shallow.Splits.fold k) f a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.foldClosed
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.foldClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.foldClosed
/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.forms : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop}
  {d : Hstar.Observation.Completion.Reflection.Query} {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      Hstar.Observation.Completion.Reflection.Small.Constructors r d z s →
        Hstar.Observation.Completion.Reflection.Small.Inducts r d z s k →
          Hstar.Observation.Completion.Reflection.Small.Collection r d →
            Hstar.Observation.Completion.Reflection.Small.Forms r d z s k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.forms
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.forms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.forms

/-! ## Hstar.Oracle.FreshInduction -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.inducts : ∀ {z s k : Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion.Reflection.Query}
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      Hstar.Observation.Completion.Reflection.Small.Cases r d z s →
        Hstar.Observation.Completion.Reflection.Small.Total r d
            (Hstar.Observation.Completion.Reflection.Small.previous k) →
          Hstar.Observation.Completion.Reflection.Small.Inducts r d z s k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.inducts
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.inducts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.inducts
/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.zeroInduction : ∀ {z s k : Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion.Reflection.Query}
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      Hstar.Observation.Completion.Reflection.Small.Cases r d z s →
        Hstar.Observation.Completion.Reflection.Small.Total r d
            (Hstar.Observation.Completion.Reflection.Small.previous k) →
          r Hstar.Observation.Completion.Reflection.Small.unit
            (Hstar.Observation.Completion.Reflection.Small.inductionQuery d z s
              (Hstar.Observation.Completion.Reflection.Small.test
                (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.zeroInduction
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.zeroInduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.zeroInduction

/-! ## Hstar.Oracle.FreshJudgment -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.eliminate : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ {p : Hstar.Observation.Completion.Reflection.Query} {n : ℕ} {f : Hstar.Observation.Completion},
      r p { rank := n + 1, body := f } →
        ∀ (t : Hstar.Observation.Completion),
          r
            (p.meet
              { rank := n,
                body := ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app f).app t })
            Hstar.Observation.Completion.Reflection.Small.fail
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.eliminate
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.eliminate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.eliminate
/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.fold : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    (∀ (p : Hstar.Observation.Completion.Reflection.Query), r p Hstar.Observation.Completion.Reflection.Small.unit) →
      ∀ (p q : Hstar.Observation.Completion.Reflection.Query),
        r Hstar.Observation.Completion.Reflection.Small.unit
            (Hstar.Observation.Completion.Reflection.Small.encoded p q) ↔
          r p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.fold
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.fold
/--
info: Hstar.Observation.Completion.Reflection.Small.repacking_needed : ∃ p q,
  Hstar.Observation.Completion.Reflection.Small.Implies p q.all ∧
    ¬Hstar.Observation.Completion.Reflection.Small.Implies
        (p.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl) q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.repacking_needed
/--
info: 'Hstar.Observation.Completion.Reflection.Small.repacking_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.repacking_needed
/--
info: Hstar.Observation.Completion.Reflection.Small.single : ∀ (p q : Hstar.Observation.Completion.Reflection.Query),
  Hstar.Observation.Completion.Reflection.Small.Implies p q ↔
    Hstar.Observation.Completion.Reflection.Holds ((Hstar.Observation.Completion.Reflection.Small.counter p q).rank + 1)
      (Hstar.Observation.Completion.Reflection.Small.counter p q).body
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.single
/--
info: 'Hstar.Observation.Completion.Reflection.Small.single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.single

/-! ## Hstar.Oracle.FreshLanguage -/

/--
info: Hstar.Observation.Completion.Reflection.Small.Logic.collect_iff : ∀ (z s k : Hstar.Observation.Completion)
  (d : Hstar.Observation.Completion.Reflection.Query)
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    ∀ (q : Hstar.Observation.Completion.Reflection.Query),
      r Hstar.Observation.Completion.Reflection.Small.unit
          ((Hstar.Observation.Completion.Reflection.Small.language z s k d).collect q) ↔
        Hstar.Observation.Completion.Reflection.Small.Covers r
          (Hstar.Observation.Completion.Reflection.Small.agreement d q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.collect_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.collect_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.collect_iff
/--
info: Hstar.Observation.Completion.Reflection.Small.collection_iff : ∀ (d : Hstar.Observation.Completion.Reflection.Query),
  Hstar.Observation.Completion.Reflection.Small.Collection Hstar.Observation.Completion.Reflection.Small.Implies d ↔
    ∀ (q : Hstar.Observation.Completion.Reflection.Query) (e : Hstar.Observation.Completion),
      ∃ p,
        ∀ (x : Hstar.Observation.Completion),
          d.Accepts x → (p.app x = Hstar.Observation.Completion.embed ⊥ ↔ q.Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.collection_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Small.collection_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.collection_iff
/--
info: Hstar.Observation.Completion.Reflection.Small.collection_model : ∀ (d : Hstar.Observation.Completion.Reflection.Query),
  Hstar.Observation.Completion.Generation.Selectable d.Accepts →
    Hstar.Observation.Completion.Reflection.Small.Collection Hstar.Observation.Completion.Reflection.Small.Implies d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.collection_model
/--
info: 'Hstar.Observation.Completion.Reflection.Small.collection_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.collection_model

/-! ## Hstar.Oracle.FreshLogic -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.negation : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (p q : Hstar.Observation.Completion.Reflection.Query),
      r p q.neg ↔ r (p.meet q) Hstar.Observation.Completion.Reflection.Small.fail
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.negation
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.negation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.negation
/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.residuate : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (p q t : Hstar.Observation.Completion.Reflection.Query),
      r p (Hstar.Observation.Completion.Reflection.Small.arrow q t) ↔ r (p.meet q) t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.residuate
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.residuate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.residuate
/--
info: @Hstar.Observation.Completion.Reflection.Small.Core.stable : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (p : Hstar.Observation.Completion.Reflection.Query), r p.neg.neg p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Core.stable
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Core.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Core.stable

/-! ## Hstar.Oracle.FreshOrbit -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.constructors_model : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.Small.Constructors Hstar.Observation.Completion.Reflection.Small.Implies
      (Hstar.Observation.Completion.Reflection.Small.domain (Hstar.Observation.Completion.Generation.orbit z s)) z s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.constructors_model
/--
info: 'Hstar.Observation.Completion.Reflection.Small.constructors_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.constructors_model
/--
info: @Hstar.Observation.Completion.Reflection.Small.previous_projection : ∀ {z s k : Hstar.Observation.Completion}
  (h : Hstar.Observation.Completion.Shallow.Splits z s k),
  (Hstar.Observation.Completion.DataPrograms.iterates h).space.projection.Total
    (Hstar.Observation.Completion.Reflection.Small.previous k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.previous_projection
/--
info: 'Hstar.Observation.Completion.Reflection.Small.previous_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.previous_projection
/--
info: @Hstar.Observation.Completion.Reflection.Small.previous_total : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.Small.Total Hstar.Observation.Completion.Reflection.Small.Implies
      (Hstar.Observation.Completion.Reflection.Small.domain (Hstar.Observation.Completion.Generation.orbit z s))
      (Hstar.Observation.Completion.Reflection.Small.previous k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.previous_total
/--
info: 'Hstar.Observation.Completion.Reflection.Small.previous_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.previous_total

/-! ## Hstar.Oracle.FreshReflection -/

/--
info: Hstar.Observation.Completion.Reflection.Small.fresh_iff : ∀ (p : Hstar.Observation.Completion.Reflection.Query) (n : ℕ)
  (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Small.Implies p { rank := n + 1, body := f } ↔
    Hstar.Observation.Completion.Reflection.Small.Implies
      ((p.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl).meet
        (Hstar.Observation.Completion.Reflection.Small.challenge n f))
      Hstar.Observation.Completion.Reflection.Small.fail
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.fresh_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Small.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.fresh_iff
/--
info: Hstar.Observation.Completion.Reflection.Small.model : Hstar.Observation.Completion.Reflection.Small.Core
  Hstar.Observation.Completion.Reflection.Small.Implies
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.model
/--
info: 'Hstar.Observation.Completion.Reflection.Small.model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.model

/-! ## Hstar.Oracle.FreshTotal -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.total_iff : ∀ {α : Type}
  {X : Hstar.Observation.Completion.PredicateSpace α} {d : Hstar.Observation.Completion.Reflection.Query}
  {f : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Small.Presents d X →
    Hstar.Observation.Completion.Reflection.Small.Respects X f →
      (Hstar.Observation.Completion.Reflection.Small.Total Hstar.Observation.Completion.Reflection.Small.Implies d f ↔
        X.projection.Total f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.total_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Small.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.total_iff

/-! ## Hstar.Oracle.FreshTransfer -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.induction : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop}
  {d q : Hstar.Observation.Completion.Reflection.Query} {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Reflection.Small.Constructors r d z s →
      Hstar.Observation.Completion.Reflection.Small.Inducts r d z s k →
        Hstar.Observation.Completion.Reflection.Small.Covers r
            (Hstar.Observation.Completion.Reflection.Small.agreement d q) →
          r Hstar.Observation.Completion.Reflection.Small.unit
            (Hstar.Observation.Completion.Reflection.Small.inductionQuery d z s q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.induction
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.induction

/-! ## Hstar.Oracle.FreshTranslation -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Logic.translate : ∀ {z s k : Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion.Reflection.Query}
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Logic r →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      Hstar.Observation.Completion.Reflection.Small.Forms r d z s k →
        Hstar.Observation.Completion.Reflection.Small.Inducts r d z s k →
          ∀ {A : Hstar.Power.Ctx → Hstar.Observation.Completion.Reflection.Query → Type},
            (∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Query} (a : A Γ p),
                Hstar.Observation.Completion.Reflection.Small.Covers r
                  (Hstar.Observation.Completion.Reflection.Small.agreement d p)) →
              ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Query}
                (a :
                  Hstar.Observation.Completion.Reflection.Proof
                    (Hstar.Observation.Completion.Reflection.Small.language z s k d)
                    (Hstar.Observation.Completion.Shallow.Splits.fold k) A Γ p),
                r (Hstar.Observation.Completion.Reflection.Small.context d Γ) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Logic.translate
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Logic.translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Logic.translate

/-! ## Hstar.Oracle.FreshWitness -/

/--
info: @Hstar.Observation.Completion.Reflection.Small.Covers.inContext : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop}
  {p q a : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Reflection.Small.Covers r a →
    Hstar.Observation.Completion.Reflection.Small.Logic r →
      r
          ((a.pull Hstar.Observation.Completion.Reflection.Small.pack).meet
            (p.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl))
          (q.pull Hstar.Observation.Completion.Shallow.Basis.concrete.tl) →
        r p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.Covers.inContext
/--
info: 'Hstar.Observation.Completion.Reflection.Small.Covers.inContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.Covers.inContext
/--
info: @Hstar.Observation.Completion.Reflection.Small.covers_iff : ∀
  {r : Hstar.Observation.Completion.Reflection.Query → Hstar.Observation.Completion.Reflection.Query → Prop},
  Hstar.Observation.Completion.Reflection.Small.Core r →
    ∀ (a : Hstar.Observation.Completion.Reflection.Query),
      Hstar.Observation.Completion.Reflection.Small.Covers r a ↔
        r Hstar.Observation.Completion.Reflection.Small.unit (Hstar.Observation.Completion.Reflection.Small.existsArg a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.covers_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Small.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.covers_iff
/--
info: Hstar.Observation.Completion.Reflection.Small.covers_model : ∀ (a : Hstar.Observation.Completion.Reflection.Query),
  Hstar.Observation.Completion.Reflection.Small.Covers Hstar.Observation.Completion.Reflection.Small.Implies a ↔
    ∀ (e : Hstar.Observation.Completion), ∃ x, a.Accepts (x.pair e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.covers_model
/--
info: 'Hstar.Observation.Completion.Reflection.Small.covers_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.covers_model
/--
info: Hstar.Observation.Completion.Reflection.Small.empty_not_covered : ¬Hstar.Observation.Completion.Reflection.Small.Covers
    Hstar.Observation.Completion.Reflection.Small.Implies Hstar.Observation.Completion.Reflection.Small.fail
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Small.empty_not_covered
/--
info: 'Hstar.Observation.Completion.Reflection.Small.empty_not_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Small.empty_not_covered

/-! ## Hstar.Oracle.FusedQuantifier -/

/--
info: Hstar.Observation.Completion.Reflection.Query.fused_at : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  (x : Hstar.Observation.Completion), p.fused.Accepts x ↔ ∀ (y : Hstar.Observation.Completion), p.Accepts (y.pair x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.fused_at
/--
info: 'Hstar.Observation.Completion.Reflection.Query.fused_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.fused_at
/--
info: Hstar.Observation.Completion.Reflection.Query.guarded_at : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  {D : Hstar.Observation.Completion → Prop} {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (x : Hstar.Observation.Completion),
        (p.guarded e).Accepts x ↔ ∀ (y : Hstar.Observation.Completion), D y → p.Accepts (y.pair x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.guarded_at
/--
info: 'Hstar.Observation.Completion.Reflection.Query.guarded_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.guarded_at
/--
info: Hstar.Observation.Completion.Reflection.Query.guarded_rank : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  (e : Hstar.Observation.Completion), (p.guarded e).rank = max 1 p.rank
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.guarded_rank
/--
info: 'Hstar.Observation.Completion.Reflection.Query.guarded_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.guarded_rank

/-! ## Hstar.Oracle.Fusion -/

/--
info: @Hstar.Observation.Behavior.maaybe_elim : ∀ {t f g : Hstar.Observation.Behavior},
  (∀ (x : Hstar.Observation.Behavior), x ≤ t.app x) →
    (∀ (x : Hstar.Observation.Behavior), t.app (t.app x) = t.app x) →
      Hstar.Observation.Behavior.rawMaaybe ≤ t →
        f.PreservesJoin →
          f.app ⊥ ≤ g.app ⊥ →
            f.app TOP ≤ g.app TOP →
              f.app (t.app (Hstar.Algebra.denote Hstar.Term.k)) ≤ g.app (t.app (Hstar.Algebra.denote Hstar.Term.k)) →
                Hstar.Algebra.comp f (Hstar.Algebra.comp t (Hstar.Algebra.denote Hstar.Term.inr)) ≤
                    Hstar.Algebra.comp g (Hstar.Algebra.comp t (Hstar.Algebra.denote Hstar.Term.inr)) →
                  Hstar.Algebra.comp f t ≤ Hstar.Algebra.comp g t
-/
#guard_msgs in
#check @Hstar.Observation.Behavior.maaybe_elim
/--
info: 'Hstar.Observation.Behavior.maaybe_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Behavior.maaybe_elim
/--
info: @Hstar.Observation.Behavior.nuum_elim : ∀ {f g : Hstar.Observation.Behavior},
  f.PreservesJoin →
    f.app ⊥ ≤ g.app ⊥ →
      f.app TOP ≤ g.app TOP →
        f.app (Hstar.Algebra.denote Hstar.Term.k) ≤ g.app (Hstar.Algebra.denote Hstar.Term.k) →
          Hstar.Algebra.comp f
                (Hstar.Algebra.comp (Hstar.Algebra.denote Hstar.Term.inr) Hstar.Observation.Behavior.nuumCast) ≤
              Hstar.Algebra.comp g
                (Hstar.Algebra.comp (Hstar.Algebra.denote Hstar.Term.inr) Hstar.Observation.Behavior.nuumCast) →
            Hstar.Algebra.comp f Hstar.Observation.Behavior.nuumCast ≤
              Hstar.Algebra.comp g Hstar.Observation.Behavior.nuumCast
-/
#guard_msgs in
#check @Hstar.Observation.Behavior.nuum_elim
/--
info: 'Hstar.Observation.Behavior.nuum_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Behavior.nuum_elim
/--
info: Hstar.Observation.Behavior.nuum_mixed_counterexample : ∃ f g,
  f.app ⊥ = g.app ⊥ ∧
    f.app (Hstar.Algebra.denote Hstar.Term.k) = g.app (Hstar.Algebra.denote Hstar.Term.k) ∧
      f.app TOP = g.app TOP ∧
        Hstar.Algebra.comp f (Hstar.Algebra.denote Hstar.Term.inr) =
            Hstar.Algebra.comp g (Hstar.Algebra.denote Hstar.Term.inr) ∧
          Hstar.Algebra.comp f Hstar.Observation.Behavior.numSucc =
              Hstar.Algebra.comp g Hstar.Observation.Behavior.numSucc ∧
            ¬Hstar.Algebra.comp f Hstar.Observation.Behavior.nuumCast ≤
                Hstar.Algebra.comp g Hstar.Observation.Behavior.nuumCast
-/
#guard_msgs in
#check @Hstar.Observation.Behavior.nuum_mixed_counterexample
/--
info: 'Hstar.Observation.Behavior.nuum_mixed_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Behavior.nuum_mixed_counterexample
/--
info: @Hstar.Observation.Completion.fusion_lower : ∀ {a f g : Hstar.Observation.Completion},
  g.comp a ≤ a.comp f →
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g).app
        (a.app (Hstar.Observation.Completion.embed ⊥)) ≤
      a.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.fusion_lower
/--
info: 'Hstar.Observation.Completion.fusion_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.fusion_lower
/--
info: @Hstar.Observation.Completion.fusion_upper : ∀ {a f g : Hstar.Observation.Completion},
  a.comp f ≤ g.comp a →
    a.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f) ≤
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g).app
        (a.app (Hstar.Observation.Completion.embed ⊥))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.fusion_upper
/--
info: 'Hstar.Observation.Completion.fusion_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.fusion_upper

/-! ## Hstar.Oracle.Game -/

/--
info: Hstar.Observation.Completion.Arena.fork_iff : ∀ (d : Hstar.Observation.Completion.Arena) (t u : Hstar.Term),
  d.fork t u ≤ (Hstar.Observation.Completion.embed d.choice).app d.game ↔
    Hstar.Observation.Completion.embed (d.code t).box ≤ d.game ∨
      Hstar.Observation.Completion.embed (d.code u).box ≤ d.game
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.fork_iff
/--
info: 'Hstar.Observation.Completion.Arena.fork_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.fork_iff
/--
info: Hstar.Observation.Completion.Arena.game_box : ∀ (d : Hstar.Observation.Completion.Arena)
  (x : Hstar.Observation.Behavior), Hstar.Observation.Completion.embed x.box ≤ d.game ↔ d.won x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_box
/--
info: 'Hstar.Observation.Completion.Arena.game_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_box
/--
info: Hstar.Observation.Completion.Arena.game_eval : ∀ (d : Hstar.Observation.Completion.Arena) (t : Hstar.Term),
  Hstar.Observation.Completion.embed (d.code t).box ≤ d.game ↔
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) ≤
      (Hstar.Observation.Completion.embed d.choice).app d.game
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_eval
/--
info: 'Hstar.Observation.Completion.Arena.game_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_eval
/--
info: Hstar.Observation.Completion.Arena.game_readout : ∀ (d : Hstar.Observation.Completion.Arena) (t : Hstar.Term),
  d.game.app (Hstar.Observation.Completion.embed (d.probe t)) =
    if Hstar.Observation.Completion.embed (d.code t).box ≤ d.game then
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB
    else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_readout
/--
info: 'Hstar.Observation.Completion.Arena.game_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_readout
/--
info: Hstar.Observation.Completion.Arena.game_reflect : ∀ (d : Hstar.Observation.Completion.Arena)
  (y : Hstar.Observation.Completion),
  y ≤ d.game ↔
    (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.bind d.transition)).app y ≤
      d.game.app (Hstar.Observation.Completion.embed d.extend)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_reflect
/--
info: 'Hstar.Observation.Completion.Arena.game_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_reflect

/-! ## Hstar.Oracle.GameRules -/

/--
info: Hstar.Observation.Completion.Arena.ask_bot : ∀ (d : Hstar.Observation.Completion.Arena),
  d.ask.app (Hstar.Observation.Completion.embed ⊥) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.ask_bot
/--
info: 'Hstar.Observation.Completion.Arena.ask_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.ask_bot
/--
info: Hstar.Observation.Completion.Arena.ask_universal : ∀ (d : Hstar.Observation.Completion.Arena), d.ask.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.ask_universal
/--
info: 'Hstar.Observation.Completion.Arena.ask_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.ask_universal
/--
info: Hstar.Observation.Completion.Arena.both : ∀ (d : Hstar.Observation.Completion.Arena) (t u : Hstar.Term),
  d.verdict ((Hstar.Term.j.app t).app u) = (d.verdict t).app (d.verdict u)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.both
/--
info: 'Hstar.Observation.Completion.Arena.both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.both
/--
info: Hstar.Observation.Completion.Arena.contradiction : ∀ (d : Hstar.Observation.Completion.Arena),
  d.verdict Hstar.Term.top = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.contradiction
/--
info: 'Hstar.Observation.Completion.Arena.contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.contradiction
/--
info: Hstar.Observation.Completion.Arena.either_way : ∀ (d : Hstar.Observation.Completion.Arena) (t u : Hstar.Term),
  d.verdict (d.alternative t u) = d.verdict t ⊔ d.verdict u
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.either_way
/--
info: 'Hstar.Observation.Completion.Arena.either_way' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.either_way
/--
info: Hstar.Observation.Completion.Arena.game_boox : ∀ (d : Hstar.Observation.Completion.Arena),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app d.game = d.game
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_boox
/--
info: 'Hstar.Observation.Completion.Arena.game_boox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_boox
/--
info: Hstar.Observation.Completion.Arena.game_boxed : ∀ (d : Hstar.Observation.Completion.Arena)
  (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.box)).app x ≤ d.game ↔
    (Hstar.Observation.Completion.embed d.transition).app x ≤ d.game.app (Hstar.Observation.Completion.embed d.extend)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_boxed
/--
info: 'Hstar.Observation.Completion.Arena.game_boxed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_boxed
/--
info: Hstar.Observation.Completion.Arena.game_ground : ∀ (d : Hstar.Observation.Completion.Arena),
  d.game.app (Hstar.Observation.Completion.embed d.transition) ≤
    d.game.app (Hstar.Observation.Completion.embed d.extend)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_ground
/--
info: 'Hstar.Observation.Completion.Arena.game_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_ground
/--
info: Hstar.Observation.Completion.Arena.game_rule : ∀ (d : Hstar.Observation.Completion.Arena)
  (y : Hstar.Observation.Completion),
  y ≤ d.game ↔
    ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app y).app
        (Hstar.Observation.Completion.embed d.transition) ≤
      d.game.app (Hstar.Observation.Completion.embed d.extend)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_rule
/--
info: 'Hstar.Observation.Completion.Arena.game_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_rule
/--
info: Hstar.Observation.Completion.Arena.leaf : ∀ (d : Hstar.Observation.Completion.Arena),
  d.verdict Hstar.Term.bottom = Hstar.Observation.Completion.embed Hstar.Plotkin.idB
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.leaf
/--
info: 'Hstar.Observation.Completion.Arena.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.leaf
/--
info: Hstar.Observation.Completion.Arena.loop_eq : ∀ (d : Hstar.Observation.Completion.Arena),
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote d.loop) = d.fork d.loop d.loop
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.loop_eq
/--
info: 'Hstar.Observation.Completion.Arena.loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.loop_eq
/--
info: Hstar.Observation.Completion.Arena.loop_loses : ∀ (d : Hstar.Observation.Completion.Arena),
  d.verdict d.loop = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.loop_loses
/--
info: 'Hstar.Observation.Completion.Arena.loop_loses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.loop_loses
/--
info: Hstar.Observation.Completion.Arena.verdict_iff : ∀ (d : Hstar.Observation.Completion.Arena) (t : Hstar.Term),
  d.verdict t = Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) ≤
      (Hstar.Observation.Completion.embed d.choice).app d.game
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.verdict_iff
/--
info: 'Hstar.Observation.Completion.Arena.verdict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.verdict_iff

/-! ## Hstar.Oracle.GameStage -/

/--
info: Hstar.Observation.Completion.Arena.game_sharp : ∀ (d : Hstar.Observation.Completion.Arena) (o : Ordinal.{0}),
  d.gameStage o = d.game ↔ Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_sharp
/--
info: 'Hstar.Observation.Completion.Arena.game_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_sharp
/--
info: Hstar.Observation.Completion.ResidualStage.full_callback : ∀ (f c : Hstar.Observation.Behavior),
  Hstar.Observation.Completion.ResidualStage.rounds (Hstar.Observation.Completion.embed f)
      (Hstar.Observation.Completion.embed c.box) Hstar.QLess.cutoff =
    (Hstar.Observation.Completion.embed f).covariantSup (Hstar.Observation.Completion.embed c.box)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.ResidualStage.full_callback
/--
info: 'Hstar.Observation.Completion.ResidualStage.full_callback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.ResidualStage.full_callback

/-! ## Hstar.Oracle.GameStrength -/

/--
info: Hstar.Observation.Completion.Arena.game_accessible : ∀ (d : Hstar.Observation.Completion.Arena)
  {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (n : ℕ), Hstar.Observation.Completion.embed (d.code (d.diagonal.goal e n)).box ≤ d.game ↔ Acc r n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_accessible
/--
info: 'Hstar.Observation.Completion.Arena.game_accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_accessible
/--
info: Hstar.Observation.Completion.Arena.game_answers : ∀ (d : Hstar.Observation.Completion.Arena) (p : ℕ → Prop),
  d.game.Answers p ↔ Hstar.EffectiveHierarchy.Coanalytic p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_answers
/--
info: 'Hstar.Observation.Completion.Arena.game_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_answers
/--
info: Hstar.Observation.Completion.Arena.game_boolean : ∀ (d : Hstar.Observation.Completion.Arena) (p : ℕ → Prop),
  (∃ t, d.game.Decides t p) ↔ Hstar.EffectiveHierarchy.Hyperarithmetical p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_boolean
/--
info: 'Hstar.Observation.Completion.Arena.game_boolean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_boolean
/--
info: Hstar.Observation.Completion.Arena.game_universal : ∀ (d : Hstar.Observation.Completion.Arena), d.game.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_universal
/--
info: 'Hstar.Observation.Completion.Arena.game_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_universal

/-! ## Hstar.Oracle.GameTest -/

/--
info: Hstar.Observation.Completion.Arena.ask_clash : ∀ (d : Hstar.Observation.Completion.Arena) {t u : Hstar.Term},
  t ≠ u →
    d.ask.app (Hstar.Observation.Completion.embed (d.code t) ⊔ Hstar.Observation.Completion.embed (d.code u)) =
      Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.ask_clash
/--
info: 'Hstar.Observation.Completion.Arena.ask_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.ask_clash
/--
info: Hstar.Observation.Completion.Arena.ask_code : ∀ (d : Hstar.Observation.Completion.Arena) (t : Hstar.Term),
  d.ask.app (Hstar.Observation.Completion.embed (d.code t)) =
    if Hstar.Observation.Completion.embed (d.code t).box ≤ d.game then
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB
    else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.ask_code
/--
info: 'Hstar.Observation.Completion.Arena.ask_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.ask_code
/--
info: Hstar.Observation.Completion.Arena.ask_semi : ∀ (d : Hstar.Observation.Completion.Arena)
  (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi).app (d.ask.app x) = d.ask.app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.ask_semi
/--
info: 'Hstar.Observation.Completion.Arena.ask_semi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.ask_semi
/--
info: Hstar.Observation.Completion.Arena.clause_iff : ∀ (d : Hstar.Observation.Completion.Arena) (t u : Hstar.Term),
  d.clause.app (Hstar.Observation.Completion.embed (Hstar.Algebra.pair (d.code t) (d.code u))) =
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
    d.fork t u ≤ (Hstar.Observation.Completion.embed d.choice).app d.game
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.clause_iff
/--
info: 'Hstar.Observation.Completion.Arena.clause_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.clause_iff
/--
info: Hstar.Observation.Completion.Arena.game_additive : ∀ (d : Hstar.Observation.Completion.Arena), d.game.Additive
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_additive
/--
info: 'Hstar.Observation.Completion.Arena.game_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_additive
/--
info: Hstar.Observation.Completion.Arena.game_all_num : ∀ (d : Hstar.Observation.Completion.Arena) (t : Hstar.Term)
  (f : Hstar.Observation.Behavior),
  Hstar.Algebra.denote t = Hstar.Observation.Completion.Arena.obligations f →
    (∀ (n : ℕ), ∃ a b, f.app (Hstar.PartrecCompiler.num n) = Hstar.Algebra.pair (d.code a) (d.code b)) →
      (d.ask.app (Hstar.Observation.Completion.embed (d.code t)) =
          Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
        Hstar.Observation.Completion.AllNum.test =
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app
                Hstar.Observation.Completion.AllNum.test).app
            ((d.clause.comp (Hstar.Observation.Completion.embed f)).comp
              (Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.natType)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Arena.game_all_num
/--
info: 'Hstar.Observation.Completion.Arena.game_all_num' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Arena.game_all_num

/-! ## Hstar.Oracle.GeneratedSemantics -/

/--
info: @Hstar.Observation.Completion.Shallow.Splits.decode : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {Δ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Δ) {a : Hstar.Observation.Completion} {σ : Hstar.Power.Env Δ},
      (Hstar.Observation.Completion.Shallow.Splits.Matches z s k a fun {s} => σ) →
        Hstar.Observation.Completion.Shallow.Basis.Decodes
          ((Hstar.Observation.Completion.Shallow.transPred
                (Hstar.Observation.Completion.Shallow.Enumerated.language z s
                  (Hstar.Observation.Completion.Shallow.Splits.fold k))
                p).app
            a)
          (Hstar.Power.eval (fun {s} => σ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.decode
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.decode
/--
info: @Hstar.Observation.Completion.Shallow.Splits.faithful : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (q : Hstar.Power.Pred []),
      Hstar.Observation.Completion.Shallow.Basis.Valid
          (Hstar.Observation.Completion.Shallow.transPred
            (Hstar.Observation.Completion.Shallow.Enumerated.language z s
              (Hstar.Observation.Completion.Shallow.Splits.fold k))
            q) ↔
        Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.faithful
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.faithful
/--
info: @Hstar.Observation.Completion.Shallow.Splits.represent : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (P : ℕ → Prop),
      ∃ p,
        (fun n => p.app (Hstar.Observation.Completion.Generation.run z s n) = Hstar.Observation.Completion.embed ⊥) = P
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.represent
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.represent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.represent

/-! ## Hstar.Oracle.GoalCode -/

/--
info: Hstar.Observation.Completion.GoalCode.program : ∀ (d : Hstar.Observation.Completion.GoalCode) (t : Hstar.Term),
  Hstar.Observation.Completion.embed (d.code t).box ≤ d.W ↔
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) ≤ d.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.program
/--
info: 'Hstar.Observation.Completion.GoalCode.program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.program
/--
info: Hstar.Observation.Completion.GoalCode.readout : ∀ (d : Hstar.Observation.Completion.GoalCode) (t : Hstar.Term),
  d.W.app (Hstar.Observation.Completion.embed (d.probe (Hstar.PartrecCompiler.encodeTerm t))) =
    if Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) ≤ d.W then
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB
    else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.readout
/--
info: 'Hstar.Observation.Completion.GoalCode.readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.readout

/-! ## Hstar.Oracle.GoalLaws -/

/--
info: Hstar.Observation.Completion.GoalCode.boxed : ∀ (d : Hstar.Observation.Completion.GoalCode)
  (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.box)).app x ≤ d.W ↔
    (Hstar.Observation.Completion.embed d.transition).app x ≤ d.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.boxed
/--
info: 'Hstar.Observation.Completion.GoalCode.boxed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.boxed
/--
info: Hstar.Observation.Completion.GoalCode.cast_clash : ∀ (d : Hstar.Observation.Completion.GoalCode) {t u : Hstar.Term},
  t ≠ u → d.cast.app (d.code t ⊔ d.code u) = TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.cast_clash
/--
info: 'Hstar.Observation.Completion.GoalCode.cast_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.cast_clash
/--
info: Hstar.Observation.Completion.GoalCode.decomposition : ∀ (d : Hstar.Observation.Completion.GoalCode),
  d.W =
    (Hstar.Observation.Completion.enumeration fun x => Hstar.Observation.Completion.Reach.valid (d.tag.app x) = ⊥) ⊔
      Hstar.Observation.Completion.enumeration fun x =>
        Hstar.Observation.Completion.Reach.valid (d.tag.app x) = Hstar.Plotkin.idB ∧
          Hstar.Observation.Completion.embed (d.eval.app (d.cast.app x)) ≤ d.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.decomposition
/--
info: 'Hstar.Observation.Completion.GoalCode.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.decomposition
/--
info: Hstar.Observation.Completion.GoalCode.envelope : ∀ (d : Hstar.Observation.Completion.GoalCode)
  (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app x ≤ d.W ↔ x ≤ d.W
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.envelope
/--
info: 'Hstar.Observation.Completion.GoalCode.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.envelope

/-! ## Hstar.Oracle.GoalStage -/

/--
info: Hstar.Observation.Completion.GoalCode.accessible : ∀ (d : Hstar.Observation.Completion.GoalCode)
  {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (n : ℕ), Hstar.Observation.Completion.embed (d.code (d.goal e n)).box ≤ d.W ↔ Acc r n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.accessible
/--
info: 'Hstar.Observation.Completion.GoalCode.accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.accessible
/--
info: Hstar.Observation.Completion.GoalCode.sharp : ∀ (d : Hstar.Observation.Completion.GoalCode) (o : Ordinal.{0}),
  d.stage o = d.W ↔ Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.sharp
/--
info: 'Hstar.Observation.Completion.GoalCode.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.sharp

/-! ## Hstar.Oracle.GoalStrength -/

/--
info: Hstar.Observation.Completion.GoalCode.answers : ∀ (d : Hstar.Observation.Completion.GoalCode) (p : ℕ → Prop),
  d.W.Answers p ↔ Hstar.EffectiveHierarchy.Coanalytic p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.answers
/--
info: 'Hstar.Observation.Completion.GoalCode.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.answers
/--
info: Hstar.Observation.Completion.GoalCode.boolean : ∀ (d : Hstar.Observation.Completion.GoalCode) (p : ℕ → Prop),
  (∃ t, d.W.Decides t p) ↔ Hstar.EffectiveHierarchy.Hyperarithmetical p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.boolean
/--
info: 'Hstar.Observation.Completion.GoalCode.boolean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.boolean
/--
info: Hstar.Observation.Completion.GoalCode.universal : ∀ (d : Hstar.Observation.Completion.GoalCode), d.W.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.GoalCode.universal
/--
info: 'Hstar.Observation.Completion.GoalCode.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.GoalCode.universal

/-! ## Hstar.Oracle.GuardComparison -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.extensional_consistent : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    have t := Hstar.Observation.Completion.Reflection.Finite.extensional a;
    ¬Hstar.Observation.Completion.Reflection.Board.Entails
        (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
          (Hstar.Observation.Completion.Reflection.Finite.Program t))
        (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
          (Hstar.Observation.Completion.Reflection.Finite.Program t))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.extensional_consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.extensional_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.extensional_consistent
/--
info: @Hstar.Observation.Completion.Reflection.Finite.extensional_eq : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ (x y : Hstar.Term),
      Hstar.Observation.Completion.Reflection.Finite.code (Hstar.Observation.Completion.Reflection.Finite.extensional a)
            x =
          Hstar.Observation.Completion.Reflection.Finite.code
            (Hstar.Observation.Completion.Reflection.Finite.extensional a) y ↔
        Hstar.Observation.Completion.DataTerms.value x = Hstar.Observation.Completion.DataTerms.value y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.extensional_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.extensional_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.extensional_eq
/--
info: @Hstar.Observation.Completion.Reflection.Finite.guarded_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet} (h : a.Valid) (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Finite.Sat h
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.existentialData a))
      e ↔
    Hstar.Observation.Completion.Reflection.Finite.Sat h (Hstar.Observation.Completion.Reflection.Finite.guardCell a) e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.guarded_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.guarded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.guarded_iff

/-! ## Hstar.Oracle.GuardedDecoder -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.apart : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {x : U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    Hstar.Observation.Completion.Reflection.Sequent.Guarded.Reads r d m →
      r p (d.pull x) →
        r p
          (Hstar.Observation.Completion.Reflection.Sequent.arrow
            (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq
              ((Hstar.Observation.Completion.Reflection.Sequent.basis U).succT x)
              (Hstar.Observation.Completion.Reflection.Sequent.basis U).zeroT)
            (Hstar.Observation.Completion.Reflection.Sequent.absurdQ U))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.apart
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.apart' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.apart
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.cancel : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {x y : U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    Hstar.Observation.Completion.Reflection.Sequent.Guarded.Reads r d m →
      r p (d.pull x) →
        r p (d.pull y) →
          r p
            (Hstar.Observation.Completion.Reflection.Sequent.arrow
              (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq
                ((Hstar.Observation.Completion.Reflection.Sequent.basis U).succT x)
                ((Hstar.Observation.Completion.Reflection.Sequent.basis U).succT y))
              (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq x y))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.cancel
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.cancel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.cancel
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.foldNext : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {y : U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    Hstar.Observation.Completion.Reflection.Sequent.Guarded.Reads r d m →
      ∀ (f a x : U),
        r p (d.pull y) →
          have u := (Hstar.Observation.Completion.Reflection.Sequent.basis U).foldWith m.fold f a;
          r p
            (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq
              ((Hstar.Observation.Completion.Reflection.Sequent.basis U).bin u x
                ((Hstar.Observation.Completion.Reflection.Sequent.basis U).succT y))
              ((Hstar.Observation.Completion.Reflection.Sequent.basis U).bin a
                ((Hstar.Observation.Completion.Reflection.Sequent.basis U).bin u x y) x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.foldNext
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.foldNext' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine.foldNext

/-! ## Hstar.Oracle.GuardedExport -/

/--
info: @Hstar.GuardedExport.meaning_forallOracle : ∀ {a : Hstar.GuardedExport.Ty}
  (q : Hstar.GuardedExport.Expr a Hstar.GuardedExport.Ty.bool),
  Hstar.Subtesting.meaning (Hstar.GuardedExport.forallOracle q) =
    Hstar.Observation.Completion.embed
      (if ∀ (v : a.Value), q.eval v = true then Hstar.Algebra.denote Hstar.Term.identity else ⊥)
-/
#guard_msgs in
#check @Hstar.GuardedExport.meaning_forallOracle
/--
info: 'Hstar.GuardedExport.meaning_forallOracle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.meaning_forallOracle
/--
info: @Hstar.GuardedExport.meaning_implicationOracle : ∀ {a : Hstar.GuardedExport.Ty}
  (p q : Hstar.GuardedExport.Expr a Hstar.GuardedExport.Ty.bool),
  Hstar.Subtesting.meaning (Hstar.GuardedExport.implicationOracle p q) =
    Hstar.Observation.Completion.embed
      (if ∀ (v : a.Value), p.eval v = true → q.eval v = true then Hstar.Algebra.denote Hstar.Term.identity else ⊥)
-/
#guard_msgs in
#check @Hstar.GuardedExport.meaning_implicationOracle
/--
info: 'Hstar.GuardedExport.meaning_implicationOracle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.meaning_implicationOracle

/-! ## Hstar.Oracle.GuardedFormation -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.allQueries : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules r d m →
    ∀ (q : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      r (Hstar.Observation.Completion.Reflection.Sequent.trivialQ U)
        (Hstar.Observation.Completion.Reflection.Sequent.inductionQuery d q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.allQueries
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.allQueries' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.allQueries
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.cases : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules r d m →
    Hstar.Observation.Completion.Reflection.Sequent.Cases r d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.cases
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.cases' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.cases
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.foldClosed : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U} {f a : U},
  Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules r d m →
    r d (d.pull f) →
      Hstar.Observation.Completion.Reflection.Sequent.Two r d a →
        Hstar.Observation.Completion.Reflection.Sequent.Two r d
          ((Hstar.Observation.Completion.Reflection.Sequent.basis U).foldWith m.fold f a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.foldClosed
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.foldClosed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.foldClosed

/-! ## Hstar.Oracle.GuardedGeneration -/

/--
info: Hstar.Observation.Completion.Generation.coverage_without_induction : Hstar.Observation.Completion.Guards (fun x => True)
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ∧
  Hstar.Observation.Completion.Generation.Covers
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
      (Hstar.Observation.Completion.Generation.orbit (Hstar.Observation.Completion.embed TOP)
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))) ∧
    ¬∀ (P : Hstar.Observation.Completion → Prop),
        P (Hstar.Observation.Completion.embed TOP) →
          (∀ (x : Hstar.Observation.Completion),
              P x → P ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)).app x)) →
            ∀ (x : Hstar.Observation.Completion), P x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.coverage_without_induction
/--
info: 'Hstar.Observation.Completion.Generation.coverage_without_induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.coverage_without_induction
/--
info: @Hstar.Observation.Completion.Generation.covers_iff_induction : ∀ {D : Hstar.Observation.Completion → Prop}
  {g z s : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Guards D g →
    Hstar.Observation.Completion.Isolated D →
      D z →
        (∀ (x : Hstar.Observation.Completion), D x → D (s.app x)) →
          (Hstar.Observation.Completion.Generation.Covers g (Hstar.Observation.Completion.Generation.orbit z s) ↔
            ∀ (P : Hstar.Observation.Completion → Prop),
              P z →
                (∀ (x : Hstar.Observation.Completion), D x → P x → P (s.app x)) →
                  ∀ (x : Hstar.Observation.Completion), D x → P x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.covers_iff_induction
/--
info: 'Hstar.Observation.Completion.Generation.covers_iff_induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.covers_iff_induction
/--
info: @Hstar.Observation.Completion.Generation.covers_iff_subset : ∀ {D E : Hstar.Observation.Completion → Prop}
  {g e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Guards D g →
    Hstar.Observation.Completion.Isolated D →
      Hstar.Observation.Completion.Generation.Enumerates E e →
        (∀ (x : Hstar.Observation.Completion), E x → D x) →
          (Hstar.Observation.Completion.Generation.Covers g e ↔ ∀ (x : Hstar.Observation.Completion), D x → E x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.covers_iff_subset
/--
info: 'Hstar.Observation.Completion.Generation.covers_iff_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.covers_iff_subset
/--
info: @Hstar.Observation.Completion.Generation.kernel_induction : ∀ {D : Hstar.Observation.Completion → Prop}
  {g z s : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Guards D g →
    Hstar.Observation.Completion.Generation.Covers g (Hstar.Observation.Completion.Generation.orbit z s) →
      D z →
        (∀ (x : Hstar.Observation.Completion), D x → D (s.app x)) →
          ∀ (p : Hstar.Observation.Completion),
            p.app z = Hstar.Observation.Completion.embed ⊥ →
              (∀ (x : Hstar.Observation.Completion),
                  D x →
                    p.app x = Hstar.Observation.Completion.embed ⊥ →
                      p.app (s.app x) = Hstar.Observation.Completion.embed ⊥) →
                ∀ (x : Hstar.Observation.Completion), D x → p.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.kernel_induction
/--
info: 'Hstar.Observation.Completion.Generation.kernel_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.kernel_induction

/-! ## Hstar.Oracle.GuardedMatching -/

/--
info: @Hstar.Observation.Completion.Matching.check : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {R : α → α → Prop} {T : β → β → Prop}
  {r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      ∀ (p : Hstar.Observation.Completion),
        (Hstar.Observation.Completion.Matching.lhs X Y r t).app p ≤
            (Hstar.Observation.Completion.Matching.rhs X Y r t).app p ↔
          Hstar.Observation.Completion.Matching.IsBisim R T ((X.prod Y).space.support p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.check
/--
info: 'Hstar.Observation.Completion.Matching.check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.check
/--
info: @Hstar.Observation.Completion.Matching.erase : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {a b : Hstar.Observation.Completion} {A D : β → α → Prop},
  Hstar.Observation.Completion.Matching.Reads Y X a A →
    Hstar.Observation.Completion.Matching.Reads Y X b D →
      ∀ (p : Hstar.Observation.Completion),
        X.space.projection.Closed Y.space.projection a b p ↔
          (Hstar.Observation.Completion.Matching.left Y.enum b).app p ≤
            (Hstar.Observation.Completion.Matching.right Y.enum a).app p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.erase
/--
info: 'Hstar.Observation.Completion.Matching.erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.erase
/--
info: @Hstar.Observation.Completion.Matching.noRoot : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {R : α → α → Prop} {T : β → β → Prop}
  {r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      ∀ (x : α) (y : β),
        ¬Hstar.Observation.Completion.Matching.Similar R T x y ↔
          Hstar.Observation.Completion.Reflection.NoRoot
            (Hstar.Observation.Completion.Reflection.counterexample (Hstar.Observation.Completion.Matching.lhs X Y r t)
              (Hstar.Observation.Completion.Matching.rhs X Y r t)
              (Hstar.Observation.Completion.Generation.box.app ((X.point x).pair (Y.point y)))
              (Hstar.Observation.Completion.embed ⊥))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.noRoot
/--
info: 'Hstar.Observation.Completion.Matching.noRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.noRoot
/--
info: @Hstar.Observation.Completion.Matching.witness : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {R : α → α → Prop} {T : β → β → Prop}
  {r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      ∀ (x : α) (y : β),
        Hstar.Observation.Completion.Matching.Similar R T x y ↔
          ∃ p,
            (Hstar.Observation.Completion.Matching.lhs X Y r t).app p ≤
                (Hstar.Observation.Completion.Matching.rhs X Y r t).app p ∧
              p.app ((X.point x).pair (Y.point y)) ≠ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.witness
/--
info: 'Hstar.Observation.Completion.Matching.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.witness

/-! ## Hstar.Oracle.GuardedTranslation -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.full : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {m : Hstar.Observation.Completion.Reflection.Sequent.Guarded.Machine U},
  Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules r d m →
    ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (a : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      r (Hstar.Observation.Completion.Reflection.Sequent.context d Γ)
        ((Hstar.Observation.Completion.Reflection.Sequent.language d).translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.full
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Guarded.Rules.full

/-! ## Hstar.Oracle.HornArithmetic -/

/--
info: Hstar.Observation.Completion.Cut.arithmetic_iff : ∀ (s : Hstar.Observation.Completion.Cut.Fact),
  Hstar.Observation.Completion.Horn.row (Hstar.Observation.Completion.Cut.idx s) ≤
      Hstar.Observation.Completion.Horn.hull Hstar.Observation.Completion.Cut.edges
        (Hstar.Observation.Completion.Cut.idx Hstar.Observation.Completion.Cut.Fact.unit) ↔
    Nonempty (Hstar.Observation.Completion.Cut.check s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.arithmetic_iff
/--
info: 'Hstar.Observation.Completion.Cut.arithmetic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.arithmetic_iff
/--
info: @Hstar.Power.hornProof : {p : Hstar.Power.Pred []} →
  Hstar.Power.Deriv Hstar.Power.Scope.full p →
    Hstar.Observation.Completion.Cut.Derives
      (Hstar.Observation.Completion.Cut.Fact.seq [] Hstar.Observation.Completion.Cut.Raw.unit (Hstar.Power.lower p))
-/
#guard_msgs in
#check @Hstar.Power.hornProof
/--
info: 'Hstar.Power.hornProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.hornProof
/--
info: Hstar.Power.hornProof_sound : ∀ (p : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Horn.row
        (Hstar.Observation.Completion.Cut.idx
          (Hstar.Observation.Completion.Cut.Fact.seq [] Hstar.Observation.Completion.Cut.Raw.unit
            (Hstar.Power.lower p))) ≤
      Hstar.Observation.Completion.Horn.hull Hstar.Observation.Completion.Cut.edges
        (Hstar.Observation.Completion.Cut.idx Hstar.Observation.Completion.Cut.Fact.unit) →
    Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.hornProof_sound
/--
info: 'Hstar.Power.hornProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.hornProof_sound

/-! ## Hstar.Oracle.HornCalculus -/

/--
info: @Hstar.Observation.Completion.HornCalc.HProof.sound : ∀ {Γ : Hstar.Observation.Completion.HornCalc.Theory}
  {env : Hstar.Observation.Completion.HornCalc.SemEnv},
  Hstar.Observation.Completion.HornCalc.Models env Γ →
    ∀ {A : Hstar.Observation.Completion.HornCalc.HType} {p q : Hstar.Observation.Completion.HornCalc.HPred A}
      (d : Hstar.Observation.Completion.HornCalc.HProof Γ p q),
      Hstar.Observation.Completion.HornCalc.HPred.sem env p ≤ Hstar.Observation.Completion.HornCalc.HPred.sem env q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.HProof.sound
/--
info: 'Hstar.Observation.Completion.HornCalc.HProof.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.HProof.sound
/--
info: Hstar.Observation.Completion.HornCalc.semantic_truth_not_re : ∃ t,
  have w :=
    Hstar.Observation.Completion.inductiveSup Set.univ (Hstar.Observation.Completion.embed (Hstar.Algebra.denote t));
  ∃ f,
    Primrec f ∧
      ¬∃ check,
          PrimrecPred check ∧
            ∀ (n : ℕ),
              w.app
                    (Hstar.Observation.Completion.embed
                      (Hstar.Observation.Completion.Cuts.probe.app (Hstar.PartrecCompiler.num (f n)))) ≠
                  Hstar.Observation.Completion.embed ⊥ ↔
                ∃ s, check (n, s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HornCalc.semantic_truth_not_re
/--
info: 'Hstar.Observation.Completion.HornCalc.semantic_truth_not_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HornCalc.semantic_truth_not_re

/-! ## Hstar.Oracle.HornClosure -/

/--
info: Hstar.Observation.Completion.Horn.closed_iff : ∀ (r : Hstar.Observation.Completion.Horn.Edge → Prop) (p : ℕ → Prop),
  (Hstar.Observation.Completion.Horn.generator r).app (Hstar.Observation.Completion.Horn.table p) ≤
      Hstar.Observation.Completion.Horn.table p ↔
    Hstar.Observation.Completion.Horn.Closed r p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.closed_iff
/--
info: 'Hstar.Observation.Completion.Horn.closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.closed_iff
/--
info: @Hstar.Observation.Completion.Horn.fire_le : ∀ {r : Hstar.Observation.Completion.Horn.Edge → Prop}
  {e : Hstar.Observation.Completion.Horn.Edge},
  r e →
    ∀ {t : Hstar.Observation.Completion},
      (Hstar.Observation.Completion.Horn.generator r).app t ≤ t →
        Hstar.Observation.Completion.Horn.row e.left ≤ t →
          Hstar.Observation.Completion.Horn.row e.right ≤ t → Hstar.Observation.Completion.Horn.row e.out ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.fire_le
/--
info: 'Hstar.Observation.Completion.Horn.fire_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.fire_le
/--
info: Hstar.Observation.Completion.Horn.hull_eq : ∀ (r : Hstar.Observation.Completion.Horn.Edge → Prop) (seed : ℕ),
  Hstar.Observation.Completion.Horn.hull r seed =
    Hstar.Observation.Completion.Horn.table fun n => Nonempty (Hstar.Observation.Completion.Horn.Proof r seed n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.hull_eq
/--
info: 'Hstar.Observation.Completion.Horn.hull_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.hull_eq
/--
info: @Hstar.Observation.Completion.Horn.hull_iff : ∀ {r : Hstar.Observation.Completion.Horn.Edge → Prop} {seed n : ℕ},
  Hstar.Observation.Completion.Horn.row n ≤ Hstar.Observation.Completion.Horn.hull r seed ↔
    Nonempty (Hstar.Observation.Completion.Horn.Proof r seed n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.hull_iff
/--
info: 'Hstar.Observation.Completion.Horn.hull_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.hull_iff
/--
info: @Hstar.Observation.Completion.Horn.hull_le_iff : ∀ {r : Hstar.Observation.Completion.Horn.Edge → Prop} {seed : ℕ}
  (p : ℕ → Prop),
  Hstar.Observation.Completion.Horn.Closed r p →
    (Hstar.Observation.Completion.Horn.hull r seed ≤ Hstar.Observation.Completion.Horn.table p ↔ p seed)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.hull_le_iff
/--
info: 'Hstar.Observation.Completion.Horn.hull_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.hull_le_iff

/-! ## Hstar.Oracle.HornCodes -/

/--
info: @Hstar.Observation.Completion.Horn.Hybrid.quotient_collapse : ∀ {atoms : Hstar.HuffmanCode.CodeShape}
  {q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Horn.Hybrid.Compares (Hstar.Algebra.denote Hstar.Term.identity) atoms q →
    ∀ (x : Hstar.Observation.Completion.Horn.Hybrid.Tree (Hstar.Algebra.denote Hstar.Term.identity) atoms),
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤
        ((Hstar.Observation.Completion.Horn.Hybrid.language (Hstar.Algebra.denote Hstar.Term.identity) atoms).table
              (Hstar.Observation.Completion.Horn.Hybrid.symmetricRow q
                (Hstar.Observation.Completion.Horn.Hybrid.leaf (Hstar.Algebra.denote Hstar.Term.identity) atoms))).app
          (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.quotient_collapse
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.quotient_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.quotient_collapse
/--
info: @Hstar.Observation.Completion.Horn.Hybrid.quotient_pair : ∀ {atoms : Hstar.HuffmanCode.CodeShape}
  {q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Horn.Hybrid.Compares (Hstar.Algebra.denote Hstar.Term.pair) atoms q →
    ∀ (x : Hstar.Observation.Completion.Horn.Hybrid.Tree (Hstar.Algebra.denote Hstar.Term.pair) atoms),
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤
          ((Hstar.Observation.Completion.Horn.Hybrid.language (Hstar.Algebra.denote Hstar.Term.identity) atoms).table
                (Hstar.Observation.Completion.Horn.Hybrid.symmetricRow q
                  (Hstar.Observation.Completion.Horn.Hybrid.leaf (Hstar.Algebra.denote Hstar.Term.pair) atoms))).app
            (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code x)) ↔
        Hstar.HuffmanCode.Val.denote x = ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.quotient_pair
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.quotient_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.quotient_pair
/--
info: @Hstar.Observation.Completion.Horn.Hybrid.same_addresses : ∀ {op : Hstar.Observation.Behavior}
  {atoms : Hstar.HuffmanCode.CodeShape} (new : Hstar.Observation.Behavior)
  (a : Hstar.Observation.Completion.Horn.Hybrid.Tree op atoms),
  ∃ b, Hstar.HuffmanCode.Val.code b = Hstar.HuffmanCode.Val.code a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.same_addresses
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.same_addresses' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.same_addresses
/--
info: Hstar.Observation.Completion.Horn.Hybrid.same_enumerator : ∀ (old new : Hstar.Observation.Behavior)
  (atoms : Hstar.HuffmanCode.CodeShape),
  (Hstar.Observation.Completion.Horn.Hybrid.language old atoms).enum =
    (Hstar.Observation.Completion.Horn.Hybrid.language new atoms).enum
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.same_enumerator
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.same_enumerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.same_enumerator
/--
info: Hstar.Observation.Completion.Horn.Hybrid.same_table : ∀ (old new : Hstar.Observation.Behavior)
  (atoms : Hstar.HuffmanCode.CodeShape) (p : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Horn.Hybrid.language old atoms).table p =
    (Hstar.Observation.Completion.Horn.Hybrid.language new atoms).table p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.same_table
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.same_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.same_table
/--
info: Hstar.Observation.Completion.Horn.Hybrid.structural_leaf : ∀ (op : Hstar.Observation.Behavior)
  (atoms : Hstar.HuffmanCode.CodeShape) (x : Hstar.Observation.Completion.Horn.Hybrid.Tree op atoms),
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤
      ((Hstar.Observation.Completion.Horn.Hybrid.language op atoms).table
            (Hstar.Observation.Completion.Horn.Hybrid.single
              (Hstar.Observation.Completion.Horn.Hybrid.leaf op atoms))).app
        (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code x)) ↔
    Hstar.Observation.Completion.Horn.Hybrid.leaf op atoms = x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Hybrid.structural_leaf
/--
info: 'Hstar.Observation.Completion.Horn.Hybrid.structural_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Hybrid.structural_leaf

/-! ## Hstar.Oracle.HornDetachment -/

/--
info: @Hstar.Observation.Completion.Horn.Language.cut : ∀ {ι : Type} (l : Hstar.Observation.Completion.Horn.Language ι)
  (p : Hstar.Observation.Completion) (a : ι),
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ (l.table p).app (l.key a) →
    (l.table p).comp (l.arrow.app (l.key a)) ≤ l.table p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Language.cut
/--
info: 'Hstar.Observation.Completion.Horn.Language.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Language.cut
/--
info: @Hstar.Observation.Completion.Horn.Language.exact_iff : ∀ {ι : Type} (l : Hstar.Observation.Completion.Horn.Language ι)
  (p : Hstar.Observation.Completion),
  (∀ (a : ι), Hstar.Observation.Completion.Horn.Program.sharp (p.app (l.key a))) →
    ∀ (a : ι),
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ (l.table p).app (l.key a) ↔
        Nonempty (l.Proof p a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Language.exact_iff
/--
info: 'Hstar.Observation.Completion.Horn.Language.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Language.exact_iff
/--
info: @Hstar.Observation.Completion.Horn.Language.transport : ∀ {ι : Type} (l : Hstar.Observation.Completion.Horn.Language ι)
  (p : Hstar.Observation.Completion) (r : ι → ι → Prop),
  (∀ (a b c : ι), r b c → r (l.form a b) (l.form a c)) →
    (∀ (b c : ι),
        r b c →
          Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ p.app (l.key b) →
            Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ p.app (l.key c)) →
      ∀ {b c : ι} (d : l.Proof p b), r b c → Nonempty (l.Proof p c)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Language.transport
/--
info: 'Hstar.Observation.Completion.Horn.Language.transport' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Language.transport
/--
info: @Hstar.Observation.Completion.Horn.detach_le : ∀ {ι : Type} (e : Hstar.Observation.Completion.Horn.Family ι)
  (arrow t u : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Horn.detach e arrow).app t ≤ u ↔
    ∀ (i : ι), (t.app (e.key i)).app (t.comp (arrow.app (e.key i))) ≤ u
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.detach_le
/--
info: 'Hstar.Observation.Completion.Horn.detach_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.detach_le
/--
info: @Hstar.Observation.Completion.Horn.detached : ∀ {ι : Type} {e : Hstar.Observation.Completion.Horn.Family ι}
  {arrow t : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.Horn.detach e arrow).app t ≤ t →
    ∀ (i : ι),
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ t.app (e.key i) →
        t.comp (arrow.app (e.key i)) ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.detached
/--
info: 'Hstar.Observation.Completion.Horn.detached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.detached
/--
info: @Hstar.Observation.Completion.Horn.fixed_detach : ∀ {e arrow t a : Hstar.Observation.Completion},
  ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
            (e.app
              (Hstar.Observation.Completion.Horn.whenAt
                (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
                (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
                      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.b))).comp
                  arrow)))).app
        t =
      t →
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
              (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
          a ≤
        e →
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ t.app a → t.comp (arrow.app a) ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.fixed_detach
/--
info: 'Hstar.Observation.Completion.Horn.fixed_detach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.fixed_detach
/--
info: Hstar.Observation.Completion.Horn.pair_order : ∀ (a b c d : Hstar.Observation.Completion),
  a.pair b ≤ c.pair d ↔ a ≤ c ∧ b ≤ d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.pair_order
/--
info: 'Hstar.Observation.Completion.Horn.pair_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.pair_order

/-! ## Hstar.Oracle.HornDischarge -/

/--
info: @Hstar.Observation.Completion.Horn.Proof.discharge_le : ∀ {r : Hstar.Observation.Completion.Horn.Edge → Prop}
  {seed n : ℕ} (d : Hstar.Observation.Completion.Horn.Proof r seed n),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
      (Hstar.Observation.Completion.Horn.row n) ≤
    Hstar.Observation.Completion.Horn.rules r seed
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Proof.discharge_le
/--
info: 'Hstar.Observation.Completion.Horn.Proof.discharge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Proof.discharge_le
/--
info: Hstar.Observation.Completion.Horn.below_iff : ∀ (f g : Hstar.Observation.Completion),
  f ≤ (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g ↔
    ∀ (t : Hstar.Observation.Completion), g.app t ≤ t → f.app t ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.below_iff
/--
info: 'Hstar.Observation.Completion.Horn.below_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.below_iff
/--
info: Hstar.Observation.Completion.Horn.const_le_iff : ∀ (a b : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app a ≤ b ↔
    a ≤ b.app (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.const_le_iff
/--
info: 'Hstar.Observation.Completion.Horn.const_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.const_le_iff
/--
info: @Hstar.Observation.Completion.Horn.discharge : ∀ {g x f : Hstar.Observation.Completion},
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g).app
            (Hstar.Observation.Completion.embed ⊥)).app
        x →
    Hstar.Observation.Completion.Horn.gate x f ≤
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g →
      f ≤ (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.discharge
/--
info: 'Hstar.Observation.Completion.Horn.discharge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.discharge
/--
info: @Hstar.Observation.Completion.Horn.fact_iff : ∀ {r : Hstar.Observation.Completion.Horn.Edge → Prop} {seed n : ℕ},
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.Horn.row n) ≤
      Hstar.Observation.Completion.Horn.rules r seed ↔
    Nonempty (Hstar.Observation.Completion.Horn.Proof r seed n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.fact_iff
/--
info: 'Hstar.Observation.Completion.Horn.fact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.fact_iff
/--
info: Hstar.Observation.Completion.Horn.seeded_iff : ∀ (g b f : Hstar.Observation.Completion),
  f ≤ Hstar.Observation.Completion.Horn.theory g b ↔
    ∀ (t : Hstar.Observation.Completion), b ≤ t → g.app t ≤ t → f.app t ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.seeded_iff
/--
info: 'Hstar.Observation.Completion.Horn.seeded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.seeded_iff
/--
info: Hstar.Observation.Completion.Horn.theory_bot : ∀ (g b : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Horn.theory g b).app (Hstar.Observation.Completion.embed ⊥) =
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g).app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.theory_bot
/--
info: 'Hstar.Observation.Completion.Horn.theory_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.theory_bot
/--
info: @Hstar.Power.query_le : ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Power.query p ≤
    Hstar.Observation.Completion.Horn.rules Hstar.Observation.Completion.Cut.edges
      (Hstar.Observation.Completion.Cut.idx Hstar.Observation.Completion.Cut.Fact.unit)
-/
#guard_msgs in
#check @Hstar.Power.query_le
/--
info: 'Hstar.Power.query_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.query_le
/--
info: Hstar.Power.query_sound : ∀ (p : Hstar.Power.Pred []),
  Hstar.Power.query p ≤
      Hstar.Observation.Completion.Horn.rules Hstar.Observation.Completion.Cut.edges
        (Hstar.Observation.Completion.Cut.idx Hstar.Observation.Completion.Cut.Fact.unit) →
    Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.query_sound
/--
info: 'Hstar.Power.query_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.query_sound

/-! ## Hstar.Oracle.HornFamilies -/

/--
info: @Hstar.Observation.Completion.Horn.Program.exact_hit : ∀ {α β : Type}
  (p : Hstar.Observation.Completion.Horn.Program α β),
  p.Sharp →
    ∀ (x : Hstar.Observation.Completion),
      p.SharpAt x →
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ p.T.app x ↔
          Nonempty (p.Proof x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Program.exact_hit
/--
info: 'Hstar.Observation.Completion.Horn.Program.exact_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Program.exact_hit
/--
info: @Hstar.Observation.Completion.Horn.Program.exact_table : ∀ {α β : Type}
  (p : Hstar.Observation.Completion.Horn.Program α β), p.Sharp → p.T = p.bound
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Program.exact_table
/--
info: 'Hstar.Observation.Completion.Horn.Program.exact_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Program.exact_table
/--
info: @Hstar.Observation.Completion.Horn.Program.fact_le : ∀ {α β : Type} (p : Hstar.Observation.Completion.Horn.Program α β)
  (i : α),
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ≤ p.flag i →
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app (p.source i) ≤ p.D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Program.fact_le
/--
info: 'Hstar.Observation.Completion.Horn.Program.fact_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Program.fact_le
/--
info: @Hstar.Observation.Completion.Horn.Program.rule_le : ∀ {α β : Type} (p : Hstar.Observation.Completion.Horn.Program α β)
  (j : β),
  Hstar.Observation.Completion.Horn.gate (p.lhs j)
      (Hstar.Observation.Completion.Horn.gate (p.rhs j)
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app (p.result j))) ≤
    p.D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.Program.rule_le
/--
info: 'Hstar.Observation.Completion.Horn.Program.rule_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.Program.rule_le
/--
info: Hstar.Observation.Completion.Horn.admissible_iff : ∀ (f z : Hstar.Observation.Completion),
  Hstar.Observation.Completion.A.app f ≤ z ↔
    ∀ (r s : Hstar.Observation.Completion),
      r.comp s ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) → (f.app r).app s ≤ z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.admissible_iff
/--
info: 'Hstar.Observation.Completion.Horn.admissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.admissible_iff
/--
info: @Hstar.Observation.Completion.Horn.clauses_le : ∀ {ι : Type} (e : Hstar.Observation.Completion.Horn.Family ι)
  (d x y z u : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Horn.clauses e d x y z ≤ u ↔
    ∀ (i : ι),
      Hstar.Observation.Completion.Horn.gate (x.app (e.key i))
          (Hstar.Observation.Completion.Horn.gate (y.app (e.key i))
            ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app (d.app (z.app (e.key i))))) ≤
        u
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.clauses_le
/--
info: 'Hstar.Observation.Completion.Horn.clauses_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.clauses_le
/--
info: Hstar.Observation.Completion.Horn.pair_le_iff : ∀ (r s : Hstar.Observation.Completion),
  r.pair s ≤ Hstar.Observation.Completion.A ↔
    r.comp s ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.pair_le_iff
/--
info: 'Hstar.Observation.Completion.Horn.pair_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.pair_le_iff

/-! ## Hstar.Oracle.HornProgram -/

/--
info: @Hstar.Observation.Completion.Horn.stream_generator : ∀ {c : Nat.Partrec.Code}
  {f : ℕ → Hstar.Observation.Completion.Horn.Edge},
  Hstar.Observation.Completion.Horn.Enumerates c f →
    Hstar.Observation.Completion.embed (Hstar.QLess.Trees.rows.app (Hstar.Observation.Completion.Horn.stream c)) =
      Hstar.Observation.Completion.Horn.generator (Set.range f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.stream_generator
/--
info: 'Hstar.Observation.Completion.Horn.stream_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.stream_generator

/-! ## Hstar.Oracle.HornZeros -/

/--
info: Hstar.Observation.Completion.Horn.const_pair_iff : ∀ (h x : Hstar.Observation.Completion),
  h.pair ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app x) ≤
      Hstar.Observation.Completion.A ↔
    h.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.const_pair_iff
/--
info: 'Hstar.Observation.Completion.Horn.const_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.const_pair_iff
/--
info: Hstar.Observation.Completion.Horn.order_pair_iff : ∀ (x y : Hstar.Observation.Completion),
  y.annihilator.pair x ≤
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs) ↔
    x ≤ y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.order_pair_iff
/--
info: 'Hstar.Observation.Completion.Horn.order_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.order_pair_iff
/--
info: Hstar.Observation.Completion.Horn.zero_pair_iff : ∀ (h x : Hstar.Observation.Completion),
  h.pair x ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs) ↔
    h.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.zero_pair_iff
/--
info: 'Hstar.Observation.Completion.Horn.zero_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.zero_pair_iff
/--
info: Hstar.Observation.Completion.Horn.zero_schema : ∀ (f g : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app f ≤
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app g ↔
    ∀ (h x : Hstar.Observation.Completion),
      h.app x = Hstar.Observation.Completion.embed ⊥ →
        ∀ (t : Hstar.Observation.Completion), g.app t ≤ t → ((f.app h).app x).app t ≤ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Horn.zero_schema
/--
info: 'Hstar.Observation.Completion.Horn.zero_schema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Horn.zero_schema

/-! ## Hstar.Oracle.HuffmanCode -/

/--
info: Hstar.HuffmanCode.eval_inr_literal : ∀ (l : Hstar.HuffmanCode.CodeShape) (n : ℕ)
  (basis : Hstar.Oracle.BohmSeparation.LiteralBasis n) (x : Hstar.Observation.Behavior),
  (Hstar.HuffmanCode.eval (l.sum (Hstar.HuffmanCode.CodeShape.literal n basis))).app x.inr = x
-/
#guard_msgs in
#check @Hstar.HuffmanCode.eval_inr_literal
/--
info: 'Hstar.HuffmanCode.eval_inr_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.HuffmanCode.eval_inr_literal
/--
info: Hstar.HuffmanCode.not_inl_top_le_CODES : ∀ (l1 l2 r : Hstar.HuffmanCode.CodeShape),
  ¬TOP.inl ≤ Hstar.HuffmanCode.CODES ((l1.sum l2).sum r)
-/
#guard_msgs in
#check @Hstar.HuffmanCode.not_inl_top_le_CODES
/--
info: 'Hstar.HuffmanCode.not_inl_top_le_CODES' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.HuffmanCode.not_inl_top_le_CODES
/--
info: Hstar.HuffmanCode.not_inr_top_le_CODES : ∀ (l : Hstar.HuffmanCode.CodeShape) (n : ℕ)
  (basis : Hstar.Oracle.BohmSeparation.LiteralBasis n),
  ¬TOP ≤ Hstar.Oracle.BohmSeparation.basisJoin basis →
    ¬TOP.inr ≤ Hstar.HuffmanCode.CODES (l.sum (Hstar.HuffmanCode.CodeShape.literal n basis))
-/
#guard_msgs in
#check @Hstar.HuffmanCode.not_inr_top_le_CODES
/--
info: 'Hstar.HuffmanCode.not_inr_top_le_CODES' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.HuffmanCode.not_inr_top_le_CODES
/--
info: @Hstar.HuffmanCode.val_code_le_CODES : ∀ {root : Hstar.HuffmanCode.CodeShape} (t : Hstar.HuffmanCode.CodeTerm root),
  Hstar.HuffmanCode.Val.code t ≤ Hstar.HuffmanCode.CODES root
-/
#guard_msgs in
#check @Hstar.HuffmanCode.val_code_le_CODES
/--
info: 'Hstar.HuffmanCode.val_code_le_CODES' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.HuffmanCode.val_code_le_CODES

/-! ## Hstar.Oracle.HybridQLess -/

/--
info: Hstar.Oracle.HybridQLess.oless_eval : ∀ (l r : Hstar.HuffmanCode.CodeShape)
  (a m : Hstar.HuffmanCode.CodeTerm (l.sum r)),
  ((Hstar.Oracle.HybridQLess.OLESS (l.sum r)).app
          (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code a))).app
      (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.code m)) =
    Hstar.QLess.verdict
      (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.denote a) ≤
        (Hstar.Observation.Completion.embed (Hstar.HuffmanCode.Val.denote m)).app
          (Hstar.Oracle.HybridQLess.OLESS (l.sum r)))
-/
#guard_msgs in
#check @Hstar.Oracle.HybridQLess.oless_eval
/--
info: 'Hstar.Oracle.HybridQLess.oless_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.HybridQLess.oless_eval

/-! ## Hstar.Oracle.HyperarithmeticalSupport -/

/--
info: @Hstar.QLess.ComputesPredicate.support : ∀ {t : Hstar.Term} {P : ℕ → Prop},
  Hstar.QLess.ComputesPredicate t P →
    ∃ S ⊆ Hstar.QLess.Trees.tableIndex,
      (Hstar.EffectiveHierarchy.Hyperarithmetical fun x => x ∈ S) ∧
        ∀ (n : ℕ),
          Hstar.QLess.sem {p | Hstar.QLess.pairIndex p ∈ S} (t.app (Hstar.PartrecCompiler.numTerm n)) =
            Hstar.QLess.sem Hstar.QLess.qlessTable (t.app (Hstar.PartrecCompiler.numTerm n))
-/
#guard_msgs in
#check @Hstar.QLess.ComputesPredicate.support
/--
info: 'Hstar.QLess.ComputesPredicate.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.ComputesPredicate.support
/--
info: @Hstar.QLess.comparison_support : ∀ {α : Type} [inst : Primcodable α] [Inhabited α] {a m : α → Hstar.Term},
  (Primrec fun i => Hstar.PartrecCompiler.encodeTerm (a i)) →
    (Primrec fun i => Hstar.PartrecCompiler.encodeTerm (m i)) →
      ∀ {skip : α → Prop},
        Hstar.EffectiveHierarchy.Positive skip →
          (∀ (i : α),
              skip i ∨
                Hstar.Observation.Completion.embed (Hstar.Algebra.denote (a i)) ≤
                  Hstar.QLess.sem Hstar.QLess.qlessTable (m i)) →
            ∃ S ⊆ Hstar.QLess.Trees.tableIndex,
              (Hstar.EffectiveHierarchy.Hyperarithmetical fun x => x ∈ S) ∧
                ∀ (i : α),
                  skip i ∨
                    Hstar.Observation.Completion.embed (Hstar.Algebra.denote (a i)) ≤
                      Hstar.QLess.sem {p | Hstar.QLess.pairIndex p ∈ S} (m i)
-/
#guard_msgs in
#check @Hstar.QLess.comparison_support
/--
info: 'Hstar.QLess.comparison_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.comparison_support
/--
info: @Hstar.QLess.contains_of_preserves_true : ∀ {R : Hstar.QLess.Table},
  (∀ (t : Hstar.Term),
      (Hstar.QLess.ComputesPredicate t fun x => True) →
        Hstar.QLess.sem R (t.app (Hstar.PartrecCompiler.numTerm 0)) =
          Hstar.QLess.sem Hstar.QLess.qlessTable (t.app (Hstar.PartrecCompiler.numTerm 0))) →
    Hstar.QLess.qlessTable ⊆ R
-/
#guard_msgs in
#check @Hstar.QLess.contains_of_preserves_true
/--
info: 'Hstar.QLess.contains_of_preserves_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.contains_of_preserves_true
/--
info: Hstar.QLess.no_uniform_support : ¬∃ S ⊆ Hstar.QLess.Trees.tableIndex,
    (Hstar.EffectiveHierarchy.Hyperarithmetical fun x => x ∈ S) ∧
      ∀ (t : Hstar.Term),
        (Hstar.QLess.ComputesPredicate t fun x => True) →
          Hstar.QLess.sem {p | Hstar.QLess.pairIndex p ∈ S} (t.app (Hstar.PartrecCompiler.numTerm 0)) =
            Hstar.QLess.sem Hstar.QLess.qlessTable (t.app (Hstar.PartrecCompiler.numTerm 0))
-/
#guard_msgs in
#check @Hstar.QLess.no_uniform_support
/--
info: 'Hstar.QLess.no_uniform_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.no_uniform_support
/--
info: Hstar.QLess.tableIndex_not_hyperarithmetical : ¬Hstar.EffectiveHierarchy.Hyperarithmetical fun x =>
    x ∈ Hstar.QLess.Trees.tableIndex
-/
#guard_msgs in
#check @Hstar.QLess.tableIndex_not_hyperarithmetical
/--
info: 'Hstar.QLess.tableIndex_not_hyperarithmetical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.tableIndex_not_hyperarithmetical

/-! ## Hstar.Oracle.Induction -/

/--
info: @Hstar.Observation.Completion.Additive.acceleration : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    Hstar.Observation.Completion.inductiveSup Set.univ
        (f.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f)) =
      Hstar.Observation.Completion.inductiveSup Set.univ f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.acceleration
/--
info: 'Hstar.Observation.Completion.Additive.acceleration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.acceleration
/--
info: @Hstar.Observation.Completion.Additive.simulation : ∀ {f g f' g' h k : Hstar.Observation.Completion},
  h.Additive → f'.comp h ≤ k.comp f → k.comp g ≤ g'.comp h → h.app (f.covariantSup g) ≤ f'.covariantSup g'
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.simulation
/--
info: 'Hstar.Observation.Completion.Additive.simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.simulation
/--
info: @Hstar.Observation.Completion.Additive.simulation_closure : ∀ {f g h : Hstar.Observation.Completion},
  f.Additive →
    h.Additive →
      g.comp h ≤
          h.comp (f.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f)) →
        h.app (Hstar.Observation.Completion.inductiveSup Set.univ f) ≤
          Hstar.Observation.Completion.inductiveSup Set.univ g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.simulation_closure
/--
info: 'Hstar.Observation.Completion.Additive.simulation_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.simulation_closure
/--
info: @Hstar.Observation.Completion.Additive.test_iff : ∀ {f : Hstar.Observation.Completion},
  f.Additive →
    ∀ (g x : Hstar.Observation.Completion),
      x ≤ f.covariantSup g ↔
        ∀ (k : Hstar.Observation.Completion),
          k.Additive → k.comp g ≤ k.comp f → k.app (f.app x) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.test_iff
/--
info: 'Hstar.Observation.Completion.Additive.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.test_iff
/--
info: Hstar.Observation.Completion.covariantSup_horn_iff : ∀ (f g w : Hstar.Observation.Completion),
  w = f.covariantSup g ↔
    (∀ (y : Hstar.Observation.Completion), f.app y ≤ g.app w → y ≤ w) ∧
      ∀ (h k : Hstar.Observation.Completion),
        h.Additive → h ≤ k.comp f → k.comp g ≤ h → h.app w = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.covariantSup_horn_iff
/--
info: 'Hstar.Observation.Completion.covariantSup_horn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.covariantSup_horn_iff
/--
info: Hstar.Observation.Completion.inductiveSup_test_iff : ∀ (f x : Hstar.Observation.Completion),
  x ≤ Hstar.Observation.Completion.inductiveSup Set.univ f ↔
    ∀ (h : Hstar.Observation.Completion), h.Additive → h ≤ h.comp f → h.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.inductiveSup_test_iff
/--
info: 'Hstar.Observation.Completion.inductiveSup_test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.inductiveSup_test_iff

/-! ## Hstar.Oracle.InductionAlgebra -/

/--
info: @Hstar.Observation.Completion.Kernel.Total.down : ∀ {f g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total g → f ≤ g → Hstar.Observation.Completion.Kernel.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.down
/--
info: 'Hstar.Observation.Completion.Kernel.Total.down' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.down
/--
info: @Hstar.Observation.Completion.Kernel.Total.rotate : ∀ {f g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.product g f) →
    (Hstar.Observation.Completion.Kernel.step f).app (Hstar.Observation.Completion.embed ⊥) =
        Hstar.Observation.Completion.Kernel.project.app (Hstar.Observation.Completion.embed ⊥) →
      Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.product f g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.rotate
/--
info: 'Hstar.Observation.Completion.Kernel.Total.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.rotate
/--
info: @Hstar.Observation.Completion.Kernel.Total.simulate : ∀ {f g r l : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total g →
    (Hstar.Observation.Completion.Kernel.step r).comp (Hstar.Observation.Completion.Kernel.step f) ≤
        (Hstar.Observation.Completion.Kernel.step g).comp (Hstar.Observation.Completion.Kernel.step r) →
      Hstar.Observation.Completion.Kernel.project ≤
          (Hstar.Observation.Completion.Kernel.step l).comp (Hstar.Observation.Completion.Kernel.step r) →
        (Hstar.Observation.Completion.Kernel.step l).app (Hstar.Observation.Completion.embed ⊥) =
            Hstar.Observation.Completion.Kernel.project.app (Hstar.Observation.Completion.embed ⊥) →
          Hstar.Observation.Completion.Kernel.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.simulate
/--
info: 'Hstar.Observation.Completion.Kernel.Total.simulate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.simulate
/--
info: Hstar.Observation.Completion.Kernel.total_square : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.product f f) ↔
    Hstar.Observation.Completion.Kernel.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.total_square
/--
info: 'Hstar.Observation.Completion.Kernel.total_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.total_square

/-! ## Hstar.Oracle.InductionBoundary -/

/--
info: Hstar.Observation.Completion.Kernel.no_uniform_induction : (¬∃ f,
      ∀ (x : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Reflection.NoRoot x ↔ Hstar.Observation.Completion.Kernel.Total (f.app x)) ∧
  ¬∃ f,
      ∀ (x : Hstar.Observation.Completion),
        ¬Hstar.Observation.Completion.Reflection.NoRoot x ↔ Hstar.Observation.Completion.Kernel.Total (f.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_uniform_induction
/--
info: 'Hstar.Observation.Completion.Kernel.no_uniform_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_uniform_induction

/-! ## Hstar.Oracle.InductionLimits -/

/--
info: Hstar.Observation.Completion.Reach.pure_tests_incomplete : ∃ f x,
  (Hstar.Observation.Completion.embed f).Additive ∧
    ¬Hstar.Observation.Completion.embed x ≤
          Hstar.Observation.Completion.inductiveSup Set.univ (Hstar.Observation.Completion.embed f) ∧
      ∀ (h : Hstar.Observation.Behavior),
        (Hstar.Observation.Completion.embed h).Additive →
          Hstar.Observation.Completion.embed h ≤
              (Hstar.Observation.Completion.embed h).comp (Hstar.Observation.Completion.embed f) →
            h.app x = ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.pure_tests_incomplete
/--
info: 'Hstar.Observation.Completion.Reach.pure_tests_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.pure_tests_incomplete

/-! ## Hstar.Oracle.InductiveLimit -/

/--
info: Hstar.Observation.Completion.StreamOrder.later_finite : ∃ t,
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote t) = Hstar.Observation.Completion.StreamOrder.later
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.later_finite
/--
info: 'Hstar.Observation.Completion.StreamOrder.later_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.later_finite
/--
info: @Hstar.Observation.Completion.StreamOrder.later_total : ∀ {s : ℕ → Bool} {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Names Hstar.Observation.Completion.StreamOrder.bit s x →
    (s ∈ Hstar.Observation.Completion.StreamOrder.recurringᶜ ↔
      OrderHom.lfp
          (Hstar.Observation.Completion.Kernel.operator (Hstar.Observation.Completion.StreamOrder.later.app x)) =
        Set.univ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.later_total
/--
info: 'Hstar.Observation.Completion.StreamOrder.later_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.later_total
/--
info: Hstar.Observation.Completion.StreamOrder.no_least_program : ¬∃ u,
    ∀ (f : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Kernel.extent (u.app f) =
        OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.no_least_program
/--
info: 'Hstar.Observation.Completion.StreamOrder.no_least_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.no_least_program
/--
info: Hstar.Observation.Completion.StreamOrder.no_total_order : ¬∃ a b,
    ∀ (f : Hstar.Observation.Completion),
      OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f) = Set.univ ↔ a.app f ≤ b.app f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.no_total_order
/--
info: 'Hstar.Observation.Completion.StreamOrder.no_total_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.no_total_order

/-! ## Hstar.Oracle.InductiveReflection -/

/--
info: Hstar.Observation.Completion.Kernel.greatest_at : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.greatest.app f =
    Hstar.Observation.Completion.Kernel.reprSet (OrderHom.gfp (Hstar.Observation.Completion.Kernel.operator f))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.greatest_at
/--
info: 'Hstar.Observation.Completion.Kernel.greatest_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.greatest_at
/--
info: Hstar.Observation.Completion.Kernel.induction_iff : ∀ (f p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.NoRoot (Hstar.Observation.Completion.Kernel.inductionTest f p) ↔
    Hstar.Observation.Completion.Kernel.extent p ⊆ OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.induction_iff
/--
info: 'Hstar.Observation.Completion.Kernel.induction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.induction_iff
/--
info: Hstar.Observation.Completion.Kernel.least_exists : ∀ (f : Hstar.Observation.Completion),
  ∃ p,
    Hstar.Observation.Completion.Kernel.project.app p ≤ (Hstar.Observation.Completion.Kernel.step f).app p ∧
      Hstar.Observation.Completion.Reflection.NoRoot (Hstar.Observation.Completion.Kernel.inductionTest f p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.least_exists
/--
info: 'Hstar.Observation.Completion.Kernel.least_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.least_exists
/--
info: Hstar.Observation.Completion.Kernel.least_iff : ∀ (f p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.extent p = OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f) ↔
    Hstar.Observation.Completion.Kernel.project.app p ≤ (Hstar.Observation.Completion.Kernel.step f).app p ∧
      Hstar.Observation.Completion.Reflection.NoRoot (Hstar.Observation.Completion.Kernel.inductionTest f p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.least_iff
/--
info: 'Hstar.Observation.Completion.Kernel.least_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.least_iff
/--
info: Hstar.Observation.Completion.Kernel.operator_iff : ∀ (F : Set ℕ →o Set ℕ),
  (∃ f, Hstar.Observation.Completion.Kernel.operator f = F) ↔
    ∀ (n : ℕ), Hstar.Observation.Completion.Kernel.Row fun X => n ∈ F X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.operator_iff
/--
info: 'Hstar.Observation.Completion.Kernel.operator_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.operator_iff

/-! ## Hstar.Oracle.InductiveStreams -/

/--
info: @Hstar.Observation.Completion.StreamOrder.byInduction_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  {P : Set (ℕ → α)} [inst : TopologicalSpace α] [DiscreteTopology α] [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.ByInduction a P ↔ MeasureTheory.AnalyticSet Pᶜ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.byInduction_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.byInduction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.byInduction_iff
/--
info: @Hstar.Observation.Completion.StreamOrder.induction_iff_reflection : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  {P : Set (ℕ → α)} [inst : TopologicalSpace α] [DiscreteTopology α] [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.ByInduction a P ↔ Hstar.Observation.Completion.StreamOrder.Reflected a P)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.induction_iff_reflection
/--
info: 'Hstar.Observation.Completion.StreamOrder.induction_iff_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.induction_iff_reflection
/--
info: Hstar.Observation.Completion.StreamOrder.totalTest_at : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.NoRoot (Hstar.Observation.Completion.StreamOrder.totalTest.app f) ↔
    OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f) = Set.univ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.totalTest_at
/--
info: 'Hstar.Observation.Completion.StreamOrder.totalTest_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.totalTest_at

/-! ## Hstar.Oracle.InductiveSup -/

/--
info: @Hstar.Observation.Completion.Cuts.inductive_probe : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ {s : Set Hstar.Observation.Completion},
      Hstar.Observation.Completion.allPairs ⊆ s →
        ∀ (n : ℕ),
          (Hstar.Observation.Completion.inductiveSup s
                    (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Cuts.premises e))).app
                (Hstar.Observation.Completion.embed
                  (Hstar.Observation.Completion.Cuts.probe.app (Hstar.PartrecCompiler.num n))) ≠
              Hstar.Observation.Completion.embed ⊥ ↔
            Acc r n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.inductive_probe
/--
info: 'Hstar.Observation.Completion.Cuts.inductive_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.inductive_probe
/--
info: @Hstar.Observation.Completion.Cuts.ruleStep_probe : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ {s : Set Hstar.Observation.Completion},
      Hstar.Observation.Completion.allPairs ⊆ s →
        ∀ (z : Hstar.Observation.Completion) (n : ℕ),
          (Hstar.Observation.Completion.ruleStep s
                    (Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Cuts.premises e)) z).app
                (Hstar.Observation.Completion.embed
                  (Hstar.Observation.Completion.Cuts.probe.app (Hstar.PartrecCompiler.num n))) ≠
              Hstar.Observation.Completion.embed ⊥ ↔
            ∀ (i : ℕ), r i n → Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Cuts.token i) ≤ z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cuts.ruleStep_probe
/--
info: 'Hstar.Observation.Completion.Cuts.ruleStep_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cuts.ruleStep_probe
/--
info: Hstar.Observation.Completion.inductivePairs_eq : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.inductiveSup Hstar.Observation.Completion.allPairs f =
    sSup
      {y |
        ∃ p q,
          y = p.pair q ∧
            ∀ (x : Hstar.Observation.Completion),
              Hstar.Observation.Completion.InductiveBound Hstar.Observation.Completion.allPairs f x → f.app y ≤ x}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.inductivePairs_eq
/--
info: 'Hstar.Observation.Completion.inductivePairs_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.inductivePairs_eq
/--
info: Hstar.Observation.Completion.inductiveSup_eq : ∀ (s : Set Hstar.Observation.Completion)
  (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.inductiveSup s f =
    sSup {y | y ∈ s ∧ f.app y ≤ Hstar.Observation.Completion.inductiveSup s f}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.inductiveSup_eq
/--
info: 'Hstar.Observation.Completion.inductiveSup_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.inductiveSup_eq
/--
info: Hstar.Observation.Completion.inductiveSup_hard : ∃ t,
  ∀ (s : Set Hstar.Observation.Completion),
    Hstar.Observation.Completion.allPairs ⊆ s →
      have w :=
        Hstar.Observation.Completion.inductiveSup s (Hstar.Observation.Completion.embed (Hstar.Algebra.denote t));
      (∀ (p : ℕ → Prop), Hstar.EffectiveHierarchy.Coanalytic p → w.Detects p) ∧
        ∀ (b : Hstar.Observation.Behavior), w ≠ Hstar.Observation.Completion.embed b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.inductiveSup_hard
/--
info: 'Hstar.Observation.Completion.inductiveSup_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.inductiveSup_hard

/-! ## Hstar.Oracle.InsertionEquality -/

/--
info: @Hstar.Observation.Completion.Insertion.equal_signal : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : A.Nodes),
  Hstar.Observation.Completion.Insertion.Signals ((Hstar.Observation.Completion.Insertion.equal.app ↑x).app ↑y)
    (Hstar.Observation.Completion.Insertion.obj x = Hstar.Observation.Completion.Insertion.obj y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.equal_signal
/--
info: 'Hstar.Observation.Completion.Insertion.equal_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.equal_signal

/-! ## Hstar.Oracle.InsertionPrograms -/

/--
info: @Hstar.Observation.Completion.Insertion.present_eq : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : A.Nodes),
  (Hstar.Observation.Completion.Insertion.present A).app ↑x =
      (Hstar.Observation.Completion.Insertion.present A).app ↑y ↔
    Hstar.Observation.Completion.Insertion.obj x = Hstar.Observation.Completion.Insertion.obj y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.present_eq
/--
info: 'Hstar.Observation.Completion.Insertion.present_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.present_eq
/--
info: @Hstar.Observation.Completion.Insertion.spells_sets : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    (d.trees.quotient Hstar.Observation.Completion.Insertion.equalTerm).Spells
      (Hstar.Observation.Completion.Insertion.sets A)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.spells_sets
/--
info: 'Hstar.Observation.Completion.Insertion.spells_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.spells_sets
/--
info: Hstar.Observation.Completion.Insertion.value_equal : Hstar.Observation.Completion.DataTerms.value
    Hstar.Observation.Completion.Insertion.equalTerm =
  Hstar.Observation.Completion.Insertion.equal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_equal
/--
info: 'Hstar.Observation.Completion.Insertion.value_equal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_equal
/--
info: @Hstar.Observation.Completion.Insertion.value_present : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value (d.trees.collapse Hstar.Observation.Completion.Insertion.equalTerm) =
      Hstar.Observation.Completion.Insertion.present A
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_present
/--
info: 'Hstar.Observation.Completion.Insertion.value_present' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_present

/-! ## Hstar.Oracle.InsertionSets -/

/--
info: @Hstar.Observation.Completion.Insertion.add_comm : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y z : A.Nodes),
  Hstar.Observation.Completion.Insertion.obj
      (Hstar.Observation.Completion.Insertion.add x (Hstar.Observation.Completion.Insertion.add y z)) =
    Hstar.Observation.Completion.Insertion.obj
      (Hstar.Observation.Completion.Insertion.add y (Hstar.Observation.Completion.Insertion.add x z))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.add_comm
/--
info: 'Hstar.Observation.Completion.Insertion.add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.add_comm
/--
info: @Hstar.Observation.Completion.Insertion.add_idem : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : A.Nodes),
  Hstar.Observation.Completion.Insertion.obj
      (Hstar.Observation.Completion.Insertion.add x (Hstar.Observation.Completion.Insertion.add x y)) =
    Hstar.Observation.Completion.Insertion.obj (Hstar.Observation.Completion.Insertion.add x y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.add_idem
/--
info: 'Hstar.Observation.Completion.Insertion.add_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.add_idem
/--
info: @Hstar.Observation.Completion.Insertion.equality_check : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : A.Nodes),
  Hstar.Observation.Completion.Insertion.obj x = Hstar.Observation.Completion.Insertion.obj y ↔
    ∃ p,
      (Hstar.Observation.Completion.Matching.lhs A.trees A.trees (Hstar.Observation.Completion.Insertion.edge A)
                (Hstar.Observation.Completion.Insertion.edge A)).app
            p ≤
          (Hstar.Observation.Completion.Matching.rhs A.trees A.trees (Hstar.Observation.Completion.Insertion.edge A)
                (Hstar.Observation.Completion.Insertion.edge A)).app
            p ∧
        p.app ((↑x).pair ↑y) ≠ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.equality_check
/--
info: 'Hstar.Observation.Completion.Insertion.equality_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.equality_check
/--
info: @Hstar.Observation.Completion.Insertion.extension : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (i : α) (s : Set (Hstar.Observation.Completion.Insertion.Universe A)),
  (∃ x, Hstar.Observation.Completion.Insertion.members x = s) ↔ s.Finite
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.extension
/--
info: 'Hstar.Observation.Completion.Insertion.extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.extension
/--
info: @Hstar.Observation.Completion.Insertion.foundation : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (P : Hstar.Observation.Completion.Insertion.Universe A → Prop),
  (∀ (x : Hstar.Observation.Completion.Insertion.Universe A),
      (∀ y ∈ Hstar.Observation.Completion.Insertion.members x, P y) → P x) →
    ∀ (x : Hstar.Observation.Completion.Insertion.Universe A), P x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.foundation
/--
info: 'Hstar.Observation.Completion.Insertion.foundation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.foundation
/--
info: @Hstar.Observation.Completion.Insertion.power : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α} (i : α)
  (x : Hstar.Observation.Completion.Insertion.Universe A),
  ∃ y,
    Hstar.Observation.Completion.Insertion.members y =
      {z | Hstar.Observation.Completion.Insertion.members z ⊆ Hstar.Observation.Completion.Insertion.members x}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.power
/--
info: 'Hstar.Observation.Completion.Insertion.power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.power
/--
info: @Hstar.Observation.Completion.Insertion.replacement : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (i : α) (x : Hstar.Observation.Completion.Insertion.Universe A)
  (f : Hstar.Observation.Completion.Insertion.Universe A → Hstar.Observation.Completion.Insertion.Universe A),
  ∃ y, Hstar.Observation.Completion.Insertion.members y = f '' Hstar.Observation.Completion.Insertion.members x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.replacement
/--
info: 'Hstar.Observation.Completion.Insertion.replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.replacement

/-! ## Hstar.Oracle.InsertionTerms -/

/--
info: @Hstar.Observation.Completion.Insertion.distinguish_at : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    ∀ {x y : A.Nodes} {u v : Hstar.Term},
      Hstar.Observation.Completion.DataTerms.value u = ↑x →
        Hstar.Observation.Completion.DataTerms.value v = ↑y →
          (Hstar.Observation.Completion.Reflection.NoRoot
              (Hstar.Observation.Completion.DataTerms.value
                (Hstar.Observation.Completion.Insertion.distinguish d u v)) ↔
            Hstar.Observation.Completion.Insertion.obj x ≠ Hstar.Observation.Completion.Insertion.obj y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.distinguish_at
/--
info: 'Hstar.Observation.Completion.Insertion.distinguish_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.distinguish_at
/--
info: @Hstar.Observation.Completion.Insertion.reflected_equality : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {M : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
      A.Inside M →
        ∃ p,
          M p ∧
            ∀ (x y : A.Nodes),
              p.app ((↑x).pair ↑y) ≠ Hstar.Observation.Completion.embed ⊥ ↔
                Hstar.Observation.Completion.Insertion.obj x = Hstar.Observation.Completion.Insertion.obj y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.reflected_equality
/--
info: 'Hstar.Observation.Completion.Insertion.reflected_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.reflected_equality
/--
info: @Hstar.Observation.Completion.Insertion.spell : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α},
  (∀ (i : α), ∃ t, Hstar.Observation.Completion.DataTerms.value t = A.point i) →
    ∀ (x : A.Nodes), ∃ t, Hstar.Observation.Completion.DataTerms.value t = ↑x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.spell
/--
info: 'Hstar.Observation.Completion.Insertion.spell' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.spell

/-! ## Hstar.Oracle.InsertionUnique -/

/--
info: @Hstar.Observation.Completion.Insertion.compare_seeded : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α),
  (A.trees.restrict.comp Hstar.Observation.Completion.Insertion.compareStep).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.compare_seeded
/--
info: 'Hstar.Observation.Completion.Insertion.compare_seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.compare_seeded
/--
info: @Hstar.Observation.Completion.Insertion.compare_unique : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  {r : Hstar.Observation.Completion},
  (∀ (x : A.Nodes), (Hstar.Observation.Completion.Insertion.compareStep.app r).app ↑x = r.app ↑x) →
    ∀ (x : A.Nodes), r.app ↑x = Hstar.Observation.Completion.Insertion.equal.app ↑x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.compare_unique
/--
info: 'Hstar.Observation.Completion.Insertion.compare_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.compare_unique
/--
info: @Hstar.Observation.Completion.Insertion.member_seeded : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.DataEnum.body A.trees.enum (Hstar.Observation.Completion.Insertion.edge A) f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.member_seeded
/--
info: 'Hstar.Observation.Completion.Insertion.member_seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.member_seeded

/-! ## Hstar.Oracle.InternalAdjoints -/

/--
info: Hstar.Observation.Completion.Kernel.invariant_residual : ∀ (f q z : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.invBinder f q ≤ z ↔
    q ≤
      Hstar.Observation.Completion.Kernel.ceiling
        (Hstar.Observation.Completion.Kernel.mask
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f))
        z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.invariant_residual
/--
info: 'Hstar.Observation.Completion.Kernel.invariant_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.invariant_residual
/--
info: Hstar.Observation.Completion.Kernel.invariant_section : ∀ (f z : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.invBinder f
      (Hstar.Observation.Completion.Kernel.ceiling
        (Hstar.Observation.Completion.Kernel.mask
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f))
        z) =
    z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.invariant_section
/--
info: 'Hstar.Observation.Completion.Kernel.invariant_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.invariant_section
/--
info: Hstar.Observation.Completion.Kernel.no_div_right_adjoint : ¬∃ r,
    ∀ (f g : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp f ≤ g ↔ f ≤ r.app g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_div_right_adjoint
/--
info: 'Hstar.Observation.Completion.Kernel.no_div_right_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_div_right_adjoint
/--
info: Hstar.Observation.Completion.Kernel.no_search_right_adjoint : ∃ s,
  ¬∃ r, ∀ (f g : Hstar.Observation.Completion), Hstar.Observation.Completion.Orbit.search s f ≤ g ↔ f ≤ r.app g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_search_right_adjoint
/--
info: 'Hstar.Observation.Completion.Kernel.no_search_right_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_search_right_adjoint
/--
info: Hstar.Observation.Completion.Kernel.no_two_sign_forall : ¬∃ f,
    ∀ (Q : ℕ → Prop),
      f.app
            ((Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat Q).pair
              (Hstar.Observation.Completion.tableOf Hstar.Observation.Completion.DiscreteTestable.nat fun n => ¬Q n)) =
          Hstar.Observation.Completion.embed ⊥ ↔
        ¬∀ (n : ℕ), Q n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_two_sign_forall
/--
info: 'Hstar.Observation.Completion.Kernel.no_two_sign_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_two_sign_forall
/--
info: Hstar.Observation.Completion.Kernel.no_uniform_invBinder : ¬∃ u,
    ∀ (f q : Hstar.Observation.Completion), (u.app f).app q = Hstar.Observation.Completion.Kernel.invBinder f q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_uniform_invBinder
/--
info: 'Hstar.Observation.Completion.Kernel.no_uniform_invBinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_uniform_invBinder

/-! ## Hstar.Oracle.IntersectionWords -/

/--
info: Hstar.Observation.Completion.Generation.fixes_both : ∀ (s t p : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Generation.both s t).app p = p ↔ p.comp s ≤ p ∧ p.comp t ≤ p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.fixes_both
/--
info: 'Hstar.Observation.Completion.Generation.fixes_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.fixes_both
/--
info: Hstar.Observation.Completion.Generation.join_before_shift_fails : ∃ z s t p,
  (Hstar.Observation.Completion.Generation.words z s t).app p = Hstar.Observation.Completion.embed ⊥ ∧
    (Hstar.Observation.Completion.Generation.orbit z (s ⊔ t)).app p ≠ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.join_before_shift_fails
/--
info: 'Hstar.Observation.Completion.Generation.join_before_shift_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.join_before_shift_fails
/--
info: Hstar.Observation.Completion.Generation.words_enumerate : ∀ (z s t : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.Enumerates (Hstar.Observation.Completion.Generation.Word z s t)
    (Hstar.Observation.Completion.Generation.words z s t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.words_enumerate
/--
info: 'Hstar.Observation.Completion.Generation.words_enumerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.words_enumerate

/-! ## Hstar.Oracle.InvariantData -/

/--
info: @Hstar.Observation.Completion.Generation.invariant_iff_box : ∀ {x : Hstar.Observation.Completion}
  (z s : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.Invariant z s x ↔
    Hstar.Observation.Completion.Generation.box.app x ≤ Hstar.Observation.Completion.Generation.orbit z s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.invariant_iff_box
/--
info: 'Hstar.Observation.Completion.Generation.invariant_iff_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.invariant_iff_box
/--
info: @Hstar.Observation.Completion.Generation.observed_maximum_hull_iff : ∀ {D : Hstar.Observation.Completion → Prop}
  {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Selectable D →
    (Hstar.Observation.Completion.Generation.IsObservedMaximum (Hstar.Observation.Completion.Generation.Hull D) x ↔ D x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.observed_maximum_hull_iff
/--
info: 'Hstar.Observation.Completion.Generation.observed_maximum_hull_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.observed_maximum_hull_iff
/--
info: @Hstar.Observation.Completion.Generation.observed_maximum_invariant_iff : ∀ {x : Hstar.Observation.Completion}
  (z s : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Generation.Selectable fun y =>
      ∃ n, Hstar.Observation.Completion.Generation.run z s n = y) →
    (Hstar.Observation.Completion.Generation.IsObservedMaximum (Hstar.Observation.Completion.Generation.Invariant z s)
        x ↔
      ∃ n, Hstar.Observation.Completion.Generation.run z s n = x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.observed_maximum_invariant_iff
/--
info: 'Hstar.Observation.Completion.Generation.observed_maximum_invariant_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.observed_maximum_invariant_iff

/-! ## Hstar.Oracle.KernelBinder -/

/--
info: Hstar.Observation.Completion.Kernel.bound_order : ∀ (q : Hstar.Observation.Completion),
  q ≤
      Hstar.Observation.Completion.Kernel.mask
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ↔
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app q =
      Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.bound_order
/--
info: 'Hstar.Observation.Completion.Kernel.bound_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.bound_order
/--
info: Hstar.Observation.Completion.Kernel.closed_order : ∀ (f q : Hstar.Observation.Completion),
  q ≤
      Hstar.Observation.Completion.Kernel.mask
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f) ↔
    ∀ (x : Hstar.Observation.Completion),
      f.app x ≤ x → (q.app x.annihilator).app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.closed_order
/--
info: 'Hstar.Observation.Completion.Kernel.closed_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.closed_order
/--
info: Hstar.Observation.Completion.Kernel.identity_test : (Hstar.Observation.Completion.embed
        (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).comp
    (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi) =
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)).annihilator
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.identity_test
/--
info: 'Hstar.Observation.Completion.Kernel.identity_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.identity_test
/--
info: Hstar.Observation.Completion.Kernel.mask_order : ∀ (u v : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.mask u ≤ Hstar.Observation.Completion.Kernel.mask v ↔ u ≤ v
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.mask_order
/--
info: 'Hstar.Observation.Completion.Kernel.mask_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.mask_order
/--
info: Hstar.Observation.Completion.Kernel.partial_gap : (∀ (x a : Hstar.Observation.Completion),
    x.annihilator.app (x.annihilator.app a) = Hstar.Observation.Completion.embed ⊥ →
      x.annihilator.app a = Hstar.Observation.Completion.embed ⊥) ∧
  ¬∀ (h x a : Hstar.Observation.Completion),
      h.app x = Hstar.Observation.Completion.embed ⊥ →
        h.app (h.app a) = Hstar.Observation.Completion.embed ⊥ → h.app a = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.partial_gap
/--
info: 'Hstar.Observation.Completion.Kernel.partial_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.partial_gap

/-! ## Hstar.Oracle.KernelOrder -/

/--
info: Hstar.Observation.Completion.Church.reject_name : ∀ (s t : Set ℕ),
  (Hstar.Observation.Completion.Church.reject s).app (Hstar.Observation.Completion.Church.name t) =
      Hstar.Observation.Completion.embed ⊥ ↔
    t ⊆ s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.reject_name
/--
info: 'Hstar.Observation.Completion.Church.reject_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.reject_name
/--
info: Hstar.Observation.Completion.Church.reject_order : ∀ (s t : Set ℕ),
  Hstar.Observation.Completion.Church.reject t ≤ Hstar.Observation.Completion.Church.reject s ↔ s ⊆ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.reject_order
/--
info: 'Hstar.Observation.Completion.Church.reject_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.reject_order
/--
info: Hstar.Observation.Completion.Church.zero_envelope : ∀ (p y : Hstar.Observation.Completion),
  y ≤ Hstar.Observation.Completion.Church.name (Hstar.Observation.Completion.Church.zeros p) ↔
    ∀ (h : Hstar.Observation.Completion),
      h.Additive →
        Hstar.Observation.Completion.Church.guard h ≤
            Hstar.Observation.Completion.Church.guard
              ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp p) →
          h.app y = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Church.zero_envelope
/--
info: 'Hstar.Observation.Completion.Church.zero_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Church.zero_envelope
/--
info: Hstar.Observation.Completion.Kernel.consequence : ∀ (p q : Hstar.Observation.Completion),
  q ≤ (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp p ↔
    ∀ (x : Hstar.Observation.Completion),
      p.app x = Hstar.Observation.Completion.embed ⊥ → q.app x = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.consequence
/--
info: 'Hstar.Observation.Completion.Kernel.consequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.consequence

/-! ## Hstar.Oracle.KernelPower -/

/--
info: Hstar.Observation.Completion.Kernel.bounded : ∀ (p f g : Hstar.Observation.Completion),
  f.comp (Hstar.Observation.Completion.Kernel.subsets p) ≤ g.comp (Hstar.Observation.Completion.Kernel.subsets p) ↔
    ∀ s ⊆ Hstar.Observation.Completion.Kernel.extent p,
      f.app (Hstar.Observation.Completion.Kernel.reprSet s) ≤ g.app (Hstar.Observation.Completion.Kernel.reprSet s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.bounded
/--
info: 'Hstar.Observation.Completion.Kernel.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.bounded
/--
info: Hstar.Observation.Completion.Kernel.fixed : ∀ (p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.project.app p = p ↔ ∃ s, Hstar.Observation.Completion.Kernel.reprSet s = p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.fixed
/--
info: 'Hstar.Observation.Completion.Kernel.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.fixed
/--
info: Hstar.Observation.Completion.Kernel.no_complement : ¬∃ f,
    ∀ (s : Set ℕ),
      Hstar.Observation.Completion.Kernel.extent (f.app (Hstar.Observation.Completion.Kernel.reprSet s)) = sᶜ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_complement
/--
info: 'Hstar.Observation.Completion.Kernel.no_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_complement
/--
info: Hstar.Observation.Completion.Kernel.repr_order : ∀ (s t : Set ℕ),
  Hstar.Observation.Completion.Kernel.reprSet t ≤ Hstar.Observation.Completion.Kernel.reprSet s ↔ s ⊆ t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.repr_order
/--
info: 'Hstar.Observation.Completion.Kernel.repr_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.repr_order
/--
info: Hstar.Observation.Completion.Kernel.universal : ∀ (f g : Hstar.Observation.Completion),
  f.comp Hstar.Observation.Completion.Kernel.project ≤ g.comp Hstar.Observation.Completion.Kernel.project ↔
    ∀ (s : Set ℕ),
      f.app (Hstar.Observation.Completion.Kernel.reprSet s) ≤ g.app (Hstar.Observation.Completion.Kernel.reprSet s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.universal
/--
info: 'Hstar.Observation.Completion.Kernel.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.universal

/-! ## Hstar.Oracle.Learning -/

/--
info: Hstar.QLess.covered_iff : ∀ (k : ℕ),
  k ∈ Hstar.QLess.Trees.tableIndex ↔ ∃ o, Hstar.EffectiveHierarchy.Presented o ∧ k ∈ Hstar.QLess.rows o
-/
#guard_msgs in
#check @Hstar.QLess.covered_iff
/--
info: 'Hstar.QLess.covered_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.covered_iff
/--
info: @Hstar.QLess.learns_iff_hyper : ∀ {P : ℕ → Prop},
  (∃ o, Hstar.EffectiveHierarchy.Presented o ∧ Hstar.QLess.LearnedBy P o ∧ Hstar.QLess.LearnedBy (fun n => ¬P n) o) ↔
    Hstar.EffectiveHierarchy.Hyperarithmetical P
-/
#guard_msgs in
#check @Hstar.QLess.learns_iff_hyper
/--
info: 'Hstar.QLess.learns_iff_hyper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.learns_iff_hyper
/--
info: Hstar.QLess.misses_row : ∀ (batch : ℕ → Set ℕ),
  (Hstar.EffectiveHierarchy.Arithmetical fun x p => p.1 ∈ batch p.2) →
    (∀ (n : ℕ), batch n ⊆ Hstar.QLess.Trees.tableIndex) → ∃ k ∈ Hstar.QLess.Trees.tableIndex, ∀ (n : ℕ), k ∉ batch n
-/
#guard_msgs in
#check @Hstar.QLess.misses_row
/--
info: 'Hstar.QLess.misses_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.misses_row
/--
info: @Hstar.QLess.rows_hyper : ∀ {o : Ordinal.{0}},
  Hstar.EffectiveHierarchy.Presented o → Hstar.EffectiveHierarchy.Hyperarithmetical fun x => x ∈ Hstar.QLess.rows o
-/
#guard_msgs in
#check @Hstar.QLess.rows_hyper
/--
info: 'Hstar.QLess.rows_hyper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.rows_hyper
/--
info: @Hstar.QLess.stage_ne_table : ∀ {o : Ordinal.{0}},
  Hstar.EffectiveHierarchy.Presented o → Hstar.QLess.stage o ≠ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.QLess.stage_ne_table
/--
info: 'Hstar.QLess.stage_ne_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.stage_ne_table

/-! ## Hstar.Oracle.LimitTest -/

/--
info: Hstar.Observation.Completion.LimitTest.divergence_apply : ∀ (e c : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.LimitTest.divergence).app e).app c =
    if e.app c = Hstar.Observation.Completion.embed ⊥ then Hstar.Observation.Completion.embed Hstar.Plotkin.idB
    else Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.LimitTest.divergence_apply
/--
info: 'Hstar.Observation.Completion.LimitTest.divergence_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.LimitTest.divergence_apply
/--
info: Hstar.Observation.Completion.LimitTest.test_eq_identity_iff : ∀ (e c : Hstar.Observation.Completion),
  (∀ (i : ℕ),
      (e.app c).app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) =
          Hstar.Observation.Completion.embed Hstar.Plotkin.idB ∨
        (e.app c).app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) =
          Hstar.Observation.Completion.embed ⊥) →
    (((Hstar.Observation.Completion.embed Hstar.Observation.Completion.LimitTest.test).app e).app c =
        Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
      ∀ (i : ℕ),
        (e.app c).app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) =
          Hstar.Observation.Completion.embed Hstar.Plotkin.idB)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.LimitTest.test_eq_identity_iff
/--
info: 'Hstar.Observation.Completion.LimitTest.test_eq_identity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.LimitTest.test_eq_identity_iff

/-! ## Hstar.Oracle.LocalReflection -/

/--
info: @Hstar.Observation.Completion.Reflection.accurate_iff : ∀ {M : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    ((∀ (i : ℕ), Hstar.Observation.Completion.Reflection.AccurateAt M i) ↔
      ∀ (i : ℕ), Hstar.Observation.Completion.Reflection.ReflectsAt M i)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.accurate_iff
/--
info: 'Hstar.Observation.Completion.Reflection.accurate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.accurate_iff
/--
info: Hstar.Observation.Completion.Reflection.small_reflecting : ∀ (a : ℕ → Hstar.Observation.Completion),
  ∃ M,
    M.Countable ∧
      Hstar.Observation.Completion.Reflection.ClosedPrograms M ∧
        (∀ (i : ℕ), M (a i)) ∧ ∀ (n : ℕ), Hstar.Observation.Completion.Reflection.AccurateAt M n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.small_reflecting
/--
info: 'Hstar.Observation.Completion.Reflection.small_reflecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.small_reflecting

/-! ## Hstar.Oracle.Matching -/

/--
info: @Hstar.Observation.Completion.Matching.comparison : ∀ {α β : Type} {R : α → α → Prop} {T : β → β → Prop}
  {X : Hstar.Observation.Completion.PredicateSpace (α × β)}
  {Y : Hstar.Observation.Completion.PredicateSpace (Hstar.Observation.Completion.Matching.Challenge α β)}
  {a b : Hstar.Observation.Completion},
  Y.Box X a (Hstar.Observation.Completion.Matching.require R T) →
    Y.Box X b (Hstar.Observation.Completion.Matching.conclude R T) →
      ∀ (p : Hstar.Observation.Completion),
        X.projection.Closed Y.projection a b p ↔ Hstar.Observation.Completion.Matching.IsBisim R T (X.support p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.comparison
/--
info: 'Hstar.Observation.Completion.Matching.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.comparison
/--
info: @Hstar.Observation.Completion.Matching.distinguishable : ∀ {α β : Type} {R : α → α → Prop} {T : β → β → Prop}
  {X : Hstar.Observation.Completion.PredicateSpace (α × β)}
  {Y : Hstar.Observation.Completion.PredicateSpace (Hstar.Observation.Completion.Matching.Challenge α β)}
  {a b : Hstar.Observation.Completion},
  Y.Box X a (Hstar.Observation.Completion.Matching.require R T) →
    Y.Box X b (Hstar.Observation.Completion.Matching.conclude R T) →
      ∀ (x : α) (y : β),
        ¬Hstar.Observation.Completion.Matching.Similar R T x y ↔
          (x, y) ∈ OrderHom.lfp (X.infer Y a (Hstar.Observation.Completion.Matching.conclude R T))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.distinguishable
/--
info: 'Hstar.Observation.Completion.Matching.distinguishable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.distinguishable
/--
info: @Hstar.Observation.Completion.Matching.exclusion : ∀ {α β : Type} {R : α → α → Prop} {T : β → β → Prop}
  {X : Hstar.Observation.Completion.PredicateSpace (α × β)}
  {Y : Hstar.Observation.Completion.PredicateSpace (Hstar.Observation.Completion.Matching.Challenge α β)}
  {a b : Hstar.Observation.Completion},
  Y.Box X a (Hstar.Observation.Completion.Matching.require R T) →
    Y.Box X b (Hstar.Observation.Completion.Matching.conclude R T) →
      ∀ (x : α) (y : β),
        ¬Hstar.Observation.Completion.Matching.Similar R T x y ↔
          Hstar.Observation.Completion.Reflection.NoRoot
            (Hstar.Observation.Completion.Reflection.counterexample (Y.projection.norm X.projection b)
              (Y.projection.norm X.projection a) (Hstar.Observation.Completion.Generation.box.app (X.point (x, y)))
              (Hstar.Observation.Completion.embed ⊥))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.exclusion
/--
info: 'Hstar.Observation.Completion.Matching.exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.exclusion

/-! ## Hstar.Oracle.MatchingPrograms -/

/--
info: @Hstar.Observation.Completion.Matching.conclusions_read : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.DataPrograms α} {Y : Hstar.Observation.Completion.DataPrograms β} {R : α → α → Prop}
  {T : β → β → Prop} {r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      Hstar.Observation.Completion.Matching.Reads (Hstar.Observation.Completion.Matching.rules X Y) (X.prod Y)
        (Hstar.Observation.Completion.Matching.conclusions r t) (Hstar.Observation.Completion.Matching.conclude R T)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.conclusions_read
/--
info: 'Hstar.Observation.Completion.Matching.conclusions_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.conclusions_read
/--
info: @Hstar.Observation.Completion.Matching.premises_read : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {R : α → α → Prop} {T : β → β → Prop}
  {r t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      Hstar.Observation.Completion.Matching.Reads (Hstar.Observation.Completion.Matching.rules X Y) (X.prod Y)
        (Hstar.Observation.Completion.Matching.premises X Y r t) (Hstar.Observation.Completion.Matching.require R T)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.premises_read
/--
info: 'Hstar.Observation.Completion.Matching.premises_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.premises_read

/-! ## Hstar.Oracle.MatchingTerms -/

/--
info: @Hstar.Observation.Completion.Matching.Syntax.comparison_at : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.DataPrograms α} {Y : Hstar.Observation.Completion.DataPrograms β}
  {e d : Hstar.Term},
  Hstar.Observation.Completion.DataTerms.value e = X.enum →
    Hstar.Observation.Completion.DataTerms.value d = Y.enum →
      ∀ {R : α → α → Prop} {T : β → β → Prop} {r t : Hstar.Term},
        Hstar.Observation.Completion.Matching.Edge X R (Hstar.Observation.Completion.DataTerms.value r) →
          Hstar.Observation.Completion.Matching.Edge Y T (Hstar.Observation.Completion.DataTerms.value t) →
            ∀ (p : Hstar.Observation.Completion),
              (Hstar.Observation.Completion.DataTerms.value
                        (Hstar.Observation.Completion.Matching.Syntax.lhs e d r t)).app
                    p ≤
                  (Hstar.Observation.Completion.DataTerms.value
                        (Hstar.Observation.Completion.Matching.Syntax.rhs e d r t)).app
                    p ↔
                Hstar.Observation.Completion.Matching.IsBisim R T ((X.prod Y).space.support p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.Syntax.comparison_at
/--
info: 'Hstar.Observation.Completion.Matching.Syntax.comparison_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.Syntax.comparison_at
/--
info: @Hstar.Observation.Completion.Matching.Syntax.exclude_at : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.DataPrograms α} {Y : Hstar.Observation.Completion.DataPrograms β}
  {e d : Hstar.Term},
  Hstar.Observation.Completion.DataTerms.value e = X.enum →
    Hstar.Observation.Completion.DataTerms.value d = Y.enum →
      ∀ {R : α → α → Prop} {T : β → β → Prop} {r t : Hstar.Term},
        Hstar.Observation.Completion.Matching.Edge X R (Hstar.Observation.Completion.DataTerms.value r) →
          Hstar.Observation.Completion.Matching.Edge Y T (Hstar.Observation.Completion.DataTerms.value t) →
            ∀ {x y : Hstar.Term} {i : α} {j : β},
              Hstar.Observation.Completion.DataTerms.value x = X.point i →
                Hstar.Observation.Completion.DataTerms.value y = Y.point j →
                  (Hstar.Observation.Completion.Reflection.NoRoot
                      (Hstar.Observation.Completion.DataTerms.value
                        (Hstar.Observation.Completion.Matching.Syntax.exclude e d r t x y)) ↔
                    ¬Hstar.Observation.Completion.Matching.Similar R T i j)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.Syntax.exclude_at
/--
info: 'Hstar.Observation.Completion.Matching.Syntax.exclude_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.Syntax.exclude_at

/-! ## Hstar.Oracle.MemberQuantifiers -/

/--
info: @Hstar.Observation.Completion.Insertion.every_signal : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {p : Hstar.Observation.Completion} {P : A.Nodes → Prop} (x : A.Nodes),
  (∀ (y : A.Nodes),
      Hstar.Observation.Completion.Insertion.Child x y →
        Hstar.Observation.Completion.Insertion.Signals (p.app ↑y) (P y)) →
    Hstar.Observation.Completion.Insertion.Signals ((Hstar.Observation.Completion.Insertion.every.app p).app ↑x)
      (∀ (y : A.Nodes), Hstar.Observation.Completion.Insertion.Child x y → P y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.every_signal
/--
info: 'Hstar.Observation.Completion.Insertion.every_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.every_signal
/--
info: @Hstar.Observation.Completion.Insertion.some_signal : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {p : Hstar.Observation.Completion} {P : A.Nodes → Prop} (x : A.Nodes),
  (∀ (y : A.Nodes),
      Hstar.Observation.Completion.Insertion.Child x y →
        Hstar.Observation.Completion.Insertion.Signals (p.app ↑y) (P y)) →
    Hstar.Observation.Completion.Insertion.Signals ((Hstar.Observation.Completion.Insertion.scan.app p).app ↑x)
      (∃ y, Hstar.Observation.Completion.Insertion.Child x y ∧ P y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.some_signal
/--
info: 'Hstar.Observation.Completion.Insertion.some_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.some_signal

/-! ## Hstar.Oracle.MemberScan -/

/--
info: @Hstar.Observation.Completion.Insertion.edges : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α),
  Hstar.Observation.Completion.Matching.Edge A.trees Hstar.Observation.Completion.Insertion.Child
    (Hstar.Observation.Completion.Insertion.edge A)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.edges
/--
info: 'Hstar.Observation.Completion.Insertion.edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.edges
/--
info: @Hstar.Observation.Completion.Insertion.reads : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α),
  Hstar.Observation.Completion.Matching.Reads A.trees A.trees Hstar.Observation.Completion.Insertion.scan
    Hstar.Observation.Completion.Insertion.Child
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.reads
/--
info: 'Hstar.Observation.Completion.Insertion.reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.reads
/--
info: @Hstar.Observation.Completion.Insertion.total : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α),
  A.trees.space.projection.Total Hstar.Observation.Completion.Insertion.scan
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.total
/--
info: 'Hstar.Observation.Completion.Insertion.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.total
/--
info: Hstar.Observation.Completion.Insertion.value_scan : Hstar.Observation.Completion.DataTerms.value
    Hstar.Observation.Completion.Insertion.scanTerm =
  Hstar.Observation.Completion.Insertion.scan
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_scan
/--
info: 'Hstar.Observation.Completion.Insertion.value_scan' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_scan

/-! ## Hstar.Oracle.MergeLevels -/

/--
info: Hstar.Observation.Completion.Reflection.Merge.merge_at : ∀ (m n : ℕ) (x y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds (max m n)
      (((Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Reflection.Merge.merge m n)).app
            x).app
        y) ↔
    Hstar.Observation.Completion.Reflection.Holds m x ∧ Hstar.Observation.Completion.Reflection.Holds n y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.merge_at
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.merge_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.merge_at

/-! ## Hstar.Oracle.MergePair -/

/--
info: Hstar.Observation.Completion.Reflection.Merge.one_spec : ∀ (x y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds 1
      (((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.Reflection.Merge.one).app x).app y) ↔
    Hstar.Observation.Completion.Reflection.Holds 1 x ∧ Hstar.Observation.Completion.Reflection.Holds 1 y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.one_spec
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.one_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.one_spec
/--
info: Hstar.Observation.Completion.Reflection.Merge.root : ∀ (x y : Hstar.Observation.Completion),
  (∃ w,
      Hstar.Observation.Completion.Reflection.Holds 0
        ((((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.Reflection.Merge.one).app x).app
              y).app
          w)) ↔
    ∃ t,
      Hstar.Observation.Completion.Reflection.Holds 0 (x.app t) ∨
        Hstar.Observation.Completion.Reflection.Holds 0 (y.app t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.root
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.root

/-! ## Hstar.Oracle.MergePromotion -/

/--
info: Hstar.Observation.Completion.Reflection.Merge.promoteOne_at : ∀ (n : ℕ) (x : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds (n + 1)
      ((Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Reflection.Merge.promoteOne n)).app
        x) ↔
    Hstar.Observation.Completion.Reflection.Holds n x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.promoteOne_at
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.promoteOne_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.promoteOne_at

/-! ## Hstar.Oracle.MergeSwitch -/

/--
info: Hstar.Observation.Completion.Reflection.Merge.either : ∀ (u v : Hstar.Observation.Completion),
  (∃ p q,
      p.app ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app q) =
          Hstar.Observation.Completion.embed ⊥ ∧
        Hstar.Observation.Completion.Reflection.Holds 0
            ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app p ⊔ u) ∧
          Hstar.Observation.Completion.Reflection.Holds 0
            ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app q ⊔ v)) ↔
    Hstar.Observation.Completion.Reflection.Holds 0 u ∨ Hstar.Observation.Completion.Reflection.Holds 0 v
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.either
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.either' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.either
/--
info: @Hstar.Observation.Completion.Reflection.Merge.switch : ∀ {p q : Hstar.Observation.Completion},
  p.app ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).app q) =
      Hstar.Observation.Completion.embed ⊥ →
    p = Hstar.Observation.Completion.embed ⊥ ∨ q = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Merge.switch
/--
info: 'Hstar.Observation.Completion.Reflection.Merge.switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Merge.switch

/-! ## Hstar.Oracle.ModalClosure -/

/--
info: @Hstar.Observation.Completion.Kernel.Box.paths : ∀ {f : Hstar.Observation.Completion} {R : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box f R →
    Hstar.Observation.Completion.Kernel.Box (Hstar.Observation.Completion.Kernel.paths f) (Relation.ReflTransGen R)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.paths
/--
info: 'Hstar.Observation.Completion.Kernel.Box.paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.paths
/--
info: @Hstar.Observation.Completion.Kernel.Box.positive : ∀ {f : Hstar.Observation.Completion} {R : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box f R →
    Hstar.Observation.Completion.Kernel.Box (Hstar.Observation.Completion.Kernel.positive f) (Relation.TransGen R)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.positive
/--
info: 'Hstar.Observation.Completion.Kernel.Box.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.positive
/--
info: Hstar.Observation.Completion.Kernel.total_positive : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.positive f) ↔
    Hstar.Observation.Completion.Kernel.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.total_positive
/--
info: 'Hstar.Observation.Completion.Kernel.total_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.total_positive

/-! ## Hstar.Oracle.ModalExamples -/

/--
info: Hstar.Observation.Completion.Kernel.lexicographic_exists : ∃ f g,
  Hstar.Observation.Completion.Kernel.Box f Hstar.Observation.Completion.Kernel.reset ∧
    Hstar.Observation.Completion.Kernel.Box g Hstar.Observation.Completion.Kernel.decrement ∧
      Hstar.Observation.Completion.Kernel.Total (f ⊔ g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.lexicographic_exists
/--
info: 'Hstar.Observation.Completion.Kernel.lexicographic_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.lexicographic_exists
/--
info: Hstar.Observation.Completion.Kernel.normalization_needed : Hstar.Observation.Completion.Kernel.step
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed TOP)) ≤
    Hstar.Observation.Completion.Kernel.step
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))) ∧
  ¬(Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed TOP) ≤
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.normalization_needed
/--
info: 'Hstar.Observation.Completion.Kernel.normalization_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.normalization_needed

/-! ## Hstar.Oracle.ModalOrder -/

/--
info: @Hstar.Observation.Completion.Kernel.Box.join : ∀ {f g : Hstar.Observation.Completion} {R T : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box f R →
    Hstar.Observation.Completion.Kernel.Box g T →
      Hstar.Observation.Completion.Kernel.Box (f ⊔ g) fun i j => R i j ∨ T i j
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.join
/--
info: 'Hstar.Observation.Completion.Kernel.Box.join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.join
/--
info: @Hstar.Observation.Completion.Kernel.Box.mul : ∀ {f g : Hstar.Observation.Completion} {R T : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box f R →
    Hstar.Observation.Completion.Kernel.Box g T →
      Hstar.Observation.Completion.Kernel.Box (Hstar.Observation.Completion.Kernel.product f g) fun i j =>
        ∃ k, R i k ∧ T k j
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.mul
/--
info: 'Hstar.Observation.Completion.Kernel.Box.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.mul
/--
info: @Hstar.Observation.Completion.Kernel.Box.order : ∀ {f g : Hstar.Observation.Completion} {R T : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box f R →
    Hstar.Observation.Completion.Kernel.Box g T →
      (Hstar.Observation.Completion.Kernel.step f ≤ Hstar.Observation.Completion.Kernel.step g ↔
        ∀ (i j : ℕ), R i j → T i j)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.order
/--
info: 'Hstar.Observation.Completion.Kernel.Box.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.order
/--
info: Hstar.Observation.Completion.Kernel.box_iff : ∀ (f : Hstar.Observation.Completion),
  (∃ R, Hstar.Observation.Completion.Kernel.Box f R) ↔
    (Hstar.Observation.Completion.Kernel.step f).app (Hstar.Observation.Completion.embed ⊥) =
      Hstar.Observation.Completion.Kernel.project.app (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.box_iff
/--
info: 'Hstar.Observation.Completion.Kernel.box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.box_iff
/--
info: Hstar.Observation.Completion.Kernel.operator_inter : ∀ (f : Hstar.Observation.Completion) {ι : Type} [Nonempty ι]
  (X : ι → Set ℕ),
  (Hstar.Observation.Completion.Kernel.operator f) (⋂ i, X i) =
    ⋂ i, (Hstar.Observation.Completion.Kernel.operator f) (X i)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.operator_inter
/--
info: 'Hstar.Observation.Completion.Kernel.operator_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.operator_inter
/--
info: Hstar.Observation.Completion.Kernel.step_order : ∀ (f g : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.step f ≤ Hstar.Observation.Completion.Kernel.step g ↔
    ∀ (X : Set ℕ),
      (Hstar.Observation.Completion.Kernel.operator g) X ⊆ (Hstar.Observation.Completion.Kernel.operator f) X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.step_order
/--
info: 'Hstar.Observation.Completion.Kernel.step_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.step_order

/-! ## Hstar.Oracle.ModalTermination -/

/--
info: @Hstar.Observation.Completion.Kernel.Total.commute : ∀ {f g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total f →
    Hstar.Observation.Completion.Kernel.Total g →
      Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product g f) ≤
          Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product f g) →
        Hstar.Observation.Completion.Kernel.Total (f ⊔ g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.commute
/--
info: 'Hstar.Observation.Completion.Kernel.Total.commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.commute
/--
info: @Hstar.Observation.Completion.Kernel.Total.cover : ∀ {f g t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total f →
    Hstar.Observation.Completion.Kernel.Total g →
      Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.positive t) ≤
          Hstar.Observation.Completion.Kernel.step (f ⊔ g) →
        Hstar.Observation.Completion.Kernel.Total t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.cover
/--
info: 'Hstar.Observation.Completion.Kernel.Total.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.cover
/--
info: @Hstar.Observation.Completion.Kernel.Total.quasi : ∀ {f g : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total f →
    Hstar.Observation.Completion.Kernel.Total g →
      Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product g f) ≤
          Hstar.Observation.Completion.Kernel.step
            (Hstar.Observation.Completion.Kernel.product f (Hstar.Observation.Completion.Kernel.paths (f ⊔ g))) →
        Hstar.Observation.Completion.Kernel.Total (f ⊔ g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Total.quasi
/--
info: 'Hstar.Observation.Completion.Kernel.Total.quasi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Total.quasi

/-! ## Hstar.Oracle.NatGuard -/

/--
info: @Hstar.Observation.Completion.natGuard_base : ∀ {a b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b →
    a.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ≤
      b.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_base
/--
info: 'Hstar.Observation.Completion.natGuard_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_base
/--
info: @Hstar.Observation.Completion.natGuard_induct : ∀ {a b s : Hstar.Observation.Completion},
  a.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ≤
      b.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
          (a.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))) ≤
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
          (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app a) →
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
            (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app b) ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
            (b.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))) →
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_induct
/--
info: 'Hstar.Observation.Completion.natGuard_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_induct
/--
info: @Hstar.Observation.Completion.natGuard_le : ∀ {a b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b ↔
    ∀ (n : ℕ),
      a.app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n)) ≤
        b.app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_le
/--
info: 'Hstar.Observation.Completion.natGuard_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_le
/--
info: @Hstar.Observation.Completion.natGuard_map : ∀ {a b : Hstar.Observation.Completion} (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app (f.comp a) ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app (f.comp b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_map
/--
info: 'Hstar.Observation.Completion.natGuard_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_map
/--
info: @Hstar.Observation.Completion.natGuard_next : ∀ {a b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
        (a.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))) ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
        (b.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_next
/--
info: 'Hstar.Observation.Completion.natGuard_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_next
/--
info: @Hstar.Observation.Completion.natGuard_step : ∀ {a b : Hstar.Observation.Completion} (s : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app a) ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_step
/--
info: 'Hstar.Observation.Completion.natGuard_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_step

/-! ## Hstar.Oracle.NormalForm -/

/--
info: Hstar.Oracle.PureNormal.derivedNormal_iff_isNormal : ∀ (x : Hstar.Observation.Behavior),
  Hstar.Oracle.DerivedNormal x ↔ Hstar.Oracle.IsNormal x
-/
#guard_msgs in
#check @Hstar.Oracle.PureNormal.derivedNormal_iff_isNormal
/--
info: 'Hstar.Oracle.PureNormal.derivedNormal_iff_isNormal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.PureNormal.derivedNormal_iff_isNormal
/--
info: @Hstar.Oracle.PureNormal.isNormal_antichain : ∀ {x y : Hstar.Observation.Behavior},
  Hstar.Oracle.IsNormal x → Hstar.Oracle.IsNormal y → x ≤ y → x = y
-/
#guard_msgs in
#check @Hstar.Oracle.PureNormal.isNormal_antichain
/--
info: 'Hstar.Oracle.PureNormal.isNormal_antichain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Oracle.PureNormal.isNormal_antichain

/-! ## Hstar.Oracle.Observability -/

/--
info: Hstar.EffectiveHierarchy.diagonal_not_hyperarithmetical : ∀ (U : ℕ → ℕ → Prop),
  (∀ (P : ℕ → Prop), Hstar.EffectiveHierarchy.Hyperarithmetical P → ∃ e, ∀ (n : ℕ), U e n ↔ P n) →
    ¬Hstar.EffectiveHierarchy.Hyperarithmetical fun n => U n n
-/
#guard_msgs in
#check @Hstar.EffectiveHierarchy.diagonal_not_hyperarithmetical
/--
info: 'Hstar.EffectiveHierarchy.diagonal_not_hyperarithmetical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.EffectiveHierarchy.diagonal_not_hyperarithmetical
/--
info: @Hstar.QLess.ComputesPredicate.agreement : ∀ {t : Hstar.Term} {P : ℕ → Prop},
  Hstar.QLess.ComputesPredicate t P →
    ∀ {R : Set ℕ},
      Hstar.QLess.Explains t R →
        ∀ (n : ℕ), Hstar.QLess.observes t [Hstar.ClosedLambda.termOf TOP, Hstar.ClosedLambda.termOf ⊥] R n ↔ P n
-/
#guard_msgs in
#check @Hstar.QLess.ComputesPredicate.agreement
/--
info: 'Hstar.QLess.ComputesPredicate.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.ComputesPredicate.agreement
/--
info: Hstar.QLess.implicitlyObservable_iff_hyperarithmetical : ∀ (P : ℕ → Prop),
  Hstar.EffectiveHierarchy.ImplicitlyObservable P ↔ Hstar.EffectiveHierarchy.Hyperarithmetical P
-/
#guard_msgs in
#check @Hstar.QLess.implicitlyObservable_iff_hyperarithmetical
/--
info: 'Hstar.QLess.implicitlyObservable_iff_hyperarithmetical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.implicitlyObservable_iff_hyperarithmetical
/--
info: Hstar.QLess.trueTrace_diagonal_not_hyperarithmetical : ¬Hstar.EffectiveHierarchy.Hyperarithmetical fun n =>
    Hstar.QLess.trueTrace n n
-/
#guard_msgs in
#check @Hstar.QLess.trueTrace_diagonal_not_hyperarithmetical
/--
info: 'Hstar.QLess.trueTrace_diagonal_not_hyperarithmetical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.trueTrace_diagonal_not_hyperarithmetical

/-! ## Hstar.Oracle.OpenBasis -/

/--
info: @Hstar.Observation.Completion.Cut.Basis.Closed.expand : ∀ {U : Type} {b : Hstar.Observation.Completion.Cut.Basis U}
  {p : U → Prop}, b.Closed p → b.frame.Rules (b.accepts p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.Closed.expand
/--
info: 'Hstar.Observation.Completion.Cut.Basis.Closed.expand' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.Closed.expand
/--
info: Hstar.Observation.Completion.Cut.Basis.checked : Hstar.Observation.Completion.Cut.Basis.concrete.Closed
  Hstar.Observation.Completion.Cut.Basis.valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.checked
/--
info: 'Hstar.Observation.Completion.Cut.Basis.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.checked
/--
info: Hstar.Observation.Completion.Cut.Basis.concrete_frame : Hstar.Observation.Completion.Cut.Basis.concrete.frame =
  Hstar.Observation.Completion.Cut.OpenModel.frame
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.concrete_frame
/--
info: 'Hstar.Observation.Completion.Cut.Basis.concrete_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.concrete_frame
/--
info: Hstar.Observation.Completion.Cut.Basis.labels_cover : ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label),
  l ∈ Hstar.Observation.Completion.Cut.Basis.labels
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.labels_cover
/--
info: 'Hstar.Observation.Completion.Cut.Basis.labels_cover' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.labels_cover
/--
info: Hstar.Observation.Completion.Cut.Basis.premise_counts : Hstar.Observation.Completion.Cut.Basis.labels.length = 61 ∧
  (Hstar.Observation.Completion.Cut.Basis.lengths
          (Hstar.Observation.Completion.Cut.Ground.rule Hstar.Observation.Completion.Cut.Ground.free
            Hstar.Observation.Completion.Cut.Ground.free.first Hstar.Observation.Completion.Cut.Ground.free.rest)).sum =
      141 ∧
    (Hstar.Observation.Completion.Cut.Basis.lengths
          (Hstar.Observation.Completion.Cut.Basis.reduced Hstar.Observation.Completion.Cut.Ground.free
            Hstar.Observation.Completion.Cut.Ground.free.first Hstar.Observation.Completion.Cut.Ground.free.rest)).sum =
      98
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.premise_counts
/--
info: 'Hstar.Observation.Completion.Cut.Basis.premise_counts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.premise_counts
/--
info: Hstar.Observation.Completion.Cut.Basis.reduced_valid : ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label)
  (x y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Cut.Ground.Clause.valid Hstar.Observation.Completion.Cut.OpenModel.db
    (Hstar.Observation.Completion.Cut.Basis.reduced Hstar.Observation.Completion.Cut.OpenModel.frame x y l)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.reduced_valid
/--
info: 'Hstar.Observation.Completion.Cut.Basis.reduced_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.reduced_valid
/--
info: Hstar.Observation.Completion.Cut.Basis.unc_apply : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Cut.OpenModel.abstractBody).app x =
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.b)).app x).comp
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.pair)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Basis.unc_apply
/--
info: 'Hstar.Observation.Completion.Cut.Basis.unc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Basis.unc_apply
/--
info: Hstar.Power.basis_sound : ∀ (q : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.Basis.concrete.accepts Hstar.Observation.Completion.Cut.Basis.valid
      (Hstar.Observation.Completion.Cut.Ground.eval Hstar.Observation.Completion.Cut.Basis.concrete.frame
        (Hstar.Power.statement q)) →
    Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Power.basis_sound
/--
info: 'Hstar.Power.basis_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.basis_sound
/--
info: @Hstar.Power.basis_translation : ∀ {U : Type} {b : Hstar.Observation.Completion.Cut.Basis U} {p : U → Prop},
  b.Closed p →
    ∀ {q : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full q),
      b.accepts p (Hstar.Observation.Completion.Cut.Ground.eval b.frame (Hstar.Power.statement q))
-/
#guard_msgs in
#check @Hstar.Power.basis_translation
/--
info: 'Hstar.Power.basis_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.basis_translation

/-! ## Hstar.Oracle.OpenBook -/

/--
info: @Hstar.Observation.Completion.Cut.Ground.rules_iff : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U)
  (db : U → Prop),
  m.Rules db ↔
    ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label) (x y : U),
      Hstar.Observation.Completion.Cut.Ground.Clause.valid db (Hstar.Observation.Completion.Cut.Ground.rule m x y l)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.rules_iff
/--
info: 'Hstar.Observation.Completion.Cut.Ground.rules_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.rules_iff

/-! ## Hstar.Oracle.OpenCompact -/

/--
info: @Hstar.Observation.Completion.Cut.Ground.Compact.replay : ∀ {p : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Cut.OpenModel.library.Closed p →
    ∀ {x : Hstar.Observation.Completion.Cut.Ground.Term},
      Hstar.Observation.Completion.Cut.Ground.Compact x →
        p
          (Hstar.Observation.Completion.Cut.OpenModel.library.const
            (Hstar.Observation.Completion.Cut.Ground.eval Hstar.Observation.Completion.Cut.OpenModel.frame x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.Compact.replay
/--
info: 'Hstar.Observation.Completion.Cut.Ground.Compact.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.Compact.replay
/--
info: Hstar.Observation.Completion.Cut.Ground.compact_iff : ∀ (x : Hstar.Observation.Completion.Cut.Ground.Term),
  Hstar.Observation.Completion.Cut.Ground.Compact
      (Hstar.Observation.Completion.Cut.Ground.done Hstar.Observation.Completion.Cut.Ground.free x) ↔
    Hstar.Observation.Completion.Cut.Ground.Proof x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.compact_iff
/--
info: 'Hstar.Observation.Completion.Cut.Ground.compact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.compact_iff
/--
info: Hstar.Observation.Completion.Cut.Ground.eval_specialize : ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label)
  (z : Hstar.Observation.Completion.Cut.Ground.Term),
  Hstar.Observation.Completion.Cut.Ground.eval Hstar.Observation.Completion.Cut.OpenModel.frame
      (Hstar.Observation.Completion.Cut.Ground.Clause.pack Hstar.Observation.Completion.Cut.Ground.free
        (Hstar.Observation.Completion.Cut.Ground.rule Hstar.Observation.Completion.Cut.Ground.free
          (Hstar.Observation.Completion.Cut.Ground.free.hd z) (Hstar.Observation.Completion.Cut.Ground.free.tl z) l)) =
    (Hstar.Observation.Completion.Cut.OpenModel.library.seed l).app
      (Hstar.Observation.Completion.Cut.Ground.eval Hstar.Observation.Completion.Cut.OpenModel.frame z)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.eval_specialize
/--
info: 'Hstar.Observation.Completion.Cut.Ground.eval_specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.eval_specialize
/--
info: Hstar.Power.compact_sound : ∀ (p : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.Ground.Compact
      (Hstar.Observation.Completion.Cut.Ground.done Hstar.Observation.Completion.Cut.Ground.free
        (Hstar.Power.statement p)) →
    Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.compact_sound
/--
info: 'Hstar.Power.compact_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.compact_sound
/--
info: @Hstar.Power.compact_translation : ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Cut.Ground.Compact
    (Hstar.Observation.Completion.Cut.Ground.done Hstar.Observation.Completion.Cut.Ground.free
      (Hstar.Power.statement p))
-/
#guard_msgs in
#check @Hstar.Power.compact_translation
/--
info: 'Hstar.Power.compact_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.compact_translation

/-! ## Hstar.Oracle.OpenFusion -/

/--
info: @Hstar.QLess.Expr.EqUnder.context : ∀ {ι κ : Type} {Γ : Set ι} {σ τ : κ → Hstar.QLess.Expr ι},
  (∀ (i : κ), Hstar.QLess.Expr.EqUnder Γ (σ i) (τ i)) →
    ∀ (e : Hstar.QLess.Expr κ), Hstar.QLess.Expr.EqUnder Γ (Hstar.QLess.Expr.subst σ e) (Hstar.QLess.Expr.subst τ e)
-/
#guard_msgs in
#check @Hstar.QLess.Expr.EqUnder.context
/--
info: 'Hstar.QLess.Expr.EqUnder.context' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.EqUnder.context
/--
info: @Hstar.QLess.Expr.EqUnder.subst : ∀ {ι κ : Type} {Γ : Set ι} {Δ : Set κ} {m n : Hstar.QLess.Expr ι},
  Hstar.QLess.Expr.EqUnder Γ m n →
    ∀ {σ : ι → Hstar.QLess.Expr κ},
      (∀ i ∈ Γ, Hstar.QLess.Expr.Safe Δ (σ i)) →
        Hstar.QLess.Expr.EqUnder Δ (Hstar.QLess.Expr.subst σ m) (Hstar.QLess.Expr.subst σ n)
-/
#guard_msgs in
#check @Hstar.QLess.Expr.EqUnder.subst
/--
info: 'Hstar.QLess.Expr.EqUnder.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.EqUnder.subst
/--
info: @Hstar.QLess.Expr.Safe.sound : ∀ {ι : Type} {Γ : Set ι} {m : Hstar.QLess.Expr ι},
  Hstar.QLess.Expr.Safe Γ m →
    ∀ {ρ : ι → Hstar.Observation.OTerm}, Hstar.QLess.Expr.Admits Γ ρ → Hstar.QLess.IsAnswer (Hstar.QLess.Expr.value ρ m)
-/
#guard_msgs in
#check @Hstar.QLess.Expr.Safe.sound
/--
info: 'Hstar.QLess.Expr.Safe.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.Safe.sound
/--
info: @Hstar.QLess.Expr.Safe.split_right : ∀ {ι : Type} {Γ : Set ι} {m n : Hstar.QLess.Expr ι},
  Hstar.QLess.Expr.Safe Γ m →
    Hstar.QLess.Expr.Safe Γ n →
      ∀ (a : Hstar.Term),
        Hstar.QLess.Expr.EqUnder Γ (Hstar.QLess.Expr.query a (m.join n))
          ((Hstar.QLess.Expr.query a m).join (Hstar.QLess.Expr.query a n))
-/
#guard_msgs in
#check @Hstar.QLess.Expr.Safe.split_right
/--
info: 'Hstar.QLess.Expr.Safe.split_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.Safe.split_right
/--
info: @Hstar.QLess.Expr.Safe.subst : ∀ {ι κ : Type} {Γ : Set ι} {Δ : Set κ} {m : Hstar.QLess.Expr ι},
  Hstar.QLess.Expr.Safe Γ m →
    ∀ {σ : ι → Hstar.QLess.Expr κ},
      (∀ i ∈ Γ, Hstar.QLess.Expr.Safe Δ (σ i)) → Hstar.QLess.Expr.Safe Δ (Hstar.QLess.Expr.subst σ m)
-/
#guard_msgs in
#check @Hstar.QLess.Expr.Safe.subst
/--
info: 'Hstar.QLess.Expr.Safe.subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.Safe.subst
/--
info: @Hstar.QLess.Expr.fuse_idempotent : ∀ {ι : Type} (marked : ι → Bool) (e : Hstar.QLess.Expr ι),
  Hstar.QLess.Expr.fuse marked (Hstar.QLess.Expr.fuse marked e).1 = Hstar.QLess.Expr.fuse marked e
-/
#guard_msgs in
#check @Hstar.QLess.Expr.fuse_idempotent
/--
info: 'Hstar.QLess.Expr.fuse_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.fuse_idempotent
/--
info: @Hstar.QLess.Expr.fuse_spec : ∀ {ι : Type} (marked : ι → Bool) (e : Hstar.QLess.Expr ι),
  Hstar.QLess.Expr.EqUnder {i | marked i = true} (Hstar.QLess.Expr.fuse marked e).1 e ∧
    ((Hstar.QLess.Expr.fuse marked e).2 = true →
        Hstar.QLess.Expr.Safe {i | marked i = true} (Hstar.QLess.Expr.fuse marked e).1) ∧
      (Hstar.QLess.Expr.fuse marked e).1.queries ≤ e.queries
-/
#guard_msgs in
#check @Hstar.QLess.Expr.fuse_spec
/--
info: 'Hstar.QLess.Expr.fuse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.fuse_spec
/--
info: @Hstar.QLess.Expr.guard_iff : ∀ {ι : Type} (Γ : Set ι) (a : Hstar.Term),
  (∀ (m n : Hstar.QLess.Expr ι),
      Hstar.QLess.Expr.Safe Γ m →
        Hstar.QLess.Expr.EqUnder Γ (Hstar.QLess.Expr.query a (m.app n)) (m.app (Hstar.QLess.Expr.query a n))) ↔
    Hstar.Algebra.denote a ≠ ⊥
-/
#guard_msgs in
#check @Hstar.QLess.Expr.guard_iff
/--
info: 'Hstar.QLess.Expr.guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.guard_iff
/--
info: @Hstar.QLess.Expr.recheck_iff : ∀ {ι : Type} {Γ : Set ι} {m : Hstar.QLess.Expr ι},
  Hstar.QLess.Expr.EqUnder Γ (Hstar.QLess.Expr.query Hstar.Term.identity m) m ↔
    ∀ (ρ : ι → Hstar.Observation.OTerm), Hstar.QLess.Expr.Admits Γ ρ → Hstar.QLess.IsAnswer (Hstar.QLess.Expr.value ρ m)
-/
#guard_msgs in
#check @Hstar.QLess.Expr.recheck_iff
/--
info: 'Hstar.QLess.Expr.recheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.recheck_iff
/--
info: @Hstar.QLess.Expr.split_left : ∀ {ι : Type} (Γ : Set ι) (a b : Hstar.Term) (m : Hstar.QLess.Expr ι),
  Hstar.QLess.Expr.EqUnder Γ (Hstar.QLess.Expr.query ((Hstar.Term.j.app a).app b) m)
    ((Hstar.QLess.Expr.query a m).app (Hstar.QLess.Expr.query b m))
-/
#guard_msgs in
#check @Hstar.QLess.Expr.split_left
/--
info: 'Hstar.QLess.Expr.split_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Expr.split_left
/--
info: Hstar.QLess.check_empty : Hstar.QLess.meaning ∅
    (Hstar.QLess.check Hstar.Term.identity (Hstar.Observation.OTerm.const Hstar.Plotkin.idB)) ≠
  Hstar.QLess.meaning ∅ (Hstar.Observation.OTerm.const Hstar.Plotkin.idB)
-/
#guard_msgs in
#check @Hstar.QLess.check_empty
/--
info: 'Hstar.QLess.check_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.check_empty
/--
info: Hstar.QLess.check_step_iff : ∀ (R : Hstar.QLess.Table) (m : Hstar.Observation.OTerm),
  Hstar.QLess.meaning (Hstar.QLess.step R) (Hstar.QLess.check Hstar.Term.identity m) = Hstar.QLess.meaning R m ↔
    Hstar.QLess.IsAnswer (Hstar.QLess.meaning R m)
-/
#guard_msgs in
#check @Hstar.QLess.check_step_iff
/--
info: 'Hstar.QLess.check_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.check_step_iff
/--
info: Hstar.QLess.isAnswer_iff : ∀ (x : Hstar.Observation.Completion),
  Hstar.QLess.IsAnswer x ↔
    (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi).app x = x ∧
      x ≤ Hstar.Observation.Completion.embed Hstar.Plotkin.idB
-/
#guard_msgs in
#check @Hstar.QLess.isAnswer_iff
/--
info: 'Hstar.QLess.isAnswer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.isAnswer_iff

/-! ## Hstar.Oracle.OpenGraph -/

/--
info: @Hstar.Observation.Completion.StreamOrder.graph_operator : ∀ {α : Type} [inst : TopologicalSpace α] [DiscreteTopology α]
  {a : α → Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Separated a →
    ∀ (E : ℕ → ℕ → Set (ℕ → α)),
      (∀ (i j : ℕ), IsOpen (E i j)) →
        ∃ f,
          ∀ (s : ℕ → α) (x : Hstar.Observation.Completion),
            Hstar.Observation.Completion.StreamOrder.Names a s x →
              ∀ (X : Set ℕ) (i : ℕ),
                i ∈ (Hstar.Observation.Completion.Kernel.operator (f.app x)) X ↔ ∀ (j : ℕ), s ∈ E i j → j ∈ X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.graph_operator
/--
info: 'Hstar.Observation.Completion.StreamOrder.graph_operator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.graph_operator
/--
info: @Hstar.Observation.Completion.StreamOrder.total_iff_no_path : ∀ {F : Set ℕ →o Set ℕ} {E : ℕ → ℕ → Prop},
  (∀ (X : Set ℕ) (i : ℕ), i ∈ F X ↔ ∀ (j : ℕ), E i j → j ∈ X) →
    (OrderHom.lfp F = Set.univ ↔ ¬∃ p, ∀ (n : ℕ), E (p n) (p (n + 1)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.total_iff_no_path
/--
info: 'Hstar.Observation.Completion.StreamOrder.total_iff_no_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.total_iff_no_path

/-! ## Hstar.Oracle.OpenKernel -/

/--
info: @Hstar.Observation.Completion.Cut.Frame.enc_ins : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U)
  (p : Hstar.Observation.Completion.Cut.Raw), m.enc (Hstar.Observation.Completion.Cut.ins p) = m.insert (m.enc p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Frame.enc_ins
/--
info: 'Hstar.Observation.Completion.Cut.Frame.enc_ins' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Frame.enc_ins
/--
info: @Hstar.Observation.Completion.Cut.Frame.enc_inst : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U)
  (p a : Hstar.Observation.Completion.Cut.Raw), m.enc (p.inst a) = m.inst (m.enc p) (m.enc a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Frame.enc_inst
/--
info: 'Hstar.Observation.Completion.Cut.Frame.enc_inst' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Frame.enc_inst
/--
info: @Hstar.Observation.Completion.Cut.Frame.substitution : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U)
  (p : Hstar.Observation.Completion.Cut.Raw) (σ : ℕ → Hstar.Observation.Completion.Cut.Raw) (s : U),
  (∀ (i : ℕ), m.enc (σ i) = m.dot (m.proj i) s) →
    m.enc (Hstar.Observation.Completion.Cut.Raw.sub σ p) = m.dot (m.enc p) s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Frame.substitution
/--
info: 'Hstar.Observation.Completion.Cut.Frame.substitution' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Frame.substitution

/-! ## Hstar.Oracle.OpenLift -/

/--
info: Hstar.Observation.Completion.Cut.OpenModel.checked : Hstar.Observation.Completion.Cut.OpenModel.library.Closed
  (Hstar.Observation.Completion.Cut.OpenModel.library.universal Hstar.Observation.Completion.Cut.OpenModel.db)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.OpenModel.checked
/--
info: 'Hstar.Observation.Completion.Cut.OpenModel.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.OpenModel.checked
/--
info: Hstar.Power.schema_sound : ∀ (q : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.OpenModel.library.accepts
      (Hstar.Observation.Completion.Cut.OpenModel.library.universal Hstar.Observation.Completion.Cut.OpenModel.db)
      (Hstar.Observation.Completion.Cut.Ground.seq Hstar.Observation.Completion.Cut.OpenModel.frame
        Hstar.Observation.Completion.Cut.OpenModel.frame.empty Hstar.Observation.Completion.Cut.OpenModel.frame.unit
        (Hstar.Observation.Completion.Cut.OpenModel.frame.enc (Hstar.Power.lower q))) →
    Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Power.schema_sound
/--
info: 'Hstar.Power.schema_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.schema_sound

/-! ## Hstar.Oracle.OpenModel -/

/--
info: Hstar.Observation.Completion.Cut.OpenModel.enc_injective : Function.Injective
  Hstar.Observation.Completion.Cut.OpenModel.frame.enc
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.OpenModel.enc_injective
/--
info: 'Hstar.Observation.Completion.Cut.OpenModel.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.OpenModel.enc_injective

/-! ## Hstar.Oracle.OpenProof -/

/--
info: @Hstar.Observation.Completion.Cut.Ground.Proof.sound : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U)
  {db : U → Prop},
  m.Rules db →
    ∀ {a : Hstar.Observation.Completion.Cut.Ground.Term},
      Hstar.Observation.Completion.Cut.Ground.Proof a → db (Hstar.Observation.Completion.Cut.Ground.eval m a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.Proof.sound
/--
info: 'Hstar.Observation.Completion.Cut.Ground.Proof.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.Proof.sound
/--
info: Hstar.Power.ground_sound : ∀ (p : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.Ground.Proof (Hstar.Power.statement p) → Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.ground_sound
/--
info: 'Hstar.Power.ground_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.ground_sound
/--
info: @Hstar.Power.ground_translation : ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Cut.Ground.Proof (Hstar.Power.statement p)
-/
#guard_msgs in
#check @Hstar.Power.ground_translation
/--
info: 'Hstar.Power.ground_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.ground_translation

/-! ## Hstar.Oracle.OpenPure -/

/--
info: Hstar.Observation.Completion.Cut.OpenModel.finite_ground : ∀ (x : Hstar.Observation.Completion.Cut.Ground.Term),
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm
    (Hstar.Observation.Completion.Cut.Ground.eval Hstar.Observation.Completion.Cut.OpenModel.frame x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.OpenModel.finite_ground
/--
info: 'Hstar.Observation.Completion.Cut.OpenModel.finite_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.OpenModel.finite_ground
/--
info: Hstar.Observation.Completion.Cut.OpenModel.finite_seed : ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label),
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm (Hstar.Observation.Completion.Cut.OpenModel.library.seed l)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.OpenModel.finite_seed
/--
info: 'Hstar.Observation.Completion.Cut.OpenModel.finite_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.OpenModel.finite_seed

/-! ## Hstar.Oracle.OpenSchemas -/

/--
info: @Hstar.Observation.Completion.Cut.Ground.Library.Closed.expand : ∀ {U : Type}
  {m : Hstar.Observation.Completion.Cut.Frame U} {s : Hstar.Observation.Completion.Cut.Ground.Library m} {p : U → Prop},
  s.Closed p → m.Rules (s.accepts p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.Library.Closed.expand
/--
info: 'Hstar.Observation.Completion.Cut.Ground.Library.Closed.expand' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.Library.Closed.expand
/--
info: @Hstar.Observation.Completion.Cut.Ground.Library.universal_closed : ∀ {U : Type}
  {m : Hstar.Observation.Completion.Cut.Frame U} (s : Hstar.Observation.Completion.Cut.Ground.Library m),
  Hstar.Observation.Completion.Cut.Ground.Library.Separated m →
    (∀ (x y : U), s.call (s.const x) y = x) → ∀ {db : U → Prop}, m.Rules db → s.Closed (s.universal db)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Ground.Library.universal_closed
/--
info: 'Hstar.Observation.Completion.Cut.Ground.Library.universal_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Ground.Library.universal_closed
/--
info: @Hstar.Power.schema_translation : ∀ {U : Type} {m : Hstar.Observation.Completion.Cut.Frame U}
  {s : Hstar.Observation.Completion.Cut.Ground.Library m} {p : U → Prop},
  s.Closed p →
    ∀ {q : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full q),
      s.accepts p (Hstar.Observation.Completion.Cut.Ground.seq m m.empty m.unit (m.enc (Hstar.Power.lower q)))
-/
#guard_msgs in
#check @Hstar.Power.schema_translation
/--
info: 'Hstar.Power.schema_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.schema_translation

/-! ## Hstar.Oracle.OpenSections -/

/--
info: @Hstar.Observation.Completion.Cut.Sections.Closed.expand : ∀ {d : Hstar.Observation.Completion}
  {p : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Cut.Sections.Closed d p →
    Hstar.Observation.Completion.Cut.Sections.Wide d →
      Hstar.Observation.Completion.Cut.OpenModel.frame.Rules (Hstar.Observation.Completion.Cut.Sections.accepts p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.Closed.expand
/--
info: 'Hstar.Observation.Completion.Cut.Sections.Closed.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.Closed.expand
/--
info: @Hstar.Observation.Completion.Cut.Sections.Closed.shift : ∀ {p : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Cut.Sections.Closed Hstar.Observation.Completion.A p →
    ∀ (x : Hstar.Observation.Completion),
      p
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
            (Hstar.Observation.Completion.Cut.Ground.raw Hstar.Observation.Completion.Cut.OpenModel.lifted x)) →
        p
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
            (Hstar.Observation.Completion.Cut.Ground.raw Hstar.Observation.Completion.Cut.OpenModel.lifted
              (Hstar.Observation.Completion.Cut.OpenModel.lifted.shift x)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.Closed.shift
/--
info: 'Hstar.Observation.Completion.Cut.Sections.Closed.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.Closed.shift
/--
info: @Hstar.Observation.Completion.Cut.Sections.Closed.uniform : ∀ {d : Hstar.Observation.Completion}
  {p : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Cut.Sections.Closed d p →
    Hstar.Observation.Completion.Cut.Sections.Wide d →
      ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label) (x y : Hstar.Observation.Completion),
        p
          (Hstar.Observation.Completion.Cut.Sections.body
            (Hstar.Observation.Completion.Cut.Ground.rule Hstar.Observation.Completion.Cut.OpenModel.lifted x y l))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.Closed.uniform
/--
info: 'Hstar.Observation.Completion.Cut.Sections.Closed.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.Closed.uniform
/--
info: Hstar.Observation.Completion.Cut.Sections.checked : ∀ (d : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Cut.Sections.Closed d (Hstar.Observation.Completion.Cut.Sections.good d)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.checked
/--
info: 'Hstar.Observation.Completion.Cut.Sections.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.checked
/--
info: @Hstar.Observation.Completion.Cut.Sections.conditional : ∀ {d f : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Cut.Sections.good d f →
    ∀ (g : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Cut.Sections.good d
        (Hstar.Observation.Completion.Cut.OpenModel.push
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp g) (f.comp g))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.conditional
/--
info: 'Hstar.Observation.Completion.Cut.Sections.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.conditional
/--
info: Hstar.Observation.Completion.Cut.Sections.finite_seed : ∀ (l : Hstar.Observation.Completion.Cut.Ground.Label),
  Hstar.Observation.Completion.Cut.OpenModel.FiniteTerm (Hstar.Observation.Completion.Cut.Sections.seed l)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.finite_seed
/--
info: 'Hstar.Observation.Completion.Cut.Sections.finite_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.finite_seed
/--
info: Hstar.Observation.Completion.Cut.Sections.guard_iff : ∀ (d g : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Cut.Sections.good d
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp g)) ↔
    g.app d ≤ d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.guard_iff
/--
info: 'Hstar.Observation.Completion.Cut.Sections.guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.guard_iff
/--
info: Hstar.Observation.Completion.Cut.Sections.intersection_guard : ∀ (d f g : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Cut.Sections.good d
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
          (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.intersection)).app f).app g))) ↔
    Hstar.Observation.Completion.Cut.Sections.good d
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp f)) ∧
      Hstar.Observation.Completion.Cut.Sections.good d
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).comp g))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.intersection_guard
/--
info: 'Hstar.Observation.Completion.Cut.Sections.intersection_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.intersection_guard
/--
info: Hstar.Observation.Completion.Cut.Sections.pair_guard : ∀ (r s : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Cut.Sections.good Hstar.Observation.Completion.A
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app (r.pair s)))) ↔
    r.comp s ≤ Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.Sections.pair_guard
/--
info: 'Hstar.Observation.Completion.Cut.Sections.pair_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.Sections.pair_guard
/--
info: Hstar.Power.section_sound : ∀ (q : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.Sections.accepts
      (Hstar.Observation.Completion.Cut.Sections.good Hstar.Observation.Completion.A)
      (Hstar.Observation.Completion.Cut.Ground.seq Hstar.Observation.Completion.Cut.OpenModel.frame
        Hstar.Observation.Completion.Cut.OpenModel.frame.empty Hstar.Observation.Completion.Cut.OpenModel.frame.unit
        (Hstar.Observation.Completion.Cut.OpenModel.frame.enc (Hstar.Power.lower q))) →
    Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Power.section_sound
/--
info: 'Hstar.Power.section_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.section_sound
/--
info: @Hstar.Power.section_translation : ∀ {p : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Cut.Sections.Closed Hstar.Observation.Completion.A p →
    ∀ {q : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full q),
      Hstar.Observation.Completion.Cut.Sections.accepts p
        (Hstar.Observation.Completion.Cut.Ground.seq Hstar.Observation.Completion.Cut.OpenModel.frame
          Hstar.Observation.Completion.Cut.OpenModel.frame.empty Hstar.Observation.Completion.Cut.OpenModel.frame.unit
          (Hstar.Observation.Completion.Cut.OpenModel.frame.enc (Hstar.Power.lower q)))
-/
#guard_msgs in
#check @Hstar.Power.section_translation
/--
info: 'Hstar.Power.section_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.section_translation

/-! ## Hstar.Oracle.OpenSound -/

/--
info: Hstar.Observation.Completion.Cut.OpenModel.model : Hstar.Observation.Completion.Cut.OpenModel.frame.Rules
  Hstar.Observation.Completion.Cut.OpenModel.db
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.OpenModel.model
/--
info: 'Hstar.Observation.Completion.Cut.OpenModel.model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.OpenModel.model
/--
info: Hstar.Power.open_sound : ∀ (p : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Cut.OpenModel.frame.seq Hstar.Observation.Completion.Cut.OpenModel.db
      Hstar.Observation.Completion.Cut.OpenModel.frame.empty Hstar.Observation.Completion.Cut.OpenModel.frame.unit
      (Hstar.Observation.Completion.Cut.OpenModel.frame.enc (Hstar.Power.lower p)) →
    Hstar.Power.Holds (fun {s} v => nomatch v) p
-/
#guard_msgs in
#check @Hstar.Power.open_sound
/--
info: 'Hstar.Power.open_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.open_sound

/-! ## Hstar.Oracle.OpenTranslate -/

/--
info: @Hstar.Power.open_translation : ∀ {U : Type} (m : Hstar.Observation.Completion.Cut.Frame U) (db : U → Prop),
  m.Rules db →
    ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      m.seq db m.empty m.unit (m.enc (Hstar.Power.lower p))
-/
#guard_msgs in
#check @Hstar.Power.open_translation
/--
info: 'Hstar.Power.open_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.open_translation

/-! ## Hstar.Oracle.OrbitData -/

/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.foldNext : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    ∀ (f a x : Hstar.Observation.Completion) (n : ℕ),
      have u :=
        (Hstar.Observation.Completion.Shallow.Basis.concrete.foldWith
              (Hstar.Observation.Completion.Shallow.Splits.fold k) f a).app
          x;
      u.app (s.app (Hstar.Observation.Completion.Generation.run z s n)) =
        (a.app (u.app (Hstar.Observation.Completion.Generation.run z s n))).app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.foldNext
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.foldNext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.foldNext
/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.recognizes : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    ∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s)
            ((Hstar.Observation.Completion.Reflection.Finite.fixedTest k).app x) =
          Hstar.Observation.Completion.Generation.box.app x ↔
        ∃ n, Hstar.Observation.Completion.Generation.run z s n = x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.recognizes
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.recognizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.recognizes
/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.represent : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    ∀ (P : ℕ → Prop),
      ∃ p,
        (fun n => p.app (Hstar.Observation.Completion.Generation.run z s n) = Hstar.Observation.Completion.embed ⊥) = P
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.represent
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.represent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.represent

/-! ## Hstar.Oracle.OrbitEvaluation -/

/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.eval_term : ∀ {z s k : Hstar.Observation.Completion}
  {Γ : Hstar.Power.Ctx} {e : Hstar.Observation.Completion} {ρ : Hstar.Power.Env Γ},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    (Hstar.Observation.Completion.Shallow.Splits.Matches z s k e fun {s} => ρ) →
      ∀ (t : Hstar.Power.Term Γ Hstar.Power.Base.num),
        (Hstar.Observation.Completion.Shallow.transNum
                (Hstar.Observation.Completion.Shallow.Enumerated.language z s
                  (Hstar.Observation.Completion.Shallow.Splits.fold k))
                t).app
            e =
          Hstar.Observation.Completion.Generation.run z s (Hstar.Power.eval (fun {s} => ρ) t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.eval_term
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.eval_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.eval_term

/-! ## Hstar.Oracle.OrbitLaws -/

/--
info: Hstar.Observation.Completion.Generation.guard_at : ∀ (e f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Generation.guard e).app f =
    e.comp
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s))).app
        f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.guard_at
/--
info: 'Hstar.Observation.Completion.Generation.guard_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.guard_at
/--
info: Hstar.Observation.Completion.Generation.orbit_iterate : ∀ (z s : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.orbit z s =
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
          (Hstar.Observation.Completion.Orbit.shift (Hstar.Observation.Completion.Orbit.shift s))).app
      (Hstar.Observation.Completion.Generation.box.app z)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.orbit_iterate
/--
info: 'Hstar.Observation.Completion.Generation.orbit_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.orbit_iterate
/--
info: Hstar.Observation.Completion.Generation.orbit_transpose : ∀ (z s : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.orbit z s =
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app
            (Hstar.Observation.Completion.Orbit.shift s))).app
      z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.orbit_transpose
/--
info: 'Hstar.Observation.Completion.Generation.orbit_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.orbit_transpose
/--
info: Hstar.Observation.Completion.Generation.orbit_unfold : ∀ (z s : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.orbit z s =
    Hstar.Observation.Completion.Generation.box.app z ⊔
      (Hstar.Observation.Completion.Generation.orbit z s).comp (Hstar.Observation.Completion.Orbit.shift s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.orbit_unfold
/--
info: 'Hstar.Observation.Completion.Generation.orbit_unfold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.orbit_unfold
/--
info: Hstar.Observation.Completion.Generation.select_comp : ∀ (e p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Generation.select e p =
    e.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.select_comp
/--
info: 'Hstar.Observation.Completion.Generation.select_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.select_comp

/-! ## Hstar.Oracle.OrbitSplit -/

/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.iff_points : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k ↔
    k.app z = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k) ∧
      ∀ (n : ℕ),
        k.app (s.app (Hstar.Observation.Completion.Generation.run z s n)) =
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)).app
            (Hstar.Observation.Completion.Generation.run z s n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.iff_points
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.iff_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.iff_points
/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.probeBox : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    ∀ (n : ℕ),
      Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s)
          (Hstar.Observation.Completion.Shallow.Splits.probe k n) =
        Hstar.Observation.Completion.Generation.box.app (Hstar.Observation.Completion.Generation.run z s n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.probeBox
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.probeBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.probeBox
/--
info: @Hstar.Observation.Completion.Shallow.OrbitSplit.selectInspect : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.OrbitSplit z s k →
    ∀ (p q f : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s)
              (Hstar.Observation.Completion.Shallow.Splits.inspect k p q)).app
          f =
        p.app (f.app z) ⊔
          (Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s) q).app
            (f.comp s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.OrbitSplit.selectInspect
/--
info: 'Hstar.Observation.Completion.Shallow.OrbitSplit.selectInspect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.OrbitSplit.selectInspect

/-! ## Hstar.Oracle.OrbitStages -/

/--
info: @Hstar.Observation.Completion.Insertion.admits_decoder : ∀ {T : Hstar.Observation.Completion.DataPrograms ℕ}
  {s : Hstar.Observation.Completion},
  (∀ (n : ℕ), s.app (T.point n) = T.point (n + 1)) →
    Hstar.Observation.Completion.Shallow.OrbitSplit (T.point 0) s (Hstar.Observation.Completion.Insertion.decode T s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.admits_decoder
/--
info: 'Hstar.Observation.Completion.Insertion.admits_decoder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.admits_decoder
/--
info: @Hstar.Observation.Completion.Insertion.strict_extension : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {i : α} {d : Hstar.Observation.Completion.DataTerms}
  {z : Hstar.Term},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value z = A.point i →
      have a := Hstar.Observation.Completion.Insertion.powerAlphabet d z;
      a.OrbitValid ∧
        ∀ (k : Hstar.Observation.Completion),
          ¬Hstar.Observation.Completion.Shallow.Splits (Hstar.Observation.Completion.DataTerms.value a.z)
              (Hstar.Observation.Completion.DataTerms.value a.s) k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.strict_extension
/--
info: 'Hstar.Observation.Completion.Insertion.strict_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.strict_extension

/-! ## Hstar.Oracle.OrderCode -/

/--
info: Hstar.Semiset.bounds_le_iff : ∀ (x y : Hstar.Observation.Behavior),
  Hstar.Semiset.bounds x ≤ Hstar.Semiset.bounds y ↔ x = y
-/
#guard_msgs in
#check @Hstar.Semiset.bounds_le_iff
/--
info: 'Hstar.Semiset.bounds_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.bounds_le_iff
/--
info: Hstar.Semiset.pack_inf_counterexample : Hstar.Semiset.pack ({Hstar.Term.s} ∩ {Hstar.Term.k}) ≠
  Hstar.Semiset.pack {Hstar.Term.s} ⊓ Hstar.Semiset.pack {Hstar.Term.k}
-/
#guard_msgs in
#check @Hstar.Semiset.pack_inf_counterexample
/--
info: 'Hstar.Semiset.pack_inf_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.pack_inf_counterexample

/-! ## Hstar.Oracle.OrderSystemF -/

/--
info: @Hstar.Observation.Completion.OrderTests.canary : ∀ {t : Hstar.SystemF.Tm 0 0},
  Hstar.SystemF.HasType Fin.elim0 t (Hstar.SystemF.Certificate.natTy.arr Hstar.SystemF.Certificate.natTy) →
    Hstar.Observation.Completion.Church.Total
      (Hstar.Observation.Completion.embed
        (Hstar.SystemF.Certificate.close (Hstar.SystemF.Certificate.val (Hstar.SystemF.Certificate.erase t))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.canary
/--
info: 'Hstar.Observation.Completion.OrderTests.canary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.canary
/--
info: Hstar.Observation.Completion.OrderTests.empty : ∀ (f g : Hstar.Observation.Behavior),
  ¬Hstar.Observation.Completion.OrderTests.interp Fin.elim0 (Hstar.SystemF.Ty.var 0).all f g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.empty
/--
info: 'Hstar.Observation.Completion.OrderTests.empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.empty
/--
info: Hstar.Observation.Completion.OrderTests.endo_iff : ∀ (f : Hstar.Observation.Behavior),
  Hstar.Observation.Completion.OrderTests.interp Fin.elim0
      (Hstar.SystemF.Certificate.natTy.arr Hstar.SystemF.Certificate.natTy) f f ↔
    Hstar.Observation.Completion.Church.Total (Hstar.Observation.Completion.embed f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.endo_iff
/--
info: 'Hstar.Observation.Completion.OrderTests.endo_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.endo_iff
/--
info: @Hstar.Observation.Completion.OrderTests.fundamental : ∀ {n m : ℕ} {Γ : Fin m → Hstar.SystemF.Ty n}
  {p : Hstar.Observation.Behavior} {a : Hstar.SystemF.Ty n},
  Hstar.SystemF.Certificate.Derives Γ p a →
    ∀ (ρ : Fin n → Hstar.Observation.Completion.OrderTests.Test) (e d : Hstar.Observation.Behavior),
      Hstar.Observation.Completion.OrderTests.Related Γ ρ e d →
        Hstar.Observation.Completion.OrderTests.interp ρ a (p.app e) (p.app d)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.fundamental
/--
info: 'Hstar.Observation.Completion.OrderTests.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.fundamental
/--
info: Hstar.Observation.Completion.OrderTests.graph_iff : ∀ (f z x y : Hstar.Observation.Behavior),
  (Hstar.Observation.Completion.OrderTests.graph f z).holds x y ↔
    ∃ n, x = Hstar.SystemF.Certificate.run (Hstar.SystemF.Certificate.church n) f z ∧ y = Hstar.PartrecCompiler.num n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.graph_iff
/--
info: 'Hstar.Observation.Completion.OrderTests.graph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.graph_iff
/--
info: @Hstar.Observation.Completion.OrderTests.named : ∀ {n : ℕ} (ρ : Fin n → Hstar.Observation.Completion.OrderTests.Test)
  (a : Hstar.SystemF.Ty n),
  Hstar.Observation.Completion.OrderTests.Named (Hstar.Observation.Completion.OrderTests.interp ρ a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.named
/--
info: 'Hstar.Observation.Completion.OrderTests.named' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.named
/--
info: Hstar.Observation.Completion.OrderTests.natural_iff : ∀ (a b : Hstar.Observation.Behavior),
  Hstar.Observation.Completion.OrderTests.interp Fin.elim0 Hstar.SystemF.Certificate.natTy a b ↔
    ∃ n, a = Hstar.SystemF.Certificate.church n ∧ b = Hstar.SystemF.Certificate.church n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.natural_iff
/--
info: 'Hstar.Observation.Completion.OrderTests.natural_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.natural_iff
/--
info: @Hstar.Observation.Completion.OrderTests.specialize : ∀ {n : ℕ} (b : Hstar.SystemF.Ty (n + 1)) (a : Hstar.SystemF.Ty n)
  (ρ : Fin n → Hstar.Observation.Completion.OrderTests.Test) {f g : Hstar.Observation.Behavior},
  Hstar.Observation.Completion.OrderTests.interp ρ b.all f g →
    Hstar.Observation.Completion.OrderTests.interp ρ (b.instantiate a) f g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.specialize
/--
info: 'Hstar.Observation.Completion.OrderTests.specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.specialize

/-! ## Hstar.Oracle.OrderTests -/

/--
info: Hstar.Observation.Completion.OrderTests.arrow : ∀ (r : Hstar.SystemF.Certificate.Rel)
  {s : Hstar.SystemF.Certificate.Rel},
  Hstar.Observation.Completion.OrderTests.Named s →
    Hstar.Observation.Completion.OrderTests.Named (Hstar.SystemF.Certificate.arrow r s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.arrow
/--
info: 'Hstar.Observation.Completion.OrderTests.arrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.arrow
/--
info: @Hstar.Observation.Completion.OrderTests.intersection : ∀ {ι : Type} (r : ι → Hstar.SystemF.Certificate.Rel),
  (∀ (i : ι), Hstar.Observation.Completion.OrderTests.Named (r i)) →
    Hstar.Observation.Completion.OrderTests.Named fun x y => ∀ (i : ι), r i x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.intersection
/--
info: 'Hstar.Observation.Completion.OrderTests.intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.intersection
/--
info: Hstar.Observation.Completion.OrderTests.no_arrow_program : ¬∃ f g,
    ∀ (u : Hstar.Observation.Completion),
      f.app u ≤ g.app u ↔
        Hstar.SystemF.Certificate.arrow (Hstar.Observation.Completion.OrderTests.gate u).holds (fun x x_1 => False) ⊥ ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.no_arrow_program
/--
info: 'Hstar.Observation.Completion.OrderTests.no_arrow_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.no_arrow_program
/--
info: Hstar.Observation.Completion.OrderTests.separation : ∀ (r : Hstar.SystemF.Certificate.Rel),
  (∀ (x y : Hstar.Observation.Behavior),
      ¬r x y → ∃ p, (∀ (a b : Hstar.Observation.Behavior), r a b → p.holds a b) ∧ ¬p.holds x y) →
    Hstar.Observation.Completion.OrderTests.Named r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.OrderTests.separation
/--
info: 'Hstar.Observation.Completion.OrderTests.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.OrderTests.separation

/-! ## Hstar.Oracle.PairedLimits -/

/--
info: Hstar.Observation.Completion.Cut.paired_antitone : ∀ (f : Hstar.Observation.Completion)
  (g : (ℕ → Prop) → Hstar.Observation.Completion),
  (∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Cut.act f x = g (Hstar.Observation.Completion.Cut.reads x)) →
    Antitone g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.paired_antitone
/--
info: 'Hstar.Observation.Completion.Cut.paired_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.paired_antitone
/--
info: Hstar.Observation.Completion.Cut.paired_collapse : ∀ (f : Hstar.Observation.Completion)
  (g : (ℕ → Prop) → Hstar.Observation.Completion),
  (∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Cut.act f x = g (Hstar.Observation.Completion.Cut.reads x)) →
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.boundPairs)).app f =
      g fun x => False
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.paired_collapse
/--
info: 'Hstar.Observation.Completion.Cut.paired_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.paired_collapse

/-! ## Hstar.Oracle.PairedVerdicts -/

/--
info: Hstar.Observation.Completion.Cut.verdict_iff : ∀ (v : (ℕ → Prop) → Prop),
  (∃ f, Hstar.Observation.Completion.Cut.Verdict f v) ↔
    (∀ (p : ℕ → Prop), ¬v p) ∨ ∃ s, ∀ (p : ℕ → Prop), v p ↔ ∀ (n : ℕ), s n → p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.verdict_iff
/--
info: 'Hstar.Observation.Completion.Cut.verdict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.verdict_iff

/-! ## Hstar.Oracle.PartialQuotation -/

/--
info: @Hstar.Semiset.EGraph.applyPacked_not_le_view : ∀ {α : Type} (g : Hstar.Semiset.EGraph α)
  {value : α → Hstar.Observation.Behavior} (h : g.Sound value) {i j : α} [Finite α] {t u : Hstar.Term},
  g.lookup t = some i →
    g.lookup u = some j →
      ∀ (k : α), ¬Hstar.Semiset.applyPacked ((g.index h).spellings i) ((g.index h).spellings j) ≤ (g.index h).view k
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.applyPacked_not_le_view
/--
info: 'Hstar.Semiset.EGraph.applyPacked_not_le_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.applyPacked_not_le_view
/--
info: @Hstar.Semiset.EGraph.compare_lookup : ∀ {α : Type} (g : Hstar.Semiset.EGraph α)
  {value : α → Hstar.Observation.Behavior} (h : g.Sound value) {i j : α} {β : Type}
  (c : Hstar.Semiset.EGraph.Comparison α β) {t u : Hstar.Term},
  g.lookup t = some i →
    g.lookup u = some j →
      ∀ {x y : Hstar.Observation.OTerm},
        Hstar.QLess.meaning (g.rows c) x = (g.index h).view i →
          Hstar.QLess.meaning (g.rows c) y = (g.index h).view j →
            Hstar.QLess.meaning (g.rows c) (Hstar.Semiset.compareCode x y) = Hstar.QLess.verdict (c.passed i j)
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.compare_lookup
/--
info: 'Hstar.Semiset.EGraph.compare_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.compare_lookup
/--
info: @Hstar.Semiset.EGraph.qapp_view_le_iff : ∀ {α : Type} (g : Hstar.Semiset.EGraph α)
  {value : α → Hstar.Observation.Behavior} (h : g.Sound value) {i j k : α} {R : Hstar.QLess.Table}
  {x y : Hstar.Observation.OTerm},
  Hstar.QLess.meaning R x = (g.index h).view i →
    Hstar.QLess.meaning R y = (g.index h).view j →
      g.applyKey i j = some k →
        (Hstar.QLess.meaning R (Hstar.Semiset.qapp x y) ≤ (g.index h).view k ↔
          ∀ t ∈ (g.index h).spellings i,
            ∀ u ∈ (g.index h).spellings j,
              ∀ (v : Hstar.Term),
                (t.app u, Hstar.Term.k.app v) ∈ R → (v, Hstar.Term.k.app (t.app u)) ∈ R → g.lookup v = some k)
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.qapp_view_le_iff
/--
info: 'Hstar.Semiset.EGraph.qapp_view_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.qapp_view_le_iff
/--
info: @Hstar.Semiset.EGraph.rows_sound : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {value : α → Hstar.Observation.Behavior}
  (h : g.Sound value) {β : Type} (c : Hstar.Semiset.EGraph.Comparison α β),
  (∀ (i j : α), c.passed i j → (g.index h).Hit Hstar.QLess.qlessTable i j) → g.rows c ⊆ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.Semiset.EGraph.rows_sound
/--
info: 'Hstar.Semiset.EGraph.rows_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.EGraph.rows_sound
/--
info: @Hstar.Semiset.Index.hit_merge : ∀ {α β : Type} (g : Hstar.Semiset.Index α) {R : Hstar.QLess.Table}
  (g' : Hstar.Semiset.Index β) (m : α → β),
  (∀ (t : Hstar.Term), g'.lookup t = Option.map m (g.lookup t)) →
    ∀ (k l : β), g'.Hit R k l ↔ ∃ i j, m i = k ∧ m j = l ∧ g.Hit R i j
-/
#guard_msgs in
#check @Hstar.Semiset.Index.hit_merge
/--
info: 'Hstar.Semiset.Index.hit_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.hit_merge
/--
info: @Hstar.Semiset.Index.hit_sound : ∀ {α : Type} (g : Hstar.Semiset.Index α) {R : Hstar.QLess.Table} {i j : α},
  R ⊆ Hstar.QLess.qlessTable →
    g.Hit R i j → ∀ {t u : Hstar.Term}, g.lookup t = some i → g.lookup u = some j → (t, u) ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.Semiset.Index.hit_sound
/--
info: 'Hstar.Semiset.Index.hit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.hit_sound
/--
info: @Hstar.Semiset.Index.stable_iff : ∀ {α : Type} (g : Hstar.Semiset.Index α) {R : Hstar.QLess.Table} {i j : α},
  g.Stable R i j ↔ ∀ t ∈ g.spellings i, ∀ u ∈ g.spellings j, (t, u) ∈ R ↔ g.Hit R i j
-/
#guard_msgs in
#check @Hstar.Semiset.Index.stable_iff
/--
info: 'Hstar.Semiset.Index.stable_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.stable_iff
/--
info: @Hstar.Semiset.Index.stable_step : ∀ {α : Type} (g : Hstar.Semiset.Index α) (R : Hstar.QLess.Table) (i j : α),
  g.Stable (Hstar.QLess.step R) i j
-/
#guard_msgs in
#check @Hstar.Semiset.Index.stable_step
/--
info: 'Hstar.Semiset.Index.stable_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Index.stable_step
/--
info: @Hstar.Semiset.compareCode_at : ∀ {R : Hstar.QLess.Table} {x y : Hstar.Observation.OTerm} {s r : Set Hstar.Term},
  Hstar.QLess.meaning R x = Hstar.Semiset.pack s →
    Hstar.QLess.meaning R y = Hstar.Semiset.pack r →
      Hstar.QLess.meaning R (Hstar.Semiset.compareCode x y) = Hstar.QLess.verdict (∃ t ∈ s, ∃ u ∈ r, (t, u) ∈ R)
-/
#guard_msgs in
#check @Hstar.Semiset.compareCode_at
/--
info: 'Hstar.Semiset.compareCode_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.compareCode_at
/--
info: @Hstar.Semiset.qapp_at_le_iff : ∀ {R : Hstar.QLess.Table} {x y : Hstar.Observation.OTerm} {s r : Set Hstar.Term},
  Hstar.QLess.meaning R x = Hstar.Semiset.pack s →
    Hstar.QLess.meaning R y = Hstar.Semiset.pack r →
      ∀ (z : Set Hstar.Term),
        Hstar.QLess.meaning R (Hstar.Semiset.qapp x y) ≤ Hstar.Semiset.pack z ↔
          ∀ t ∈ s, ∀ u ∈ r, Hstar.Semiset.neighbors R (t.app u) ⊆ z
-/
#guard_msgs in
#check @Hstar.Semiset.qapp_at_le_iff
/--
info: 'Hstar.Semiset.qapp_at_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.qapp_at_le_iff
/--
info: Hstar.Semiset.sound_not_stable : ∃ g, ∃ R ⊆ Hstar.QLess.qlessTable, ¬g.Stable R ⊥ ⊥
-/
#guard_msgs in
#check @Hstar.Semiset.sound_not_stable
/--
info: 'Hstar.Semiset.sound_not_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.sound_not_stable

/-! ## Hstar.Oracle.PeanoInterpretation -/

/--
info: Hstar.Observation.Completion.Peano.addRelIsFun : Hstar.Observation.Completion.Peano.IsFunRel
  Hstar.Observation.Completion.Peano.paTheory Hstar.Observation.Completion.Peano.addRel
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Peano.addRelIsFun
/--
info: 'Hstar.Observation.Completion.Peano.addRelIsFun' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Peano.addRelIsFun
/--
info: @Hstar.Observation.Completion.Peano.interpretPA : {n : ℕ} →
  {φ : Hstar.Observation.Completion.Peano.PAForm n} →
    Hstar.Observation.Completion.Peano.PADeriv φ →
      Hstar.Observation.Completion.RelHorn.RelProof Hstar.Observation.Completion.Peano.paTheory
        (Hstar.Observation.Completion.RelHorn.RPred.top (Hstar.Observation.Completion.Peano.natVec n))
        (Hstar.Observation.Completion.Peano.translateForm φ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Peano.interpretPA
/--
info: 'Hstar.Observation.Completion.Peano.interpretPA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Peano.interpretPA
/--
info: Hstar.Observation.Completion.Peano.mulRelIsFun : Hstar.Observation.Completion.Peano.IsFunRel
  Hstar.Observation.Completion.Peano.paTheory Hstar.Observation.Completion.Peano.mulRel
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Peano.mulRelIsFun
/--
info: 'Hstar.Observation.Completion.Peano.mulRelIsFun' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Peano.mulRelIsFun
/--
info: @Hstar.Observation.Completion.Peano.pa_sound_in_completion : ∀ {n : ℕ} {φ : Hstar.Observation.Completion.Peano.PAForm n}
  (d : Hstar.Observation.Completion.Peano.PADeriv φ) (v : Fin n → ℕ), Hstar.Observation.Completion.Peano.evalForm v φ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Peano.pa_sound_in_completion
/--
info: 'Hstar.Observation.Completion.Peano.pa_sound_in_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Peano.pa_sound_in_completion
/--
info: @Hstar.Observation.Completion.Peano.translateForm_prop_iff : ∀ {n : ℕ} (φ : Hstar.Observation.Completion.Peano.PAForm n)
  (v : (Hstar.Observation.Completion.Peano.natVec n).Carrier),
  Hstar.Observation.Completion.RelHorn.RPred.prop Hstar.Observation.Completion.Peano.paEnv
      (Hstar.Observation.Completion.Peano.translateForm φ) v ↔
    Hstar.Observation.Completion.Peano.evalForm (Hstar.Observation.Completion.Peano.vecToFin n v) φ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Peano.translateForm_prop_iff
/--
info: 'Hstar.Observation.Completion.Peano.translateForm_prop_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Peano.translateForm_prop_iff

/-! ## Hstar.Oracle.PositiveInductive -/

/--
info: @Hstar.Observation.Completion.PosInd.MuProof.sound : ∀ {A : Hstar.Observation.Completion.RelHorn.RType}
  {p q : Hstar.Observation.Completion.RelHorn.RPred A} (d : Hstar.Observation.Completion.PosInd.MuProof p q),
  Hstar.Observation.Completion.RelHorn.RPred.sem Hstar.Observation.Completion.PosInd.id1Env p ≤
    Hstar.Observation.Completion.RelHorn.RPred.sem Hstar.Observation.Completion.PosInd.id1Env q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.MuProof.sound
/--
info: 'Hstar.Observation.Completion.PosInd.MuProof.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.MuProof.sound
/--
info: Hstar.Observation.Completion.PosInd.disjunctive_not_box_representable : ¬∃ D R,
    ∀ (Q : ℕ → Prop) (n : ℕ),
      Hstar.Observation.Completion.PosInd.disjOp Q n ↔ Hstar.Observation.Completion.PosInd.boxOpProp D R Q n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.disjunctive_not_box_representable
/--
info: 'Hstar.Observation.Completion.PosInd.disjunctive_not_box_representable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.disjunctive_not_box_representable
/--
info: Hstar.Observation.Completion.PosInd.existential_not_box_representable : ¬∃ D R,
    ∀ (Q : ℕ → Prop) (n : ℕ),
      Hstar.Observation.Completion.PosInd.existsOp Q n ↔ Hstar.Observation.Completion.PosInd.boxOpProp D R Q n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.existential_not_box_representable
/--
info: 'Hstar.Observation.Completion.PosInd.existential_not_box_representable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.existential_not_box_representable
/--
info: @Hstar.Observation.Completion.PosInd.id1_sound_in_completion : ∀ {n : ℕ}
  {φ : Hstar.Observation.Completion.PosInd.ID1Form n} (d : Hstar.Observation.Completion.PosInd.ID1Deriv φ)
  (v : Fin n → ℕ), Hstar.Observation.Completion.PosInd.evalID1 v φ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.id1_sound_in_completion
/--
info: 'Hstar.Observation.Completion.PosInd.id1_sound_in_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.id1_sound_in_completion
/--
info: @Hstar.Observation.Completion.PosInd.interpretID1 : {n : ℕ} →
  {φ : Hstar.Observation.Completion.PosInd.ID1Form n} →
    Hstar.Observation.Completion.PosInd.ID1Deriv φ →
      Hstar.Observation.Completion.PosInd.MuProof
        (Hstar.Observation.Completion.RelHorn.RPred.top (Hstar.Observation.Completion.Peano.natVec n))
        (Hstar.Observation.Completion.PosInd.translateID1 φ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.interpretID1
/--
info: 'Hstar.Observation.Completion.PosInd.interpretID1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.interpretID1
/--
info: @Hstar.Observation.Completion.PosInd.lfpClass_eq_igPred : ∀ {α : Type}
  {T : Hstar.Observation.Completion.DiscreteTestable α} {D : α → Prop} {R : α × α → Prop}
  {d r : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable D d →
    Hstar.Observation.Completion.Classifies (T.prod T).toTestable R r →
      Hstar.Observation.Completion.PosInd.lfpClass T (Hstar.Observation.Completion.PosInd.boxOpProp D R) =
        Hstar.Observation.Completion.igPred T d r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.lfpClass_eq_igPred
/--
info: 'Hstar.Observation.Completion.PosInd.lfpClass_eq_igPred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.lfpClass_eq_igPred
/--
info: @Hstar.Observation.Completion.PosInd.translateID1_prop_iff : ∀ {n : ℕ}
  (φ : Hstar.Observation.Completion.PosInd.ID1Form n) (v : (Hstar.Observation.Completion.Peano.natVec n).Carrier),
  Hstar.Observation.Completion.RelHorn.RPred.prop Hstar.Observation.Completion.PosInd.id1Env
      (Hstar.Observation.Completion.PosInd.translateID1 φ) v ↔
    Hstar.Observation.Completion.PosInd.evalID1 (Hstar.Observation.Completion.Peano.vecToFin n v) φ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PosInd.translateID1_prop_iff
/--
info: 'Hstar.Observation.Completion.PosInd.translateID1_prop_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PosInd.translateID1_prop_iff

/-! ## Hstar.Oracle.PowerArithmetic -/

/--
info: @Hstar.Power.Inc.comprehend : {Γ : Hstar.Power.Ctx} →
  {l : Hstar.Power.Scope} →
    (b : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)) →
      Hstar.Power.Allowed l b → Hstar.Power.Inc l Hstar.Power.one (Hstar.Power.comprehension b)
-/
#guard_msgs in
#check @Hstar.Power.Inc.comprehend
/--
info: 'Hstar.Power.Inc.comprehend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.Inc.comprehend
/--
info: @Hstar.Power.consistent : ∀ {Γ : Hstar.Power.Ctx} {l : Hstar.Power.Scope},
  IsEmpty (Hstar.Power.Inc l Hstar.Power.one Hstar.Power.Expr.bot)
-/
#guard_msgs in
#check @Hstar.Power.consistent
/--
info: 'Hstar.Power.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.consistent
/--
info: @Hstar.Power.interpretACA : {Γ : Hstar.Power.Ctx} →
  {p : Hstar.Power.Pred Γ} →
    Hstar.Power.Deriv Hstar.Power.Scope.arithmetic p → Hstar.Power.Inc Hstar.Power.Scope.arithmetic Hstar.Power.one p
-/
#guard_msgs in
#check @Hstar.Power.interpretACA
/--
info: 'Hstar.Power.interpretACA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.interpretACA
/--
info: @Hstar.Power.interpretZ2 : {Γ : Hstar.Power.Ctx} →
  {p : Hstar.Power.Pred Γ} →
    Hstar.Power.Deriv Hstar.Power.Scope.full p → Hstar.Power.Inc Hstar.Power.Scope.full Hstar.Power.one p
-/
#guard_msgs in
#check @Hstar.Power.interpretZ2
/--
info: 'Hstar.Power.interpretZ2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.interpretZ2

/-! ## Hstar.Oracle.PowerBridge -/

/--
info: @Hstar.Power.least_section : ∀ {Γ : Hstar.Power.Ctx} (ρ : Hstar.Power.Env Γ) (f : Hstar.Power.Operator Γ),
  Hstar.Power.sectionClass (fun {s} => ρ) (Hstar.Power.extn (Hstar.Power.least f)) =
    Hstar.Observation.Completion.PosInd.lfpClass Hstar.Observation.Completion.DiscreteTestable.nat fun X =>
      Hstar.Power.eval (fun {s} => Hstar.Power.push (fun {s} => ρ) X) f
-/
#guard_msgs in
#check @Hstar.Power.least_section
/--
info: 'Hstar.Power.least_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.least_section
/--
info: @Hstar.Power.section_le_all_iff : ∀ {Γ : Hstar.Power.Ctx} {s : Hstar.Power.Base} (ρ : Hstar.Power.Env Γ)
  (q : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)) (p : Hstar.Power.Pred (s :: Hstar.Power.Base.num :: Γ)),
  Hstar.Power.sectionClass (fun {s} => ρ) q ≤ Hstar.Power.sectionClass (fun {s} => ρ) (Hstar.Power.Expr.all s p) ↔
    ∀ (x : Hstar.Power.Val s),
      Hstar.Power.sectionClass (fun {s} => ρ) q ≤
        Hstar.Power.sectionClass (fun {s_1} => Hstar.Power.push (fun {s} => ρ) x)
          (Hstar.Power.ren (fun {s_1} => Hstar.Power.exchange) p)
-/
#guard_msgs in
#check @Hstar.Power.section_le_all_iff
/--
info: 'Hstar.Power.section_le_all_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.section_le_all_iff

/-! ## Hstar.Oracle.PowerLimit -/

/--
info: @Hstar.Observation.Completion.HasKernels.countable : ∀ {D : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.HasKernels D → Countable { x // D x }
-/
#guard_msgs in
#check @Hstar.Observation.Completion.HasKernels.countable
/--
info: 'Hstar.Observation.Completion.HasKernels.countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.HasKernels.countable
/--
info: @Hstar.Observation.Completion.no_kernels_for_sets : ∀ {D : Hstar.Observation.Completion → Prop}
  (read : { x // D x } → Set ℕ), Function.Surjective read → ¬Hstar.Observation.Completion.HasKernels D
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_kernels_for_sets
/--
info: 'Hstar.Observation.Completion.no_kernels_for_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_kernels_for_sets
/--
info: Hstar.Observation.Completion.no_second_power : ∀ (read : Hstar.Observation.Completion → Set (Set ℕ)),
  ¬Function.Surjective read
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_second_power
/--
info: 'Hstar.Observation.Completion.no_second_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_second_power

/-! ## Hstar.Oracle.PowerTower -/

/--
info: @Hstar.Power.compileClosure : {Γ : Hstar.Power.Ctx} →
  (p : Hstar.Power.Positive (Hstar.Power.Base.num :: Γ)) →
    Hstar.Power.Proves Hstar.Power.one (Hstar.Power.closureFormula p)
-/
#guard_msgs in
#check @Hstar.Power.compileClosure
/--
info: 'Hstar.Power.compileClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.compileClosure
/--
info: @Hstar.Power.compileLeast : {Γ : Hstar.Power.Ctx} →
  (p : Hstar.Power.Positive (Hstar.Power.Base.num :: Γ)) →
    (q : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)) →
      Hstar.Power.Proves Hstar.Power.one (Hstar.Power.leastFormula p q)
-/
#guard_msgs in
#check @Hstar.Power.compileLeast
/--
info: 'Hstar.Power.compileLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.compileLeast
/--
info: @Hstar.Power.interpretStage : {Γ : Hstar.Power.Ctx} →
  {n : ℕ} →
    {q : Hstar.Power.Pred Γ} → Hstar.Power.Hilbert (Hstar.Power.StageAx n) q → Hstar.Power.Proves Hstar.Power.one q
-/
#guard_msgs in
#check @Hstar.Power.interpretStage
/--
info: 'Hstar.Power.interpretStage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.interpretStage
/--
info: @Hstar.Power.numerical : {Γ : Hstar.Power.Ctx} →
  {l : Hstar.Power.Scope} →
    (p : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)) →
      Hstar.Power.Allowed l p → Hstar.Power.Inc l Hstar.Power.one (Hstar.Power.numberInd p)
-/
#guard_msgs in
#check @Hstar.Power.numerical
/--
info: 'Hstar.Power.numerical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.numerical

/-! ## Hstar.Oracle.PredicateAlgebra -/

/--
info: @Hstar.Observation.Completion.and_impl_adjunction : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {R P Q : α → Prop} {r p q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable R r →
    Hstar.Observation.Completion.Classifies T.toTestable P p →
      Hstar.Observation.Completion.Classifies T.toTestable Q q →
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app r).app p ≤ q ↔
          r ≤ Hstar.Observation.Completion.implClass T p q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.and_impl_adjunction
/--
info: 'Hstar.Observation.Completion.and_impl_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.and_impl_adjunction
/--
info: @Hstar.Observation.Completion.beckChevalley_existsFst : ∀ {α α' β : Type}
  {T₁' : Hstar.Observation.Completion.DiscreteTestable α'} {T₁ : Hstar.Observation.Completion.DiscreteTestable α}
  {T₂ : Hstar.TestingLogic.Testable β} {P : α × β → Prop} {p m : Hstar.Observation.Completion} {φ : α' → α},
  Hstar.Observation.Completion.Classifies (T₁.prod T₂) P p →
    (∀ (a' : α'),
        m.app (Hstar.Observation.Completion.embed (T₁'.encode a')) =
          Hstar.Observation.Completion.embed (T₁.encode (φ a'))) →
      Hstar.Observation.Completion.pullbackClass T₁'.toTestable m (Hstar.Observation.Completion.existsFst T₁ T₂ p) =
        Hstar.Observation.Completion.existsFst T₁' T₂
          (Hstar.Observation.Completion.pullbackClass (T₁'.prod T₂) m.prodMapL p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.beckChevalley_existsFst
/--
info: 'Hstar.Observation.Completion.beckChevalley_existsFst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.beckChevalley_existsFst
/--
info: @Hstar.Observation.Completion.beckChevalley_forallFst : ∀ {α α' β : Type}
  {T₁' : Hstar.Observation.Completion.DiscreteTestable α'} {T₁ : Hstar.Observation.Completion.DiscreteTestable α}
  {T₂ : Hstar.Observation.Completion.DiscreteTestable β} {P : α × β → Prop} {p m : Hstar.Observation.Completion}
  {φ : α' → α},
  Hstar.Observation.Completion.Classifies (T₁.prod T₂).toTestable P p →
    (∀ (a' : α'),
        m.app (Hstar.Observation.Completion.embed (T₁'.encode a')) =
          Hstar.Observation.Completion.embed (T₁.encode (φ a'))) →
      Hstar.Observation.Completion.pullbackClass T₁'.toTestable m (Hstar.Observation.Completion.forallFst T₁ T₂ p) =
        Hstar.Observation.Completion.forallFst T₁' T₂
          (Hstar.Observation.Completion.pullbackClass (T₁'.prod T₂).toTestable m.prodMapL p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.beckChevalley_forallFst
/--
info: 'Hstar.Observation.Completion.beckChevalley_forallFst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.beckChevalley_forallFst
/--
info: @Hstar.Observation.Completion.exists_frobenius : ∀ {α β : Type} {T₁ : Hstar.TestingLogic.Testable α}
  {T₂ : Hstar.Observation.Completion.DiscreteTestable β} {P : α → Prop} {Q : β → Prop}
  {m p q : Hstar.Observation.Completion} {φ : α → β},
  Hstar.Observation.Completion.Classifies T₁ P p →
    Hstar.Observation.Completion.Classifies T₂.toTestable Q q →
      (∀ (a : α),
          m.app (Hstar.Observation.Completion.embed (T₁.encode a)) =
            Hstar.Observation.Completion.embed (T₂.encode (φ a))) →
        Hstar.Observation.Completion.existsClass T₁ T₂ m
            (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app p).app
              (Hstar.Observation.Completion.pullbackClass T₁ m q)) =
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app
                (Hstar.Observation.Completion.existsClass T₁ T₂ m p)).app
            q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.exists_frobenius
/--
info: 'Hstar.Observation.Completion.exists_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.exists_frobenius
/--
info: @Hstar.Observation.Completion.exists_pullback_adjunction : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {P : α → Prop} {Q : β → Prop} {m p q : Hstar.Observation.Completion} {φ : α → β},
  Hstar.Observation.Completion.Classifies T₁.toTestable P p →
    Hstar.Observation.Completion.Classifies T₂.toTestable Q q →
      (∀ (a : α),
          m.app (Hstar.Observation.Completion.embed (T₁.encode a)) =
            Hstar.Observation.Completion.embed (T₂.encode (φ a))) →
        (Hstar.Observation.Completion.existsClass T₁.toTestable T₂ m p ≤ q ↔
          p ≤ Hstar.Observation.Completion.pullbackClass T₁.toTestable m q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.exists_pullback_adjunction
/--
info: 'Hstar.Observation.Completion.exists_pullback_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.exists_pullback_adjunction
/--
info: @Hstar.Observation.Completion.natProd_snd_induct : ∀ {Q : ℕ × ℕ → Prop} {q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies
      (Hstar.Observation.Completion.DiscreteTestable.nat.prod
          Hstar.Observation.Completion.DiscreteTestable.nat).toTestable
      Q q →
    Hstar.Observation.Completion.pullSnd Hstar.TestingLogic.Testable.nat Hstar.TestingLogic.Testable.nat
          Hstar.Observation.Completion.zeroClass ≤
        q →
      q ≤
          Hstar.Observation.Completion.pullbackClass
            (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat)
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)).prodMapR q →
        Hstar.Observation.Completion.topClass (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat) ≤ q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natProd_snd_induct
/--
info: 'Hstar.Observation.Completion.natProd_snd_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natProd_snd_induct
/--
info: @Hstar.Observation.Completion.negClass_negClass : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P : α → Prop} {p : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P p →
    Hstar.Observation.Completion.negClass T (Hstar.Observation.Completion.negClass T p) = p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.negClass_negClass
/--
info: 'Hstar.Observation.Completion.negClass_negClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.negClass_negClass
/--
info: @Hstar.Observation.Completion.pullback_forall_adjunction : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {P : α → Prop} {Q : β → Prop} {m p q : Hstar.Observation.Completion} {φ : α → β},
  Hstar.Observation.Completion.Classifies T₁.toTestable P p →
    Hstar.Observation.Completion.Classifies T₂.toTestable Q q →
      (∀ (a : α),
          m.app (Hstar.Observation.Completion.embed (T₁.encode a)) =
            Hstar.Observation.Completion.embed (T₂.encode (φ a))) →
        (Hstar.Observation.Completion.pullbackClass T₁.toTestable m q ≤ p ↔
          q ≤ Hstar.Observation.Completion.forallClass T₁ T₂ φ p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.pullback_forall_adjunction
/--
info: 'Hstar.Observation.Completion.pullback_forall_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.pullback_forall_adjunction

/-! ## Hstar.Oracle.PredicateSpace -/

/--
info: @Hstar.Observation.Completion.Normalizes.compatible : ∀ {α : Type} {x : α → Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion} (h : Hstar.Observation.Completion.Normalizes x d), h.projection.JoinCompatible
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Normalizes.compatible
/--
info: 'Hstar.Observation.Completion.Normalizes.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Normalizes.compatible
/--
info: @Hstar.Observation.Completion.Normalizes.idem : ∀ {α : Type} {x : α → Hstar.Observation.Completion}
  {d : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Normalizes x d → ∀ (p : Hstar.Observation.Completion), d.app (d.app p) = d.app p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Normalizes.idem
/--
info: 'Hstar.Observation.Completion.Normalizes.idem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Normalizes.idem
/--
info: @Hstar.Observation.Completion.PredicateSpace.generates_iff : ∀ {α β : Type}
  (A : Hstar.Observation.Completion.PredicateSpace α) (B : Hstar.Observation.Completion.PredicateSpace β)
  (a b p : Hstar.Observation.Completion),
  A.projection.Generates B.projection a b p ↔ ∀ (X : Set α), (B.op A a) X ⊆ (B.op A b) X → A.extent p ⊆ X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.generates_iff
/--
info: 'Hstar.Observation.Completion.PredicateSpace.generates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.generates_iff
/--
info: @Hstar.Observation.Completion.PredicateSpace.norm_order : ∀ {α β : Type}
  (A : Hstar.Observation.Completion.PredicateSpace α) (B : Hstar.Observation.Completion.PredicateSpace β)
  (f g : Hstar.Observation.Completion),
  A.projection.norm B.projection f ≤ A.projection.norm B.projection g ↔ ∀ (X : Set β), (A.op B g) X ⊆ (A.op B f) X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.norm_order
/--
info: 'Hstar.Observation.Completion.PredicateSpace.norm_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.norm_order
/--
info: @Hstar.Observation.Completion.PredicateSpace.total_iff : ∀ {α : Type}
  (A : Hstar.Observation.Completion.PredicateSpace α) (f : Hstar.Observation.Completion),
  A.projection.Total f ↔ OrderHom.lfp (A.op A f) = Set.univ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.total_iff
/--
info: 'Hstar.Observation.Completion.PredicateSpace.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.total_iff

/-! ## Hstar.Oracle.PrincipalFolds -/

/--
info: @Hstar.Observation.Completion.Principal.fold : ∀ {domain : Hstar.Observation.Completion → Hstar.Observation.Completion}
  {step : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Principal.Action domain step →
    (Hstar.Observation.Completion.Principal.all fun x => Hstar.Observation.Completion.Principal.arr (domain x) x) =
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).comp step
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.fold
/--
info: 'Hstar.Observation.Completion.Principal.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.fold
/--
info: @Hstar.Observation.Completion.Principal.iterate : ∀
  {domain : Hstar.Observation.Completion → Hstar.Observation.Completion} {step : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Principal.Action domain step →
    (Hstar.Observation.Completion.Principal.all fun x =>
        Hstar.Observation.Completion.Principal.arr (domain x) (Hstar.Observation.Completion.Principal.arr x x)) =
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).comp step
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.iterate
/--
info: 'Hstar.Observation.Completion.Principal.iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.iterate
/--
info: Hstar.Observation.Completion.Principal.trees : (Hstar.Observation.Completion.Principal.all fun x =>
    Hstar.Observation.Completion.Principal.arr
      (Hstar.Observation.Completion.Principal.arr x (Hstar.Observation.Completion.Principal.arr x x))
      (Hstar.Observation.Completion.Principal.arr x x)) =
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).comp
    (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.w))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.trees
/--
info: 'Hstar.Observation.Completion.Principal.trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.trees

/-! ## Hstar.Oracle.PrincipalSystemF -/

/--
info: Hstar.Observation.Completion.Principal.diagonal_joint : ((Hstar.Observation.Completion.embed
              (Hstar.Algebra.denote Hstar.Term.w)).app
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)) ≤
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure) ∧
  Hstar.Observation.Completion.Church.Total
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.w)).app
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.diagonal_joint
/--
info: 'Hstar.Observation.Completion.Principal.diagonal_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.diagonal_joint
/--
info: @Hstar.Observation.Completion.Principal.fundamental : ∀ {n m : ℕ} {Γ : Fin m → Hstar.SystemF.Ty n}
  {p : Hstar.Observation.Behavior} {a : Hstar.SystemF.Ty n},
  Hstar.SystemF.Certificate.Derives Γ p a →
    ∀ (ρ : Fin n → Hstar.Observation.Completion) (e : Hstar.Observation.Behavior),
      Hstar.Observation.Completion.Principal.Bounded Γ ρ e →
        Hstar.Observation.Completion.embed (p.app e) ≤ Hstar.Observation.Completion.Principal.interp ρ a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.fundamental
/--
info: 'Hstar.Observation.Completion.Principal.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.fundamental

/-! ## Hstar.Oracle.PrincipalTypes -/

/--
info: Hstar.Observation.Completion.Principal.all_fixed : (Hstar.Observation.Completion.Principal.all fun a =>
    Hstar.Observation.Completion.Principal.arr (Hstar.Observation.Completion.Principal.arr a a) a) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.all_fixed
/--
info: 'Hstar.Observation.Completion.Principal.all_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.all_fixed
/--
info: Hstar.Observation.Completion.Principal.all_intersection : (Hstar.Observation.Completion.Principal.all fun a =>
    Hstar.Observation.Completion.Principal.arr (Hstar.Observation.Completion.Principal.arr a a)
      (Hstar.Observation.Completion.Principal.arr (Hstar.Observation.Completion.Principal.arr a a)
        (Hstar.Observation.Completion.Principal.arr a a))) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.intersection)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.all_intersection
/--
info: 'Hstar.Observation.Completion.Principal.all_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.all_intersection
/--
info: Hstar.Observation.Completion.Principal.all_iterator : (Hstar.Observation.Completion.Principal.all fun a =>
    Hstar.Observation.Completion.Principal.arr (Hstar.Observation.Completion.Principal.arr a a)
      (Hstar.Observation.Completion.Principal.arr a a)) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.all_iterator
/--
info: 'Hstar.Observation.Completion.Principal.all_iterator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.all_iterator
/--
info: Hstar.Observation.Completion.Principal.all_subs : (Hstar.Observation.Completion.Principal.all fun a =>
    Hstar.Observation.Completion.Principal.all fun b =>
      Hstar.Observation.Completion.Principal.all fun d =>
        Hstar.Observation.Completion.Principal.arr
          (Hstar.Observation.Completion.Principal.arr a (Hstar.Observation.Completion.Principal.arr b d))
          (Hstar.Observation.Completion.Principal.arr (Hstar.Observation.Completion.Principal.arr a b)
            (Hstar.Observation.Completion.Principal.arr a d))) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.all_subs
/--
info: 'Hstar.Observation.Completion.Principal.all_subs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.all_subs

/-! ## Hstar.Oracle.ProductPrograms -/

/--
info: @Hstar.Observation.Completion.DataPrograms.Inside.prod : ∀ {α β : Type} {M : Hstar.Observation.Completion → Prop}
  {A : Hstar.Observation.Completion.DataPrograms α} {D : Hstar.Observation.Completion.DataPrograms β},
  A.Inside M → D.Inside M → Hstar.Observation.Completion.Reflection.ClosedPrograms M → (A.prod D).Inside M
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Inside.prod
/--
info: 'Hstar.Observation.Completion.DataPrograms.Inside.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Inside.prod
/--
info: Hstar.Observation.Completion.DataPrograms.pairTest_at : ∀ (a b x y u v : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.DataPrograms.pairTest.app a).app b).app (x.pair y)).app (u.pair v) =
    ((a.app x).app u).app ((b.app y).app v)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.pairTest_at
/--
info: 'Hstar.Observation.Completion.DataPrograms.pairTest_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.pairTest_at

/-! ## Hstar.Oracle.Profile -/

/--
info: @Hstar.Observation.Completion.Decides.hyper : ∀ {f g : Hstar.Observation.Behavior} {t : Hstar.Term} {p : ℕ → Prop},
  ((Hstar.Observation.Completion.embed f).covariantSup (Hstar.Observation.Completion.embed g)).Decides t p →
    Hstar.EffectiveHierarchy.Hyperarithmetical p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Decides.hyper
/--
info: 'Hstar.Observation.Completion.Decides.hyper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Decides.hyper
/--
info: Hstar.Observation.Completion.covariantSup_coanalytic : ∀ (f g : Hstar.Observation.Behavior) {m : ℕ → Hstar.Term},
  (Primrec fun n => Hstar.PartrecCompiler.encodeTerm (m n)) →
    ∀ {a : ℕ → List Hstar.Term},
      (Primrec fun n => List.map Hstar.PartrecCompiler.encodeTerm (a n)) →
        Hstar.EffectiveHierarchy.Coanalytic fun n =>
          List.map Hstar.Observation.Code.ofTerm (a n) ∈
            ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote (m n))).app
                ((Hstar.Observation.Completion.embed f).covariantSup (Hstar.Observation.Completion.embed g))).carrier
-/
#guard_msgs in
#check @Hstar.Observation.Completion.covariantSup_coanalytic
/--
info: 'Hstar.Observation.Completion.covariantSup_coanalytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.covariantSup_coanalytic

/-! ## Hstar.Oracle.ProjectionAlgebra -/

/--
info: @Hstar.Observation.Completion.Projection.Total.rotate : ∀ {P Q : Hstar.Observation.Completion.Projection}
  {f g : Hstar.Observation.Completion},
  Q.Total (P.through g f) → (P.norm Q f).app (Hstar.Observation.Completion.embed ⊥) = P.base → P.Total (Q.through f g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.Total.rotate
/--
info: 'Hstar.Observation.Completion.Projection.Total.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.Total.rotate
/--
info: @Hstar.Observation.Completion.Projection.Total.simulate : ∀ {P Q : Hstar.Observation.Completion.Projection}
  {f g : Hstar.Observation.Completion},
  Q.Total g →
    ∀ {r l : Hstar.Observation.Completion},
      Q.norm P (P.through r f) ≤ Q.norm P (Q.through g r) →
        P.pr ≤ P.norm P (Q.through l r) → (P.norm Q l).app (Hstar.Observation.Completion.embed ⊥) = P.base → P.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.Total.simulate
/--
info: 'Hstar.Observation.Completion.Projection.Total.simulate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.Total.simulate
/--
info: Hstar.Observation.Completion.Projection.norm_through : ∀ (P Q R : Hstar.Observation.Completion.Projection)
  (f g : Hstar.Observation.Completion), P.norm R (Q.through f g) = (P.norm Q f).comp (Q.norm R g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.norm_through
/--
info: 'Hstar.Observation.Completion.Projection.norm_through' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.norm_through
/--
info: Hstar.Observation.Completion.Projection.total_square : ∀ (P : Hstar.Observation.Completion.Projection)
  (f : Hstar.Observation.Completion), P.Total (P.through f f) ↔ P.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.total_square
/--
info: 'Hstar.Observation.Completion.Projection.total_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.total_square

/-! ## Hstar.Oracle.ProjectionClosure -/

/--
info: Hstar.Observation.Completion.Projection.paths_least : ∀ (P : Hstar.Observation.Completion.Projection)
  {f x y : Hstar.Observation.Completion},
  P.pr.app x ≤ P.pr.app y → (P.norm P f).app y ≤ P.pr.app y → (P.norm P (P.paths f)).app x ≤ P.pr.app y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.paths_least
/--
info: 'Hstar.Observation.Completion.Projection.paths_least' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.paths_least
/--
info: Hstar.Observation.Completion.Projection.paths_projection : ∀ (P : Hstar.Observation.Completion.Projection)
  (f x : Hstar.Observation.Completion),
  (P.norm P (P.paths f)).app ((P.norm P (P.paths f)).app x) = (P.norm P (P.paths f)).app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.paths_projection
/--
info: 'Hstar.Observation.Completion.Projection.paths_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.paths_projection
/--
info: Hstar.Observation.Completion.Projection.total_positive : ∀ (P : Hstar.Observation.Completion.Projection)
  (f : Hstar.Observation.Completion), P.Total (P.positive f) ↔ P.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.total_positive
/--
info: 'Hstar.Observation.Completion.Projection.total_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.total_positive

/-! ## Hstar.Oracle.ProjectionJoin -/

/--
info: Hstar.Observation.Completion.Projection.closure_compatible : ∀ (a : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Projection.ofClosure a).JoinCompatible
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.closure_compatible
/--
info: 'Hstar.Observation.Completion.Projection.closure_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.closure_compatible
/--
info: Hstar.Observation.Completion.Projection.commuting_counterexample : ∃ P,
  (∀ (x : Hstar.Observation.Completion),
      P.pr.app x = Hstar.Observation.Completion.embed ⊥ ∨ P.pr.app x = Hstar.Observation.Completion.embed TOP) ∧
    ¬P.JoinCompatible ∧
      ∃ f g,
        P.Total f ∧
          P.Total g ∧ P.norm P f = P.norm P g ∧ P.norm P (P.through g f) = P.norm P (P.through f g) ∧ ¬P.Total (f ⊔ g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.commuting_counterexample
/--
info: 'Hstar.Observation.Completion.Projection.commuting_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.commuting_counterexample
/--
info: Hstar.Observation.Completion.Projection.compatible_iff : ∀ (P : Hstar.Observation.Completion.Projection),
  P.JoinCompatible ↔
    ∀ (x y a b : Hstar.Observation.Completion),
      P.pr.app x = P.pr.app a → P.pr.app y = P.pr.app b → P.pr.app (x ⊔ y) = P.pr.app (a ⊔ b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.compatible_iff
/--
info: 'Hstar.Observation.Completion.Projection.compatible_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.compatible_iff

/-! ## Hstar.Oracle.ProjectionRules -/

/--
info: @Hstar.Observation.Completion.Projection.Generates.fire : ∀ {P Q : Hstar.Observation.Completion.Projection}
  {a b l p : Hstar.Observation.Completion},
  P.Generates Q a b p → P.pr ≤ P.norm P (Q.through l b) → P.Generates Q a b ((P.norm P (Q.through l a)).app p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.Generates.fire
/--
info: 'Hstar.Observation.Completion.Projection.Generates.fire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.Generates.fire
/--
info: @Hstar.Observation.Completion.Projection.Generates.of_strategy : ∀ {P Q : Hstar.Observation.Completion.Projection}
  {a b l : Hstar.Observation.Completion},
  P.Total (Q.through l a) → P.pr ≤ P.norm P (Q.through l b) → P.Generates Q a b (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.Generates.of_strategy
/--
info: 'Hstar.Observation.Completion.Projection.Generates.of_strategy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.Generates.of_strategy
/--
info: Hstar.Observation.Completion.Projection.generates_iff : ∀ (P Q : Hstar.Observation.Completion.Projection)
  (a b p : Hstar.Observation.Completion),
  P.Generates Q a b p ↔
    Hstar.Observation.Completion.Reflection.NoRoot
      (Hstar.Observation.Completion.Reflection.counterexample (Q.norm P b) (Q.norm P a) P.pr
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app (P.pr.app p)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.generates_iff
/--
info: 'Hstar.Observation.Completion.Projection.generates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.generates_iff

/-! ## Hstar.Oracle.ProjectiveStreams -/

/--
info: @Hstar.Observation.Completion.StreamOrder.atLevel_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  [inst : TopologicalSpace α] [DiscreteTopology α] [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    ∀ (n : ℕ) (P : Set (ℕ → α)),
      Hstar.Observation.Completion.StreamOrder.AtLevel a n P ↔ Hstar.Observation.Completion.StreamOrder.Universal n P
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.atLevel_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.atLevel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.atLevel_iff

/-! ## Hstar.Oracle.QLess -/

/--
info: Hstar.QLess.QLESS_CODE : ∀ (x y : Hstar.Observation.Behavior),
  Hstar.QLess.QLESS x y =
    Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.ask (Hstar.Quoting.CODE.app x) (Hstar.Quoting.CODE.app y))
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_CODE
/--
info: 'Hstar.QLess.QLESS_CODE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_CODE
/--
info: Hstar.QLess.QLESS_QUOTE : ∀ (a m : Hstar.Observation.Behavior),
  Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a) (Hstar.Quoting.QUOTE m) =
    Hstar.QLess.verdict
      (Hstar.Observation.Completion.embed a ≤ Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.prog m))
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE
/--
info: 'Hstar.QLess.QLESS_QUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE
/--
info: Hstar.QLess.QLESS_QUOTE_bot_right : ∀ (a : Hstar.Observation.Behavior), Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a) ⊥ = ⊥
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE_bot_right
/--
info: 'Hstar.QLess.QLESS_QUOTE_bot_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE_bot_right
/--
info: Hstar.QLess.QLESS_QUOTE_closed : ∀ (a m : Hstar.Observation.Behavior),
  ∃ b, Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a) (Hstar.Quoting.QUOTE m) = Hstar.Observation.Completion.embed b
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE_closed
/--
info: 'Hstar.QLess.QLESS_QUOTE_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE_closed
/--
info: Hstar.QLess.QLESS_QUOTE_error_right : ∀ (a : Hstar.Observation.Behavior) {y : Hstar.Observation.Behavior},
  Hstar.Quoting.CODE.app y = TOP → Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a) y = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE_error_right
/--
info: 'Hstar.QLess.QLESS_QUOTE_error_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE_error_right
/--
info: Hstar.QLess.QLESS_QUOTE_le : ∀ (a m : Hstar.Observation.Behavior),
  Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a) (Hstar.Quoting.QUOTE m) ≤
    Hstar.Observation.Completion.embed Hstar.Plotkin.idB
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE_le
/--
info: 'Hstar.QLess.QLESS_QUOTE_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE_le
/--
info: @Hstar.QLess.QLESS_QUOTE_pair_left : ∀ {a b : Hstar.Observation.Behavior},
  a ≠ b →
    ∀ (y : Hstar.Observation.Behavior),
      Hstar.QLess.QLESS (Hstar.Quoting.QUOTE a ⊔ Hstar.Quoting.QUOTE b) y = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_QUOTE_pair_left
/--
info: 'Hstar.QLess.QLESS_QUOTE_pair_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_QUOTE_pair_left
/--
info: Hstar.QLess.QLESS_bot_left : ∀ (y : Hstar.Observation.Behavior), Hstar.QLess.QLESS ⊥ y = ⊥
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_bot_left
/--
info: 'Hstar.QLess.QLESS_bot_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_bot_left
/--
info: Hstar.QLess.QLESS_bot_right : ∀ (a : Hstar.Term), Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) ⊥ = ⊥
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_bot_right
/--
info: 'Hstar.QLess.QLESS_bot_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_bot_right
/--
info: @Hstar.QLess.QLESS_congr : ∀ {a a' m m' : Hstar.Term},
  Hstar.Algebra.denote a = Hstar.Algebra.denote a' →
    Hstar.Algebra.denote m = Hstar.Algebra.denote m' →
      Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) (Hstar.PlotkinFlat.quote m) =
        Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a') (Hstar.PlotkinFlat.quote m')
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_congr
/--
info: 'Hstar.QLess.QLESS_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_congr
/--
info: Hstar.QLess.QLESS_const : ∀ (a b : Hstar.Term),
  Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) (Hstar.PlotkinFlat.quote (Hstar.Term.k.app b)) =
    Hstar.QLess.verdict (Hstar.Algebra.denote a ≤ Hstar.Algebra.denote b)
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_const
/--
info: 'Hstar.QLess.QLESS_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_const
/--
info: Hstar.QLess.QLESS_eq : ∀ (a m : Hstar.Term),
  Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) (Hstar.PlotkinFlat.quote m) =
    Hstar.QLess.verdict
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote a) ≤ Hstar.QLess.sem Hstar.QLess.qlessTable m)
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_eq
/--
info: 'Hstar.QLess.QLESS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_eq
/--
info: @Hstar.QLess.QLESS_error_left : ∀ {x : Hstar.Observation.Behavior},
  Hstar.Quoting.CODE.app x = TOP →
    ∀ (y : Hstar.Observation.Behavior), Hstar.QLess.QLESS x y = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_error_left
/--
info: 'Hstar.QLess.QLESS_error_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_error_left
/--
info: Hstar.QLess.QLESS_error_right : ∀ (a : Hstar.Term) {y : Hstar.Observation.Behavior},
  Hstar.Quoting.CODE.app y = TOP →
    Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) y = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_error_right
/--
info: 'Hstar.QLess.QLESS_error_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_error_right
/--
info: @Hstar.QLess.QLESS_pair_left : ∀ {a b : Hstar.Term},
  a ≠ b →
    ∀ (y : Hstar.Observation.Behavior),
      Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a ⊔ Hstar.PlotkinFlat.quote b) y =
        Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_pair_left
/--
info: 'Hstar.QLess.QLESS_pair_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_pair_left
/--
info: Hstar.QLess.QLESS_query : ∀ (a b m : Hstar.Term),
  Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a)
      (Hstar.PlotkinFlat.quote (Hstar.QLess.ask (Hstar.PlotkinFlat.quote b) (Hstar.PlotkinFlat.quote m)).abs) =
    Hstar.QLess.verdict
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote a) ≤
        Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote b) (Hstar.PlotkinFlat.quote m))
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_query
/--
info: 'Hstar.QLess.QLESS_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_query
/--
info: Hstar.QLess.QLESS_semi : ∀ (x y : Hstar.Observation.Behavior),
  Hstar.QLess.meaning Hstar.QLess.qlessTable
      ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.rawSemi).app (Hstar.QLess.ask x y)) =
    Hstar.QLess.QLESS x y
-/
#guard_msgs in
#check @Hstar.QLess.QLESS_semi
/--
info: 'Hstar.QLess.QLESS_semi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.QLESS_semi
/--
info: Hstar.QLess.eq_iff_qless : ∀ (a b : Hstar.Term),
  Hstar.Algebra.denote a = Hstar.Algebra.denote b ↔
    (a, Hstar.Term.k.app b) ∈ Hstar.QLess.qlessTable ∧ (b, Hstar.Term.k.app a) ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.QLess.eq_iff_qless
/--
info: 'Hstar.QLess.eq_iff_qless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.eq_iff_qless
/--
info: Hstar.QLess.le_iff_contextual : ∀ (R : Hstar.QLess.Table) (t u : Hstar.Observation.OTerm),
  Hstar.QLess.meaning R t ≤ Hstar.QLess.meaning R u ↔
    ∀ (c : Hstar.Observation.OTerm.Ctx),
      Hstar.Observation.OTerm.Converges (Hstar.QLess.approx R) (Hstar.Observation.OTerm.Ctx.fill t c) →
        Hstar.Observation.OTerm.Converges (Hstar.QLess.approx R) (Hstar.Observation.OTerm.Ctx.fill u c)
-/
#guard_msgs in
#check @Hstar.QLess.le_iff_contextual
/--
info: 'Hstar.QLess.le_iff_contextual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.le_iff_contextual
/--
info: Hstar.QLess.mem_qlessTable : ∀ (a m : Hstar.Term),
  (a, m) ∈ Hstar.QLess.qlessTable ↔
    Hstar.Observation.Completion.embed (Hstar.Algebra.denote a) ≤ Hstar.QLess.sem Hstar.QLess.qlessTable m
-/
#guard_msgs in
#check @Hstar.QLess.mem_qlessTable
/--
info: 'Hstar.QLess.mem_qlessTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_qlessTable
/--
info: @Hstar.QLess.mem_qlessTable_fill : ∀ {a : Hstar.Term} {t u : Hstar.Observation.OTerm},
  Hstar.QLess.meaning Hstar.QLess.qlessTable t ≤ Hstar.QLess.meaning Hstar.QLess.qlessTable u →
    ∀ (c : Hstar.Observation.OTerm.Ctx),
      (a, (Hstar.Observation.OTerm.Ctx.fill t c).abs) ∈ Hstar.QLess.qlessTable →
        (a, (Hstar.Observation.OTerm.Ctx.fill u c).abs) ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.QLess.mem_qlessTable_fill
/--
info: 'Hstar.QLess.mem_qlessTable_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_qlessTable_fill
/--
info: Hstar.QLess.not_monotone_unstratifiedStep : ¬Monotone Hstar.QLess.unstratifiedStep
-/
#guard_msgs in
#check @Hstar.QLess.not_monotone_unstratifiedStep
/--
info: 'Hstar.QLess.not_monotone_unstratifiedStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.not_monotone_unstratifiedStep
/--
info: Hstar.QLess.sem_abs : ∀ (R : Hstar.QLess.Table) (t : Hstar.Observation.OTerm),
  Hstar.QLess.sem R t.abs = Hstar.QLess.meaning R t
-/
#guard_msgs in
#check @Hstar.QLess.sem_abs
/--
info: 'Hstar.QLess.sem_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.sem_abs
/--
info: Hstar.QLess.unstratifiedStep_ne : ∀ (R : Hstar.QLess.Table), Hstar.QLess.unstratifiedStep R ≠ R
-/
#guard_msgs in
#check @Hstar.QLess.unstratifiedStep_ne
/--
info: 'Hstar.QLess.unstratifiedStep_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.unstratifiedStep_ne

/-! ## Hstar.Oracle.QLessArithmetic -/

/--
info: Hstar.QLess.mem_meaning_iff_forall_arithmetic_closed : ∀ (m : Hstar.Term) (args : List Hstar.Term),
  List.map Hstar.Observation.Code.ofTerm args ∈ (Hstar.QLess.sem Hstar.QLess.qlessTable m).carrier ↔
    ∀ (R : Set ℕ),
      (∀ (p : ℕ), Hstar.QLess.arithmeticStep R p → p ∈ R) →
        Hstar.QLess.observationMatrix R (Hstar.PartrecCompiler.encodeTerm m)
          (List.map Hstar.PartrecCompiler.encodeTerm args)
-/
#guard_msgs in
#check @Hstar.QLess.mem_meaning_iff_forall_arithmetic_closed
/--
info: 'Hstar.QLess.mem_meaning_iff_forall_arithmetic_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_meaning_iff_forall_arithmetic_closed
/--
info: Hstar.QLess.mem_tableIndex_iff_forall_arithmetic_closed : ∀ (k : ℕ),
  k ∈ Hstar.QLess.Trees.tableIndex ↔ ∀ (R : Set ℕ), (∀ (p : ℕ), Hstar.QLess.arithmeticStep R p → p ∈ R) → k ∈ R
-/
#guard_msgs in
#check @Hstar.QLess.mem_tableIndex_iff_forall_arithmetic_closed
/--
info: 'Hstar.QLess.mem_tableIndex_iff_forall_arithmetic_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_tableIndex_iff_forall_arithmetic_closed

/-! ## Hstar.Oracle.QLessCertificates -/

/--
info: Hstar.QLess.follows_iff_found : ∀ (R : Hstar.QLess.Table) (a m : Hstar.Term),
  Hstar.QLess.Follows R (a, m) ↔
    ∀ (args : List Hstar.Term),
      (∃ k, Hstar.PartrecCompiler.Found (Hstar.PartrecCompiler.encodeTerm (List.foldl Hstar.Term.app a args)) k) →
        ∃ ps,
          (∀ p ∈ ps, p ∈ R) ∧
            ∃ k,
              Hstar.PartrecCompiler.Found
                (Hstar.PartrecCompiler.encodeTerm
                  (List.foldl Hstar.Term.app (m.app (Hstar.QLess.oracleSyntax ps)) args))
                k
-/
#guard_msgs in
#check @Hstar.QLess.follows_iff_found
/--
info: 'Hstar.QLess.follows_iff_found' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.follows_iff_found

/-! ## Hstar.Oracle.QLessContinuity -/

/--
info: Hstar.QLess.expand_step : ∀ (R : Hstar.QLess.Table) (t : Hstar.Term),
  Hstar.QLess.meaning (Hstar.QLess.step R)
      (Hstar.Semiset.expand.app (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))) =
    Hstar.Semiset.name (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.QLess.expand_step
/--
info: 'Hstar.QLess.expand_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.expand_step
/--
info: Hstar.QLess.no_finite_support : ∃ R ⊆ Hstar.QLess.qlessTable,
  ∃ p ∈ Hstar.QLess.step R, ∀ (F : Hstar.QLess.Sub R), p ∉ Hstar.QLess.step ↑↑F
-/
#guard_msgs in
#check @Hstar.QLess.no_finite_support
/--
info: 'Hstar.QLess.no_finite_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.no_finite_support
/--
info: Hstar.QLess.round_strict : ⋃ n, Hstar.QLess.round n ⊂ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.QLess.round_strict
/--
info: 'Hstar.QLess.round_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.round_strict
/--
info: Hstar.QLess.step_iUnion_ne : Hstar.QLess.step (⋃ n, Hstar.QLess.round n) ≠ ⋃ n, Hstar.QLess.step (Hstar.QLess.round n)
-/
#guard_msgs in
#check @Hstar.QLess.step_iUnion_ne
/--
info: 'Hstar.QLess.step_iUnion_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.step_iUnion_ne

/-! ## Hstar.Oracle.QLessFusion -/

/--
info: Hstar.QLess.nested_query : ∀ (a b : Hstar.Term),
  Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote Hstar.Term.identity)
      (Hstar.PlotkinFlat.quote (Hstar.QLess.ask (Hstar.PlotkinFlat.quote a) (Hstar.PlotkinFlat.quote b)).abs) =
    Hstar.QLess.QLESS (Hstar.PlotkinFlat.quote a) (Hstar.PlotkinFlat.quote b)
-/
#guard_msgs in
#check @Hstar.QLess.nested_query
/--
info: 'Hstar.QLess.nested_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.nested_query
/--
info: Hstar.QLess.right_join_counterexample : ∀ (R : Hstar.QLess.Table),
  ∃ a b c,
    Hstar.QLess.test R a (Hstar.Observation.OTerm.const (b ⊔ c)) ≠
      Hstar.QLess.test R a (Hstar.Observation.OTerm.const b) ⊔ Hstar.QLess.test R a (Hstar.Observation.OTerm.const c)
-/
#guard_msgs in
#check @Hstar.QLess.right_join_counterexample
/--
info: 'Hstar.QLess.right_join_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.right_join_counterexample
/--
info: @Hstar.QLess.test_and : ∀ {R : Hstar.QLess.Table} {m n : Hstar.Observation.OTerm} {P Q : Prop},
  Hstar.QLess.meaning R m = Hstar.QLess.verdict P →
    Hstar.QLess.meaning R n = Hstar.QLess.verdict Q →
      Hstar.QLess.test R Hstar.Plotkin.idB (m.app n) = Hstar.QLess.verdict (P ∧ Q)
-/
#guard_msgs in
#check @Hstar.QLess.test_and
/--
info: 'Hstar.QLess.test_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.test_and
/--
info: Hstar.QLess.test_join_left : ∀ (R : Hstar.QLess.Table) (a b : Hstar.Observation.Behavior) (m : Hstar.Observation.OTerm),
  Hstar.QLess.test R (a ⊔ b) m = (Hstar.QLess.test R a m).app (Hstar.QLess.test R b m)
-/
#guard_msgs in
#check @Hstar.QLess.test_join_left
/--
info: 'Hstar.QLess.test_join_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.test_join_left
/--
info: @Hstar.QLess.test_or : ∀ {R : Hstar.QLess.Table} {m n : Hstar.Observation.OTerm} {P Q : Prop},
  Hstar.QLess.meaning R m = Hstar.QLess.verdict P →
    Hstar.QLess.meaning R n = Hstar.QLess.verdict Q →
      Hstar.QLess.test R Hstar.Plotkin.idB (m.joinTerm n) = Hstar.QLess.verdict (P ∨ Q)
-/
#guard_msgs in
#check @Hstar.QLess.test_or
/--
info: 'Hstar.QLess.test_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.test_or
/--
info: Hstar.QLess.test_step : ∀ (R : Hstar.QLess.Table) (t : Hstar.Term) (m : Hstar.Observation.OTerm),
  Hstar.QLess.meaning (Hstar.QLess.step R)
      (Hstar.QLess.ask (Hstar.PlotkinFlat.quote t) (Hstar.PlotkinFlat.quote m.abs)) =
    Hstar.QLess.test R (Hstar.Algebra.denote t) m
-/
#guard_msgs in
#check @Hstar.QLess.test_step
/--
info: 'Hstar.QLess.test_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.test_step

/-! ## Hstar.Oracle.QLessInduction -/

/--
info: @Hstar.QLess.mem_qlessTable_iff_acc : ∀ {α : Type} (child : α → α → Prop) (query : α → Hstar.Term × Hstar.Term),
  (∀ (R : Hstar.QLess.Table) (n : α), query n ∈ Hstar.QLess.step R ↔ ∀ (m : α), child m n → query m ∈ R) →
    ∀ (n : α), query n ∈ Hstar.QLess.qlessTable ↔ Acc child n
-/
#guard_msgs in
#check @Hstar.QLess.mem_qlessTable_iff_acc
/--
info: 'Hstar.QLess.mem_qlessTable_iff_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_qlessTable_iff_acc
/--
info: Hstar.QLess.mem_qlessTable_iff_forall_follows_closed : ∀ (p : Hstar.Term × Hstar.Term),
  p ∈ Hstar.QLess.qlessTable ↔
    ∀ (R : Hstar.QLess.Table), (∀ (q : Hstar.Term × Hstar.Term), Hstar.QLess.Follows R q → q ∈ R) → p ∈ R
-/
#guard_msgs in
#check @Hstar.QLess.mem_qlessTable_iff_forall_follows_closed
/--
info: 'Hstar.QLess.mem_qlessTable_iff_forall_follows_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.mem_qlessTable_iff_forall_follows_closed

/-! ## Hstar.Oracle.QLessPredicates -/

/--
info: @Hstar.QLess.Trees.computesPredicate_of_complementary_accessibility : ∀ {P : ℕ → Prop} {eTrue eFalse : ℕ → Bool}
  {f g : ℕ → ℕ},
  Computable eTrue →
    Computable eFalse →
      Computable f →
        Computable g →
          (∀ (n : ℕ), P n ↔ Acc (fun i j => eTrue (Nat.pair j i) = true) (f n)) →
            (∀ (n : ℕ), ¬P n ↔ Acc (fun i j => eFalse (Nat.pair j i) = true) (g n)) →
              ∃ t, Hstar.QLess.Trees.ComputesPredicate (fun n => t.app (Hstar.PartrecCompiler.numTerm n)) P
-/
#guard_msgs in
#check @Hstar.QLess.Trees.computesPredicate_of_complementary_accessibility
/--
info: 'Hstar.QLess.Trees.computesPredicate_of_complementary_accessibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.computesPredicate_of_complementary_accessibility
/--
info: @Hstar.QLess.Trees.computesPredicate_reduces_both : ∀ {t : ℕ → Hstar.Term} {P : ℕ → Prop},
  Hstar.QLess.Trees.ComputesPredicate t P →
    (Computable fun n => Hstar.PartrecCompiler.encodeTerm (t n)) →
      (∃ f, Computable f ∧ ∀ (n : ℕ), f n ∈ Hstar.QLess.Trees.tableIndex ↔ P n) ∧
        ∃ f, Computable f ∧ ∀ (n : ℕ), f n ∈ Hstar.QLess.Trees.tableIndex ↔ ¬P n
-/
#guard_msgs in
#check @Hstar.QLess.Trees.computesPredicate_reduces_both
/--
info: 'Hstar.QLess.Trees.computesPredicate_reduces_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.computesPredicate_reduces_both

/-! ## Hstar.Oracle.QLessSupport -/

/--
info: Hstar.QLess.bool_support : ∀ (R : Hstar.QLess.Table) (a : Hstar.Observation.OTerm),
  ∃ F,
    Hstar.QLess.meaning R ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.boolCast).app a) =
      Hstar.QLess.meaning (↑↑F) ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.boolCast).app a)
-/
#guard_msgs in
#check @Hstar.QLess.bool_support
/--
info: 'Hstar.QLess.bool_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.bool_support
/--
info: Hstar.QLess.finite_support : ∀ (R : Hstar.QLess.Table) (a : Hstar.Observation.OTerm),
  (Set.range fun F => Hstar.Observation.OTerm.interp (Hstar.QLess.approx R F) a).Finite →
    ∃ F, Hstar.QLess.meaning R a = Hstar.QLess.meaning (↑↑F) a
-/
#guard_msgs in
#check @Hstar.QLess.finite_support
/--
info: 'Hstar.QLess.finite_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.finite_support
/--
info: Hstar.QLess.semi_support : ∀ (R : Hstar.QLess.Table) (a : Hstar.Observation.OTerm),
  ∃ F,
    Hstar.QLess.meaning R ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.rawSemi).app a) =
      Hstar.QLess.meaning (↑↑F) ((Hstar.Observation.OTerm.const Hstar.Observation.Behavior.rawSemi).app a)
-/
#guard_msgs in
#check @Hstar.QLess.semi_support
/--
info: 'Hstar.QLess.semi_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.semi_support

/-! ## Hstar.Oracle.QLessTrees -/

/--
info: @Hstar.QLess.Trees.accessibility_reduces_to_qlessTable : ∀ {edge : ℕ → Bool},
  Computable edge →
    ∃ f, Primrec f ∧ ∀ (n : ℕ), f n ∈ Hstar.QLess.Trees.tableIndex ↔ Acc (fun i n => edge (Nat.pair n i) = true) n
-/
#guard_msgs in
#check @Hstar.QLess.Trees.accessibility_reduces_to_qlessTable
/--
info: 'Hstar.QLess.Trees.accessibility_reduces_to_qlessTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.accessibility_reduces_to_qlessTable

/-! ## Hstar.Oracle.QueryAction -/

/--
info: Hstar.Observation.Completion.Reflection.Query.imp_pull : ∀ (p q : Hstar.Observation.Completion.Reflection.Query)
  (t : Hstar.Observation.Completion), (p.imp q).pull t = (p.pull t).imp (q.pull t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.imp_pull
/--
info: 'Hstar.Observation.Completion.Reflection.Query.imp_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.imp_pull
/--
info: Hstar.Observation.Completion.Reflection.Query.over_pull : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  (e t : Hstar.Observation.Completion),
  (p.over e).pull t = (p.pull (Hstar.Observation.Completion.Shallow.Basis.concrete.lift t)).over e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.over_pull
/--
info: 'Hstar.Observation.Completion.Reflection.Query.over_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.over_pull

/-! ## Hstar.Oracle.QueryCalculus -/

/--
info: @Hstar.Observation.Completion.Reflection.Proof.collect : {U W : Type} →
  {domain : Option U} →
    {b : Hstar.Observation.Completion.Shallow.Basis U domain} →
      {L : Hstar.Observation.Completion.Reflection.Language b W} →
        {r : U} →
          {A : Hstar.Power.Ctx → W → Type} →
            {Γ : Hstar.Power.Ctx} →
              {p : W} → A Γ p → Hstar.Observation.Completion.Reflection.Proof L r A Γ (L.collect p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Proof.collect
/--
info: 'Hstar.Observation.Completion.Reflection.Proof.collect' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Proof.collect
/--
info: @Hstar.Observation.Completion.Reflection.Table.scan : {U W : Type} →
  {domain : Option U} →
    {b : Hstar.Observation.Completion.Shallow.Basis U domain} →
      {L : Hstar.Observation.Completion.Reflection.Language b W} →
        {r : U} →
          {Γ : Hstar.Power.Ctx} →
            {n : ℕ} →
              {p : W} →
                Hstar.Observation.Completion.Reflection.Table L r Γ (n + 1) p true →
                  Hstar.Observation.Completion.Reflection.Table L r Γ n (L.bind Hstar.Power.Base.num p) true
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Table.scan
/--
info: 'Hstar.Observation.Completion.Reflection.Table.scan' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Table.scan

/-! ## Hstar.Oracle.QueryLanguage -/

/--
info: @Hstar.Observation.Completion.Reflection.Language.translate_collect : ∀ {U W : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} (L : Hstar.Observation.Completion.Reflection.Language b W)
  {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)),
  L.translate (Hstar.Power.comprehension p) = L.collect (L.translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Language.translate_collect
/--
info: 'Hstar.Observation.Completion.Reflection.Language.translate_collect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Language.translate_collect
/--
info: @Hstar.Observation.Completion.Reflection.Language.translate_sub : ∀ {U W : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} (L : Hstar.Observation.Completion.Reflection.Language b W)
  {Γ Δ : Hstar.Power.Ctx} {σ : Hstar.Power.Sub Γ Δ} {t : U},
  Hstar.Observation.Completion.Shallow.MatchesSub b (fun {s} => σ) t →
    ∀ (p : Hstar.Power.Pred Γ), L.translate (Hstar.Power.sub (fun {s} => σ) p) = L.pull (L.translate p) t
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Language.translate_sub
/--
info: 'Hstar.Observation.Completion.Reflection.Language.translate_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Language.translate_sub

/-! ## Hstar.Oracle.QueryPrograms -/

/--
info: @Hstar.Observation.Completion.Reflection.ClosedPrograms.lower_mem : ∀ {M : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    ∀ {z s k : Hstar.Observation.Completion},
      M z →
        M s →
          M k →
            ∀ {Δ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Δ),
              M (Hstar.Observation.Completion.Reflection.lower z s k p).body
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.ClosedPrograms.lower_mem
/--
info: 'Hstar.Observation.Completion.Reflection.ClosedPrograms.lower_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.ClosedPrograms.lower_mem

/-! ## Hstar.Oracle.QueryTranslation -/

/--
info: @Hstar.Observation.Completion.Reflection.Language.arithmetic : {U W : Type} →
  {domain : Option U} →
    {b : Hstar.Observation.Completion.Shallow.Basis U domain} →
      {r : U} →
        (L : Hstar.Observation.Completion.Reflection.Language b W) →
          {Γ : Hstar.Power.Ctx} →
            Hstar.Observation.Completion.Reflection.Iterates b r →
              {p : Hstar.Power.Pred Γ} →
                Hstar.Power.Deriv Hstar.Power.Scope.arithmetic p →
                  Hstar.Observation.Completion.Reflection.Proof L r
                    (Hstar.Observation.Completion.Reflection.ByTable L r) Γ (L.translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Language.arithmetic
/--
info: 'Hstar.Observation.Completion.Reflection.Language.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Language.arithmetic
/--
info: @Hstar.Observation.Completion.Reflection.Language.full : {U W : Type} →
  {domain : Option U} →
    {b : Hstar.Observation.Completion.Shallow.Basis U domain} →
      {r : U} →
        (L : Hstar.Observation.Completion.Reflection.Language b W) →
          {Γ : Hstar.Power.Ctx} →
            Hstar.Observation.Completion.Reflection.Iterates b r →
              {p : Hstar.Power.Pred Γ} →
                Hstar.Power.Deriv Hstar.Power.Scope.full p →
                  Hstar.Observation.Completion.Reflection.Proof L r Hstar.Observation.Completion.Reflection.Unrestricted
                    Γ (L.translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Language.full
/--
info: 'Hstar.Observation.Completion.Reflection.Language.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Language.full

/-! ## Hstar.Oracle.QuotationCharacterization -/

/--
info: @Hstar.Semiset.QuotationLaws.exact_spelling : ∀ {q : Hstar.Observation.Behavior → Set Hstar.Term},
  Hstar.Semiset.QuotationLaws q →
    ∀ {x : Hstar.Observation.Behavior} {t : Hstar.Term}, t ∈ q x → Hstar.Algebra.denote t = x
-/
#guard_msgs in
#check @Hstar.Semiset.QuotationLaws.exact_spelling
/--
info: 'Hstar.Semiset.QuotationLaws.exact_spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.QuotationLaws.exact_spelling
/--
info: Hstar.Semiset.empty_without_reflection : ∃ q,
  (∀ (x : Hstar.Observation.Behavior),
      (Hstar.Semiset.names q x).app (Hstar.Observation.Completion.embed Hstar.Quoting.EVAL) ≤
        Hstar.Observation.Completion.embed x) ∧
    (∀ (x y : Hstar.Observation.Behavior), Hstar.Semiset.applyPacked (q x) (q y) ≤ Hstar.Semiset.names q (x.app y)) ∧
      Hstar.Semiset.names q ≠ Hstar.Semiset.name
-/
#guard_msgs in
#check @Hstar.Semiset.empty_without_reflection
/--
info: 'Hstar.Semiset.empty_without_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.empty_without_reflection
/--
info: Hstar.Semiset.extra_fails_application : ¬∀ (x y : Hstar.Observation.Behavior),
    Hstar.Semiset.applyPacked (Hstar.Semiset.extra x) (Hstar.Semiset.extra y) ≤
      Hstar.Semiset.names Hstar.Semiset.extra (x.app y)
-/
#guard_msgs in
#check @Hstar.Semiset.extra_fails_application
/--
info: 'Hstar.Semiset.extra_fails_application' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extra_fails_application
/--
info: Hstar.Semiset.independent_eval : ∃ q,
  (∀ (x y : Hstar.Observation.Behavior), Hstar.Semiset.names q x ≤ Hstar.Semiset.names q y → x = y) ∧
    (∀ (x y : Hstar.Observation.Behavior), Hstar.Semiset.applyPacked (q x) (q y) ≤ Hstar.Semiset.names q (x.app y)) ∧
      ¬(Hstar.Semiset.names q ⊥).app (Hstar.Observation.Completion.embed Hstar.Quoting.EVAL) ≤
          Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Semiset.independent_eval
/--
info: 'Hstar.Semiset.independent_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.independent_eval
/--
info: @Hstar.Semiset.qapp_packed : ∀ {a b : Hstar.Observation.OTerm} {s r : Set Hstar.Term},
  Hstar.Semiset.sem a = Hstar.Semiset.pack s →
    Hstar.Semiset.sem b = Hstar.Semiset.pack r →
      Hstar.Semiset.sem (Hstar.Semiset.qapp a b) = Hstar.Semiset.applyPacked s r
-/
#guard_msgs in
#check @Hstar.Semiset.qapp_packed
/--
info: 'Hstar.Semiset.qapp_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.qapp_packed
/--
info: Hstar.Semiset.quotationLaws_iff : ∀ (q : Hstar.Observation.Behavior → Set Hstar.Term),
  Hstar.Semiset.QuotationLaws q ↔ Hstar.Semiset.names q = Hstar.Semiset.name
-/
#guard_msgs in
#check @Hstar.Semiset.quotationLaws_iff
/--
info: 'Hstar.Semiset.quotationLaws_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.quotationLaws_iff

/-! ## Hstar.Oracle.QuotationLevels -/

/--
info: @Hstar.Semiset.lookup_level : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {value : α → Hstar.Observation.Behavior}
  (h : g.Sound value) (n : ℕ) (i : α) (t : Hstar.Term),
  Hstar.Semiset.viewAt n {t} ≤ Hstar.Semiset.viewAt n ((g.index h).spellings i) ↔ g.lookup t = some i
-/
#guard_msgs in
#check @Hstar.Semiset.lookup_level
/--
info: 'Hstar.Semiset.lookup_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.lookup_level
/--
info: @Hstar.Semiset.lowerLevel_eClass : ∀ {α : Type} (g : Hstar.Semiset.EGraph α) {value : α → Hstar.Observation.Behavior}
  (h : g.Sound value) {i : α} {t : Hstar.Term},
  g.lookup t = some i →
    ∀ {n : ℕ} {x : Hstar.Observation.OTerm},
      Hstar.Semiset.sem x = Hstar.Semiset.viewAt (n + 1) ((g.index h).spellings i) →
        Hstar.Semiset.sem (Hstar.Semiset.lowerLevel x) = Hstar.Semiset.level n (value i)
-/
#guard_msgs in
#check @Hstar.Semiset.lowerLevel_eClass
/--
info: 'Hstar.Semiset.lowerLevel_eClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.lowerLevel_eClass
/--
info: @Hstar.Semiset.lower_raise : ∀ {x : Hstar.Observation.OTerm} {a : Hstar.Observation.Behavior} {n : ℕ},
  Hstar.Semiset.sem x = Hstar.Semiset.level n a →
    Hstar.Semiset.sem (Hstar.Semiset.lowerLevel (Hstar.Semiset.raiseLevel n x)) = Hstar.Semiset.sem x
-/
#guard_msgs in
#check @Hstar.Semiset.lower_raise
/--
info: 'Hstar.Semiset.lower_raise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.lower_raise
/--
info: Hstar.Semiset.program_spec : ∀ (n : ℕ) (t : Hstar.Term),
  Hstar.QLess.sem Hstar.QLess.qlessTable (Hstar.Semiset.program (Hstar.Semiset.render n) t) =
    Hstar.Semiset.level n (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.Semiset.program_spec
/--
info: 'Hstar.Semiset.program_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.program_spec
/--
info: @Hstar.Semiset.raiseLevel_partial : ∀ {x : Hstar.Observation.OTerm} {s : Set Hstar.Term} {n : ℕ},
  Hstar.Semiset.sem x = Hstar.Semiset.viewAt n s →
    Hstar.Semiset.sem (Hstar.Semiset.raiseLevel n x) = Hstar.Semiset.viewAt (n + 1) s
-/
#guard_msgs in
#check @Hstar.Semiset.raiseLevel_partial
/--
info: 'Hstar.Semiset.raiseLevel_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.raiseLevel_partial
/--
info: @Hstar.Semiset.raise_lower : ∀ {x : Hstar.Observation.OTerm} {a : Hstar.Observation.Behavior} {n : ℕ},
  Hstar.Semiset.sem x = Hstar.Semiset.level (n + 1) a →
    Hstar.Semiset.sem (Hstar.Semiset.raiseLevel n (Hstar.Semiset.lowerLevel x)) = Hstar.Semiset.sem x
-/
#guard_msgs in
#check @Hstar.Semiset.raise_lower
/--
info: 'Hstar.Semiset.raise_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.raise_lower

/-! ## Hstar.Oracle.QuotationRules -/

/--
info: Hstar.Semiset.extra_eval : ∀ (x : Hstar.Observation.Behavior),
  (Hstar.Semiset.names Hstar.Semiset.extra x).app (Hstar.Observation.Completion.embed Hstar.Quoting.EVAL) =
    Hstar.Observation.Completion.embed x
-/
#guard_msgs in
#check @Hstar.Semiset.extra_eval
/--
info: 'Hstar.Semiset.extra_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extra_eval
/--
info: Hstar.Semiset.extra_flat : ∀ (x y : Hstar.Observation.Behavior),
  Hstar.Semiset.names Hstar.Semiset.extra x ≤ Hstar.Semiset.names Hstar.Semiset.extra y ↔ x = y
-/
#guard_msgs in
#check @Hstar.Semiset.extra_flat
/--
info: 'Hstar.Semiset.extra_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extra_flat
/--
info: Hstar.Semiset.extra_ne_name : Hstar.Semiset.names Hstar.Semiset.extra ≠ Hstar.Semiset.name
-/
#guard_msgs in
#check @Hstar.Semiset.extra_ne_name
/--
info: 'Hstar.Semiset.extra_ne_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extra_ne_name
/--
info: Hstar.Semiset.extra_seed : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t).box ≤
    Hstar.Semiset.names Hstar.Semiset.extra (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.Semiset.extra_seed
/--
info: 'Hstar.Semiset.extra_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extra_seed
/--
info: Hstar.Semiset.names_iff : ∀ (q : Hstar.Observation.Behavior → Set Hstar.Term),
  Hstar.Semiset.names q = Hstar.Semiset.name ↔
    (∀ (t : Hstar.Term),
        Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t).box ≤
          Hstar.Semiset.names q (Hstar.Algebra.denote t)) ∧
      ∀ (t : Hstar.Term) (x : Hstar.Observation.Behavior),
        Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t).box ≤ Hstar.Semiset.names q x →
          Hstar.Algebra.denote t = x
-/
#guard_msgs in
#check @Hstar.Semiset.names_iff
/--
info: 'Hstar.Semiset.names_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.names_iff
/--
info: Hstar.Semiset.represents_iff_consumers : ∀ (s : Set Hstar.Term) (x : Hstar.Observation.Behavior),
  Hstar.Semiset.Represents s x ↔
    ∀ (f : Hstar.Observation.Completion),
      Hstar.Semiset.Extensional f → (Hstar.Semiset.pack s).app f = (Hstar.Semiset.name x).app f
-/
#guard_msgs in
#check @Hstar.Semiset.represents_iff_consumers
/--
info: 'Hstar.Semiset.represents_iff_consumers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.represents_iff_consumers

/-! ## Hstar.Oracle.QuotientPrograms -/

/--
info: @Hstar.Observation.Completion.DataPrograms.Identifies.collapse_at : ∀ {α β : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {q : α → β} {e : Hstar.Observation.Completion},
  A.Identifies q e → ∀ (i : α), (A.collapse e).app (A.point i) = A.fiber q (q i)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Identifies.collapse_at
/--
info: 'Hstar.Observation.Completion.DataPrograms.Identifies.collapse_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Identifies.collapse_at
/--
info: @Hstar.Observation.Completion.DataPrograms.Identifies.equal : ∀ {α β : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {q : α → β} {e : Hstar.Observation.Completion},
  A.Identifies q e →
    Function.Surjective q → ∀ (i j : α), (A.collapse e).app (A.point i) = (A.collapse e).app (A.point j) ↔ q i = q j
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Identifies.equal
/--
info: 'Hstar.Observation.Completion.DataPrograms.Identifies.equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Identifies.equal
/--
info: @Hstar.Observation.Completion.DataPrograms.overlap_at : ∀ {α β : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (q : α → β) (a b : β),
  (A.overlap.app (A.fiber q a)).app (A.fiber q b) = ⨆ i, ⨆ j, (A.test.app (A.point ↑i)).app (A.point ↑j)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.overlap_at
/--
info: 'Hstar.Observation.Completion.DataPrograms.overlap_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.overlap_at

/-! ## Hstar.Oracle.QuotientTerms -/

/--
info: @Hstar.Observation.Completion.DataTerms.Spells.quotient : ∀ {α β : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {q : α → β} {a : Hstar.Observation.Completion.DataTerms},
  a.Spells A →
    ∀ {e : Hstar.Term} {p : Hstar.Observation.Completion},
      Hstar.Observation.Completion.DataTerms.value e = p →
        ∀ (t : A.Identifies q p) (s : Function.Surjective q), (a.quotient e).Spells (t.quotient s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataTerms.Spells.quotient
/--
info: 'Hstar.Observation.Completion.DataTerms.Spells.quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataTerms.Spells.quotient

/-! ## Hstar.Oracle.Quoting -/

/--
info: Hstar.Quoting.CODE_bot : Hstar.Quoting.CODE.app ⊥ = ⊥
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_bot
/--
info: 'Hstar.Quoting.CODE_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_bot
/--
info: Hstar.Quoting.CODE_idem : ∀ (x : Hstar.Observation.Behavior),
  Hstar.Quoting.CODE.app (Hstar.Quoting.CODE.app x) = Hstar.Quoting.CODE.app x
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_idem
/--
info: 'Hstar.Quoting.CODE_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_idem
/--
info: @Hstar.Quoting.CODE_pair : ∀ {a b : Hstar.Term},
  a ≠ b → Hstar.Quoting.CODE.app (Hstar.PlotkinFlat.quote a ⊔ Hstar.PlotkinFlat.quote b) = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_pair
/--
info: 'Hstar.Quoting.CODE_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_pair
/--
info: Hstar.Quoting.CODE_quote : ∀ (a : Hstar.Term),
  Hstar.Quoting.CODE.app (Hstar.PlotkinFlat.quote a) = Hstar.PlotkinFlat.quote a
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_quote
/--
info: 'Hstar.Quoting.CODE_quote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_quote
/--
info: Hstar.Quoting.CODE_top : Hstar.Quoting.CODE.app TOP = TOP
-/
#guard_msgs in
#check @Hstar.Quoting.CODE_top
/--
info: 'Hstar.Quoting.CODE_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.CODE_top
/--
info: Hstar.Quoting.EVAL_QQUOTE : ∀ (t : Hstar.Term),
  Hstar.Quoting.EVAL.app (Hstar.Quoting.QQUOTE.app (Hstar.PlotkinFlat.quote t)) = Hstar.PlotkinFlat.quote t
-/
#guard_msgs in
#check @Hstar.Quoting.EVAL_QQUOTE
/--
info: 'Hstar.Quoting.EVAL_QQUOTE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.EVAL_QQUOTE
/--
info: Hstar.Quoting.EVAL_quote : ∀ (t : Hstar.Term),
  Hstar.Quoting.EVAL.app (Hstar.PlotkinFlat.quote t) = Hstar.Algebra.denote t
-/
#guard_msgs in
#check @Hstar.Quoting.EVAL_quote
/--
info: 'Hstar.Quoting.EVAL_quote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.EVAL_quote
/--
info: Hstar.Quoting.QAPP_EVAL_QQUOTE_ne : ∀ (t : Hstar.Term),
  (Hstar.Quoting.QAPP.app (Hstar.PlotkinFlat.quote (Hstar.ClosedLambda.termOf Hstar.Quoting.EVAL))).app
      (Hstar.Quoting.QQUOTE.app (Hstar.PlotkinFlat.quote t)) ≠
    Hstar.PlotkinFlat.quote t
-/
#guard_msgs in
#check @Hstar.Quoting.QAPP_EVAL_QQUOTE_ne
/--
info: 'Hstar.Quoting.QAPP_EVAL_QQUOTE_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QAPP_EVAL_QQUOTE_ne
/--
info: Hstar.Quoting.QAPP_quote : ∀ (f x : Hstar.Term),
  (Hstar.Quoting.QAPP.app (Hstar.PlotkinFlat.quote f)).app (Hstar.PlotkinFlat.quote x) =
    Hstar.PlotkinFlat.quote (f.app x)
-/
#guard_msgs in
#check @Hstar.Quoting.QAPP_quote
/--
info: 'Hstar.Quoting.QAPP_quote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QAPP_quote
/--
info: Hstar.Quoting.QQUOTE_QAPP : ∀ (f x : Hstar.Term),
  Hstar.Quoting.QQUOTE.app ((Hstar.Quoting.QAPP.app (Hstar.PlotkinFlat.quote f)).app (Hstar.PlotkinFlat.quote x)) =
    (Hstar.Quoting.QAPP.app
          ((Hstar.Quoting.QAPP.app (Hstar.PlotkinFlat.quote (Hstar.ClosedLambda.termOf Hstar.PlotkinFlat.qApp))).app
            (Hstar.Quoting.QQUOTE.app (Hstar.PlotkinFlat.quote f)))).app
      (Hstar.Quoting.QQUOTE.app (Hstar.PlotkinFlat.quote x))
-/
#guard_msgs in
#check @Hstar.Quoting.QQUOTE_QAPP
/--
info: 'Hstar.Quoting.QQUOTE_QAPP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QQUOTE_QAPP
/--
info: Hstar.Quoting.QQUOTE_quote : ∀ (t : Hstar.Term),
  Hstar.Quoting.QQUOTE.app (Hstar.PlotkinFlat.quote t) = Hstar.PlotkinFlat.quote (Hstar.Quoting.quoteTerm t)
-/
#guard_msgs in
#check @Hstar.Quoting.QQUOTE_quote
/--
info: 'Hstar.Quoting.QQUOTE_quote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.QQUOTE_quote
/--
info: Hstar.Quoting.denote_fixTerm : ∀ (g : Hstar.Observation.Behavior),
  Hstar.Algebra.denote (Hstar.Quoting.fixTerm g) = g.app (Hstar.PlotkinFlat.quote (Hstar.Quoting.fixTerm g))
-/
#guard_msgs in
#check @Hstar.Quoting.denote_fixTerm
/--
info: 'Hstar.Quoting.denote_fixTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.denote_fixTerm
/--
info: Hstar.Quoting.not_exists_quote_behavior : ¬∃ q,
    ∀ (t : Hstar.Term), q.app (Hstar.Algebra.denote t) = Hstar.PlotkinFlat.quote t
-/
#guard_msgs in
#check @Hstar.Quoting.not_exists_quote_behavior
/--
info: 'Hstar.Quoting.not_exists_quote_behavior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Quoting.not_exists_quote_behavior

/-! ## Hstar.Oracle.RankedData -/

/--
info: @Hstar.Observation.Completion.Reflection.Datum.value : ∀ {z s k e : Hstar.Observation.Completion} {Γ : Hstar.Power.Ctx},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {a : Hstar.Observation.Completion}
      (d :
        Hstar.Observation.Completion.Reflection.Datum
          (Hstar.Observation.Completion.Shallow.Enumerated.language z s
            (Hstar.Observation.Completion.Shallow.Splits.fold k))
          (Hstar.Observation.Completion.Shallow.Splits.fold k) Γ a),
      Hstar.Observation.Completion.Reflection.Fits z s Γ e → Hstar.Observation.Completion.Reflection.Data z s (a.app e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Datum.value
/--
info: 'Hstar.Observation.Completion.Reflection.Datum.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Datum.value

/-! ## Hstar.Oracle.RankedLanguage -/

/--
info: Hstar.Observation.Completion.Reflection.arithmeticProof : (z s k : Hstar.Observation.Completion) →
  {Γ : Hstar.Power.Ctx} →
    {p : Hstar.Power.Pred Γ} →
      Hstar.Power.Deriv Hstar.Power.Scope.arithmetic p →
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.ranked z s k)
          (Hstar.Observation.Completion.Shallow.Splits.fold k)
          (Hstar.Observation.Completion.Reflection.ByTable (Hstar.Observation.Completion.Reflection.ranked z s k)
            (Hstar.Observation.Completion.Shallow.Splits.fold k))
          Γ (Hstar.Observation.Completion.Reflection.lower z s k p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.arithmeticProof
/--
info: 'Hstar.Observation.Completion.Reflection.arithmeticProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.arithmeticProof
/--
info: Hstar.Observation.Completion.Reflection.fullProof : (z s k : Hstar.Observation.Completion) →
  {Γ : Hstar.Power.Ctx} →
    {p : Hstar.Power.Pred Γ} →
      Hstar.Power.Deriv Hstar.Power.Scope.full p →
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.ranked z s k)
          (Hstar.Observation.Completion.Shallow.Splits.fold k) Hstar.Observation.Completion.Reflection.Unrestricted Γ
          (Hstar.Observation.Completion.Reflection.lower z s k p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.fullProof
/--
info: 'Hstar.Observation.Completion.Reflection.fullProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.fullProof
/--
info: Hstar.Observation.Completion.Reflection.translate_eq_lower : ∀ (z s k : Hstar.Observation.Completion)
  {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Γ),
  (Hstar.Observation.Completion.Reflection.ranked z s k).translate p =
    Hstar.Observation.Completion.Reflection.lower z s k p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.translate_eq_lower
/--
info: 'Hstar.Observation.Completion.Reflection.translate_eq_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.translate_eq_lower

/-! ## Hstar.Oracle.RankedQueries -/

/--
info: Hstar.Observation.Completion.Reflection.Query.imp_at : ∀ (p q : Hstar.Observation.Completion.Reflection.Query)
  (x : Hstar.Observation.Completion), (p.imp q).Accepts x ↔ p.Accepts x → q.Accepts x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.imp_at
/--
info: 'Hstar.Observation.Completion.Reflection.Query.imp_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.imp_at
/--
info: Hstar.Observation.Completion.Reflection.Query.over_at : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  {D : Hstar.Observation.Completion → Prop} {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (x : Hstar.Observation.Completion),
        (p.over e).Accepts x ↔ ∀ (y : Hstar.Observation.Completion), D y → p.Accepts (y.pair x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.over_at
/--
info: 'Hstar.Observation.Completion.Reflection.Query.over_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.over_at

/-! ## Hstar.Oracle.RankedRules -/

/--
info: @Hstar.Observation.Completion.Reflection.admits_all : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.Admits z s Hstar.Observation.Completion.Reflection.Unrestricted
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.admits_all
/--
info: 'Hstar.Observation.Completion.Reflection.admits_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.admits_all
/--
info: @Hstar.Observation.Completion.Reflection.collect_at : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (p : Hstar.Observation.Completion.Reflection.Query) (e : Hstar.Observation.Completion),
      ((Hstar.Observation.Completion.Reflection.ranked z s k).collect p).Accepts e ↔
        ∃ q,
          ∀ (x : Hstar.Observation.Completion),
            Hstar.Observation.Completion.Reflection.Data z s x →
              (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ p.Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.collect_at
/--
info: 'Hstar.Observation.Completion.Reflection.collect_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.collect_at
/--
info: @Hstar.Observation.Completion.Reflection.collect_rank : ∀ {z s k : Hstar.Observation.Completion}
  (p : Hstar.Observation.Completion.Reflection.Query),
  ((Hstar.Observation.Completion.Reflection.ranked z s k).collect p).rank = p.rank + 7
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.collect_rank
/--
info: 'Hstar.Observation.Completion.Reflection.collect_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.collect_rank

/-! ## Hstar.Oracle.RankedSound -/

/--
info: @Hstar.Observation.Completion.Reflection.Proof.sound : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {A : Hstar.Power.Ctx → Hstar.Observation.Completion.Reflection.Query → Type},
      Hstar.Observation.Completion.Reflection.Admits z s A →
        ∀ {Γ : Hstar.Power.Ctx} {q : Hstar.Observation.Completion.Reflection.Query}
          (d :
            Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.ranked z s k)
              (Hstar.Observation.Completion.Shallow.Splits.fold k) A Γ q)
          {e : Hstar.Observation.Completion}, Hstar.Observation.Completion.Reflection.Fits z s Γ e → q.Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Proof.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Proof.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Proof.sound
/--
info: @Hstar.Observation.Completion.Reflection.full_sound : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {Γ : Hstar.Power.Ctx} {q : Hstar.Observation.Completion.Reflection.Query}
      (d :
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.ranked z s k)
          (Hstar.Observation.Completion.Shallow.Splits.fold k) Hstar.Observation.Completion.Reflection.Unrestricted Γ q)
      {e : Hstar.Observation.Completion}, Hstar.Observation.Completion.Reflection.Fits z s Γ e → q.Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.full_sound
/--
info: 'Hstar.Observation.Completion.Reflection.full_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.full_sound

/-! ## Hstar.Oracle.Ranking -/

/--
info: @Hstar.Ranking.failure : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)},
  Hstar.Ranking.check rs (Hstar.Ranking.synthesize rs) = false →
    (Hstar.Ranking.schedule rs).Sublist rs ∧
      Hstar.Ranking.schedule rs ≠ [] ∧
        Hstar.Ranking.need (Hstar.Ranking.schedule rs) (Hstar.Ranking.seed (Hstar.Ranking.schedule rs)) =
          Hstar.Ranking.seed (Hstar.Ranking.schedule rs)
-/
#guard_msgs in
#check @Hstar.Ranking.failure
/--
info: 'Hstar.Ranking.failure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.failure
/--
info: @Hstar.Ranking.inaccessible : ∀ {d : ℕ} {rs xs : List (Hstar.Ranking.Rule d)},
  xs ⊆ rs → xs ≠ [] → ∀ {z : Hstar.Ranking.State d}, Hstar.Ranking.need xs z = z → ¬Acc (Hstar.Ranking.Step rs) z
-/
#guard_msgs in
#check @Hstar.Ranking.inaccessible
/--
info: 'Hstar.Ranking.inaccessible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Ranking.inaccessible
/--
info: @Hstar.Ranking.sound : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {order : List (Fin d)},
  Hstar.Ranking.check rs order = true → WellFounded (Hstar.Ranking.Step rs)
-/
#guard_msgs in
#check @Hstar.Ranking.sound
/--
info: 'Hstar.Ranking.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.sound
/--
info: @Hstar.Ranking.synthesize_iff : ∀ {d : ℕ} (rs : List (Hstar.Ranking.Rule d)),
  Hstar.Ranking.check rs (Hstar.Ranking.synthesize rs) = true ↔ WellFounded (Hstar.Ranking.Step rs)
-/
#guard_msgs in
#check @Hstar.Ranking.synthesize_iff
/--
info: 'Hstar.Ranking.synthesize_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.synthesize_iff

/-! ## Hstar.Oracle.RankingOracle -/

/--
info: Hstar.Ranking.Countdown.beyond_finite : ∃ edge,
  Hstar.QLess.Trees.ComputesChild edge (Hstar.Ranking.calls Hstar.Ranking.Countdown.rules) ∧
    (∀ (n : ℕ), Hstar.QLess.Trees.query edge n ∈ Hstar.QLess.qlessTable) ∧
      Hstar.QLess.Trees.query edge (Hstar.Ranking.pack (Hstar.Ranking.Countdown.pair 1 0)) ∉ ⋃ k, Hstar.QLess.round k
-/
#guard_msgs in
#check @Hstar.Ranking.Countdown.beyond_finite
/--
info: 'Hstar.Ranking.Countdown.beyond_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.Countdown.beyond_finite
/--
info: Hstar.Ranking.Countdown.deadline : ∃ (x : IsWellOrder ℕ Hstar.Ranking.Countdown.before),
  Hstar.EffectiveHierarchy.Presented (Ordinal.type Hstar.Ranking.Countdown.before)
-/
#guard_msgs in
#check @Hstar.Ranking.Countdown.deadline
/--
info: 'Hstar.Ranking.Countdown.deadline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.Countdown.deadline
/--
info: @Hstar.Ranking.all_queries_iff : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {edge : Hstar.Observation.Behavior},
  Hstar.QLess.Trees.ComputesChild edge (Hstar.Ranking.calls rs) →
    ((∀ (n : ℕ), Hstar.QLess.Trees.query edge n ∈ Hstar.QLess.qlessTable) ↔
      Hstar.Ranking.check rs (Hstar.Ranking.synthesize rs) = true)
-/
#guard_msgs in
#check @Hstar.Ranking.all_queries_iff
/--
info: 'Hstar.Ranking.all_queries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.all_queries_iff
/--
info: @Hstar.Ranking.certify : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {order : List (Fin d)} {ι : Type}
  {child : ι → ι → Prop} (measure : ι → Hstar.Ranking.State d),
  (∀ {i n : ι}, child i n → Hstar.Ranking.Step rs (measure i) (measure n)) →
    Hstar.Ranking.check rs order = true →
      ∀ (goal : ι → Hstar.Term × Hstar.Term) {R : Hstar.QLess.Table},
        R ⊆ Hstar.QLess.qlessTable →
          (∀ (i : ι), Hstar.QLess.Follows (R ∪ goal '' {j | child j i}) (goal i)) →
            ∀ (i : ι), goal i ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.Ranking.certify
/--
info: 'Hstar.Ranking.certify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.certify
/--
info: @Hstar.Ranking.presentation : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {order : List (Fin d)} {α : Type}
  [inst : Primcodable α] {r : α → α → Prop} [Std.Trichotomous r],
  PrimrecRel r →
    ∀ (measure : α → Hstar.Ranking.State d),
      (∀ {i n : α}, r i n → Hstar.Ranking.Step rs (measure i) (measure n)) →
        Hstar.Ranking.check rs order = true →
          ∃ (x : IsWellOrder α r), Hstar.EffectiveHierarchy.Presented (Ordinal.type r)
-/
#guard_msgs in
#check @Hstar.Ranking.presentation
/--
info: 'Hstar.Ranking.presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.presentation
/--
info: @Hstar.Ranking.probe_verdict : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {edge : Hstar.Observation.Behavior},
  Hstar.QLess.Trees.ComputesChild edge (Hstar.Ranking.calls rs) →
    Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge (Hstar.Ranking.probe rs)) =
      Hstar.QLess.verdict (Hstar.Ranking.check rs (Hstar.Ranking.synthesize rs) = true)
-/
#guard_msgs in
#check @Hstar.Ranking.probe_verdict
/--
info: 'Hstar.Ranking.probe_verdict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.probe_verdict
/--
info: @Hstar.Ranking.query_of_check : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {order : List (Fin d)}
  {edge : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild edge child →
    ∀ (measure : ℕ → Hstar.Ranking.State d),
      (∀ {i n : ℕ}, child i n → Hstar.Ranking.Step rs (measure i) (measure n)) →
        Hstar.Ranking.check rs order = true → ∀ (n : ℕ), Hstar.QLess.Trees.query edge n ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.Ranking.query_of_check
/--
info: 'Hstar.Ranking.query_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.query_of_check
/--
info: @Hstar.Ranking.realized : ∀ {d : ℕ} (rs : List (Hstar.Ranking.Rule d)),
  ∃ edge, Hstar.QLess.Trees.ComputesChild edge (Hstar.Ranking.calls rs)
-/
#guard_msgs in
#check @Hstar.Ranking.realized
/--
info: 'Hstar.Ranking.realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.realized
/--
info: @Hstar.Ranking.transfer : ∀ {d : ℕ} {rs : List (Hstar.Ranking.Rule d)} {order : List (Fin d)} {α : Type}
  {child : α → α → Prop} (measure : α → Hstar.Ranking.State d),
  (∀ {i n : α}, child i n → Hstar.Ranking.Step rs (measure i) (measure n)) →
    Hstar.Ranking.check rs order = true → WellFounded child
-/
#guard_msgs in
#check @Hstar.Ranking.transfer
/--
info: 'Hstar.Ranking.transfer' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Ranking.transfer

/-! ## Hstar.Oracle.ReachStage -/

/--
info: @Hstar.Observation.Completion.Reach.full : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    PrimrecRel r →
      Hstar.Observation.Completion.Reach.stage e Hstar.QLess.cutoff =
        Hstar.Observation.Completion.wellFoundedPart (Hstar.Observation.Completion.Reach.transition e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.full
/--
info: 'Hstar.Observation.Completion.Reach.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.full
/--
info: @Hstar.Observation.Completion.Reach.stage_iff : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (o : Ordinal.{0}) (n : ℕ),
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n).box ≤
          Hstar.Observation.Completion.Reach.stage e o ↔
        ∃ (h : Acc r n), h.rank < o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.stage_iff
/--
info: 'Hstar.Observation.Completion.Reach.stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.stage_iff

/-! ## Hstar.Oracle.RecursiveGuard -/

/--
info: @Hstar.Observation.Completion.Reflection.Finite.fixed_probe : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (n : ℕ),
      (Hstar.Observation.Completion.Reflection.Finite.fixedTest k).app
          (Hstar.Observation.Completion.Generation.run z s n) =
        Hstar.Observation.Completion.Shallow.Splits.probe k n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.fixed_probe
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.fixed_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.fixed_probe
/--
info: @Hstar.Observation.Completion.Reflection.Finite.fixed_recognize : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Generation.select (Hstar.Observation.Completion.Generation.orbit z s)
            ((Hstar.Observation.Completion.Reflection.Finite.fixedTest k).app x) =
          Hstar.Observation.Completion.Generation.box.app x ↔
        Hstar.Observation.Completion.Reflection.Data z s x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.fixed_recognize
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.fixed_recognize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.fixed_recognize
/--
info: Hstar.Observation.Completion.Reflection.Finite.value_fixed : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.DataTerms.value a.fixedTerm =
    Hstar.Observation.Completion.Reflection.Finite.fixedTest (Hstar.Observation.Completion.DataTerms.value a.k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Finite.value_fixed
/--
info: 'Hstar.Observation.Completion.Reflection.Finite.value_fixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Finite.value_fixed

/-! ## Hstar.Oracle.ReflectedCollection -/

/--
info: Hstar.Observation.Completion.Reflection.Query.agreement_rank : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  (a : Hstar.Observation.Completion), (p.agreement a).rank = p.rank + 1
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.agreement_rank
/--
info: 'Hstar.Observation.Completion.Reflection.Query.agreement_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.agreement_rank
/--
info: @Hstar.Observation.Completion.Reflection.Query.collectOver_at : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (p : Hstar.Observation.Completion.Reflection.Query) (e : Hstar.Observation.Completion),
      (p.collectOver (Hstar.Observation.Completion.Generation.orbit z s)).Accepts e ↔
        ((Hstar.Observation.Completion.Reflection.ranked z s k).collect p).Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.collectOver_at
/--
info: 'Hstar.Observation.Completion.Reflection.Query.collectOver_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.collectOver_at
/--
info: Hstar.Observation.Completion.Reflection.Query.collectOver_rank : ∀ (p : Hstar.Observation.Completion.Reflection.Query)
  (a : Hstar.Observation.Completion), (p.collectOver a).rank = p.rank + 3
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Query.collectOver_rank
/--
info: 'Hstar.Observation.Completion.Reflection.Query.collectOver_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Query.collectOver_rank
/--
info: @Hstar.Observation.Completion.Reflection.reflected_collection : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k e : Hstar.Observation.Completion} {p : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M p.body →
            M e →
              Hstar.Observation.Completion.Reflection.ReflectsAt M (p.rank + 1) →
                ∃ q,
                  M q ∧
                    ∀ (x : Hstar.Observation.Completion),
                      Hstar.Observation.Completion.Reflection.Data z s x →
                        (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ p.Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.reflected_collection
/--
info: 'Hstar.Observation.Completion.Reflection.reflected_collection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.reflected_collection
/--
info: @Hstar.Observation.Completion.Reflection.small_collection : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (a : ℕ → Hstar.Observation.Completion),
      ∃ M,
        M.Countable ∧
          Hstar.Observation.Completion.Reflection.ClosedPrograms M ∧
            (∀ (i : ℕ), M (a i)) ∧
              M z ∧
                M s ∧
                  M k ∧
                    (∀ (n : ℕ), Hstar.Observation.Completion.Reflection.AccurateAt M n) ∧
                      Hstar.Observation.Completion.Reflection.InternalCollection M z s ∧
                        ∃ P,
                          ¬∃ q,
                              M q ∧
                                ∀ (x : Hstar.Observation.Completion),
                                  Hstar.Observation.Completion.Reflection.Data z s x →
                                    (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ P x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.small_collection
/--
info: 'Hstar.Observation.Completion.Reflection.small_collection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.small_collection

/-! ## Hstar.Oracle.ReflectedInduction -/

/--
info: Hstar.Observation.Completion.Kernel.minimumCheck_at : ∀ (a b e : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Kernel.minimumCheck a b).Accepts e ↔
    IsLeast (Hstar.Observation.Completion.Kernel.solutions a b) (Hstar.Observation.Completion.Kernel.extent e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.minimumCheck_at
/--
info: 'Hstar.Observation.Completion.Kernel.minimumCheck_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.minimumCheck_at
/--
info: Hstar.Observation.Completion.Kernel.minimumCheck_rank : ∀ (a b : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Kernel.minimumCheck a b).rank = 1
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.minimumCheck_rank
/--
info: 'Hstar.Observation.Completion.Kernel.minimumCheck_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.minimumCheck_rank
/--
info: @Hstar.Observation.Completion.Kernel.reflected_lfp : ∀ {M : Hstar.Observation.Completion → Prop}
  {f : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
      M f →
        M (Hstar.Observation.Completion.Kernel.reprSet (OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.reflected_lfp
/--
info: 'Hstar.Observation.Completion.Kernel.reflected_lfp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.reflected_lfp
/--
info: @Hstar.Observation.Completion.Kernel.reflected_minimum : ∀ {M : Hstar.Observation.Completion → Prop}
  {a b : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
      M a →
        M b →
          (Hstar.Observation.Completion.Kernel.solutions a b).Nonempty →
            ∃ X,
              IsLeast (Hstar.Observation.Completion.Kernel.solutions a b) X ∧
                M (Hstar.Observation.Completion.Kernel.reprSet X)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.reflected_minimum
/--
info: 'Hstar.Observation.Completion.Kernel.reflected_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.reflected_minimum

/-! ## Hstar.Oracle.ReflectedMatching -/

/--
info: @Hstar.Observation.Completion.Matching.maximum_exists : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {a b : Hstar.Observation.Completion} {A D : β → α → Prop},
  Hstar.Observation.Completion.Matching.Reads Y X a A →
    Hstar.Observation.Completion.Matching.Reads Y X b D →
      ∃ p,
        Hstar.Observation.Completion.Reflection.MaxSupport X (Hstar.Observation.Completion.Matching.left Y.enum b)
          (Hstar.Observation.Completion.Matching.right Y.enum a) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.maximum_exists
/--
info: 'Hstar.Observation.Completion.Matching.maximum_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.maximum_exists
/--
info: @Hstar.Observation.Completion.Matching.reflected_generated : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.DataPrograms α} {Y : Hstar.Observation.Completion.DataPrograms β}
  {M : Hstar.Observation.Completion → Prop} {a b : Hstar.Observation.Completion} {A D : β → α → Prop},
  Hstar.Observation.Completion.Matching.Reads Y X a A →
    Hstar.Observation.Completion.Matching.Reads Y X b D →
      Hstar.Observation.Completion.Reflection.ClosedPrograms M →
        Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
          M X.enum → M Y.enum → M a → M b → ∃ p, M p ∧ X.space.extent p = OrderHom.lfp (X.space.infer Y.space a D)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.reflected_generated
/--
info: 'Hstar.Observation.Completion.Matching.reflected_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.reflected_generated
/--
info: @Hstar.Observation.Completion.Matching.reflected_pair : ∀ {α β : Type} {X : Hstar.Observation.Completion.DataPrograms α}
  {Y : Hstar.Observation.Completion.DataPrograms β} {M : Hstar.Observation.Completion → Prop}
  {r t : Hstar.Observation.Completion} {R : α → α → Prop} {T : β → β → Prop},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      Hstar.Observation.Completion.Reflection.ClosedPrograms M →
        M X.enum →
          M Y.enum →
            M r →
              M t →
                Hstar.Observation.Completion.Reflection.ReflectsAt M 0 →
                  ∀ {x : α} {y : β},
                    M (X.point x) →
                      M (Y.point y) →
                        Hstar.Observation.Completion.Matching.Similar R T x y →
                          ∃ p,
                            M p ∧
                              Hstar.Observation.Completion.Matching.IsBisim R T ((X.prod Y).space.support p) ∧
                                p.app ((X.point x).pair (Y.point y)) ≠ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.reflected_pair
/--
info: 'Hstar.Observation.Completion.Matching.reflected_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.reflected_pair
/--
info: @Hstar.Observation.Completion.Matching.reflected_similar : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.DataPrograms α} {Y : Hstar.Observation.Completion.DataPrograms β}
  {M : Hstar.Observation.Completion → Prop} {r t : Hstar.Observation.Completion} {R : α → α → Prop} {T : β → β → Prop},
  Hstar.Observation.Completion.Matching.Edge X R r →
    Hstar.Observation.Completion.Matching.Edge Y T t →
      Hstar.Observation.Completion.Reflection.ClosedPrograms M →
        M X.enum →
          M Y.enum →
            M r →
              M t →
                Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
                  ∃ p,
                    M p ∧
                      ∀ (x : α) (y : β),
                        p.app ((X.point x).pair (Y.point y)) ≠ Hstar.Observation.Completion.embed ⊥ ↔
                          Hstar.Observation.Completion.Matching.Similar R T x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Matching.reflected_similar
/--
info: 'Hstar.Observation.Completion.Matching.reflected_similar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Matching.reflected_similar

/-! ## Hstar.Oracle.ReflectionArithmetic -/

/--
info: @Hstar.Observation.Completion.Reflection.lower_at : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Γ) {e : Hstar.Observation.Completion} {ρ : Hstar.Power.Env Γ},
      (Hstar.Observation.Completion.Shallow.Splits.Matches z s k e fun {s} => ρ) →
        ((Hstar.Observation.Completion.Reflection.lower z s k p).Accepts e ↔ Hstar.Power.eval (fun {s} => ρ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.lower_at
/--
info: 'Hstar.Observation.Completion.Reflection.lower_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.lower_at
/--
info: @Hstar.Observation.Completion.Reflection.lower_iff_valid : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (p : Hstar.Power.Pred []) (e : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.Reflection.lower z s k p).Accepts e ↔
        Hstar.Observation.Completion.Shallow.Basis.Valid
          (Hstar.Observation.Completion.Shallow.transPred
            (Hstar.Observation.Completion.Shallow.Enumerated.language z s
              (Hstar.Observation.Completion.Shallow.Splits.fold k))
            p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.lower_iff_valid
/--
info: 'Hstar.Observation.Completion.Reflection.lower_iff_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.lower_iff_valid
/--
info: @Hstar.Observation.Completion.Reflection.lower_sound : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ {p : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p) (e : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.Reflection.lower z s k p).Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.lower_sound
/--
info: 'Hstar.Observation.Completion.Reflection.lower_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.lower_sound

/-! ## Hstar.Oracle.ReflectionDiagonal -/

/--
info: @Hstar.Observation.Completion.Reflection.no_lowering : ∀ {n m : ℕ},
  n < m → ¬Hstar.Observation.Completion.Reflection.Defines n (Hstar.Observation.Completion.Reflection.Holds m)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.no_lowering
/--
info: 'Hstar.Observation.Completion.Reflection.no_lowering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.no_lowering
/--
info: Hstar.Observation.Completion.Reflection.no_negator : ∀ (P : Hstar.Observation.Completion → Prop),
  ¬∃ f, ∀ (x : Hstar.Observation.Completion), ¬P x ↔ P (f.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.no_negator
/--
info: 'Hstar.Observation.Completion.Reflection.no_negator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.no_negator
/--
info: Hstar.Observation.Completion.Reflection.strict : ∀ (n : ℕ),
  (Hstar.Observation.Completion.Reflection.Defines (n + 1) fun x =>
      ¬Hstar.Observation.Completion.Reflection.Holds n x) ∧
    ¬Hstar.Observation.Completion.Reflection.Defines n fun x => ¬Hstar.Observation.Completion.Reflection.Holds n x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.strict
/--
info: 'Hstar.Observation.Completion.Reflection.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.strict
/--
info: Hstar.Observation.Completion.StreamOrder.universal_strict : ∀ (n : ℕ),
  (∀ (P : Set (ℕ → ℕ)),
      Hstar.Observation.Completion.StreamOrder.Universal n P →
        Hstar.Observation.Completion.StreamOrder.Universal (n + 1) P) ∧
    ∃ P,
      Hstar.Observation.Completion.StreamOrder.Universal (n + 1) P ∧
        ¬Hstar.Observation.Completion.StreamOrder.Universal n P
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.universal_strict
/--
info: 'Hstar.Observation.Completion.StreamOrder.universal_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.universal_strict

/-! ## Hstar.Oracle.ReflectionLevels -/

/--
info: @Hstar.Observation.Completion.Reflection.Defines.and : ∀ {P Q : Hstar.Observation.Completion → Prop} {n : ℕ},
  Hstar.Observation.Completion.Reflection.Defines n P →
    Hstar.Observation.Completion.Reflection.Defines n Q →
      Hstar.Observation.Completion.Reflection.Defines n fun x => P x ∧ Q x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Defines.and
/--
info: 'Hstar.Observation.Completion.Reflection.Defines.and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Defines.and
/--
info: @Hstar.Observation.Completion.Reflection.Defines.or : ∀ {P Q : Hstar.Observation.Completion → Prop} {n : ℕ},
  Hstar.Observation.Completion.Reflection.Defines (n + 1) P →
    Hstar.Observation.Completion.Reflection.Defines (n + 1) Q →
      Hstar.Observation.Completion.Reflection.Defines (n + 1) fun x => P x ∨ Q x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Defines.or
/--
info: 'Hstar.Observation.Completion.Reflection.Defines.or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Defines.or
/--
info: @Hstar.Observation.Completion.Reflection.Defines.raise : ∀ {P : Hstar.Observation.Completion → Prop} {n : ℕ},
  Hstar.Observation.Completion.Reflection.Defines n P → Hstar.Observation.Completion.Reflection.Defines (n + 1) P
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Defines.raise
/--
info: 'Hstar.Observation.Completion.Reflection.Defines.raise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Defines.raise
/--
info: Hstar.Observation.Completion.Reflection.combine_and : ∀ (n : ℕ) (f g x : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds n
      ((Hstar.Observation.Completion.Reflection.combine n false f g).app x) ↔
    Hstar.Observation.Completion.Reflection.Holds n (f.app x) ∧
      Hstar.Observation.Completion.Reflection.Holds n (g.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.combine_and
/--
info: 'Hstar.Observation.Completion.Reflection.combine_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.combine_and
/--
info: Hstar.Observation.Completion.Reflection.combine_or : ∀ (n : ℕ) (f g x : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds (n + 1)
      ((Hstar.Observation.Completion.Reflection.combine (n + 1) true f g).app x) ↔
    Hstar.Observation.Completion.Reflection.Holds (n + 1) (f.app x) ∨
      Hstar.Observation.Completion.Reflection.Holds (n + 1) (g.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.combine_or
/--
info: 'Hstar.Observation.Completion.Reflection.combine_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.combine_or
/--
info: Hstar.Observation.Completion.Reflection.holds_one : ∀ (e : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds 1 e ↔ Hstar.Observation.Completion.Reflection.NoRoot e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.holds_one
/--
info: 'Hstar.Observation.Completion.Reflection.holds_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.holds_one
/--
info: Hstar.Observation.Completion.Reflection.promote_at : ∀ (n : ℕ) (e x : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.Holds (n + 1) ((Hstar.Observation.Completion.Reflection.promote n e).app x) ↔
    Hstar.Observation.Completion.Reflection.Holds n (e.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.promote_at
/--
info: 'Hstar.Observation.Completion.Reflection.promote_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.promote_at

/-! ## Hstar.Oracle.Refutation -/

/--
info: @Hstar.QLess.Refutation.accessible : ∀ {e : ℕ → ℕ → Prop} {root : ℕ → ℕ},
  (∀ (k : ℕ), ¬Acc e (root k) → k ∈ Hstar.QLess.Trees.tableIndex) →
    Acc (Hstar.QLess.Refutation.move e root) Hstar.QLess.Refutation.start
-/
#guard_msgs in
#check @Hstar.QLess.Refutation.accessible
/--
info: 'Hstar.QLess.Refutation.accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Refutation.accessible
/--
info: @Hstar.QLess.Refutation.move_pr : ∀ {e : ℕ → ℕ → Prop} {root : ℕ → ℕ},
  PrimrecRel e → Primrec root → PrimrecRel (Hstar.QLess.Refutation.move e root)
-/
#guard_msgs in
#check @Hstar.QLess.Refutation.move_pr
/--
info: 'Hstar.QLess.Refutation.move_pr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Refutation.move_pr

/-! ## Hstar.Oracle.RelationAlgebra -/

/--
info: @Hstar.Observation.Completion.boxRel_relTrans_eq_relBox : ∀ {α : Type}
  {T : Hstar.Observation.Completion.DiscreteTestable α} {D Q : α → Prop} {R : α × α → Prop}
  {d r q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable D d →
    Hstar.Observation.Completion.Classifies (T.prod T).toTestable R r →
      Hstar.Observation.Completion.Classifies T.toTestable Q q →
        Hstar.Observation.Completion.boxRel T d (Hstar.Observation.Completion.relTrans T r) q =
          Hstar.Observation.Completion.relBox T T
            (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app r).app
              (Hstar.Observation.Completion.pullSnd T.toTestable T.toTestable d))
            q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.boxRel_relTrans_eq_relBox
/--
info: 'Hstar.Observation.Completion.boxRel_relTrans_eq_relBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.boxRel_relTrans_eq_relBox
/--
info: @Hstar.Observation.Completion.classifies_igPred_with_ig_rel : ∀ {α : Type}
  {T : Hstar.Observation.Completion.DiscreteTestable α} {D : α → Prop} {R₁ R₂ : α × α → Prop}
  {d r₁ r₂ : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable D d →
    Hstar.Observation.Completion.Classifies (T.prod T).toTestable R₁ r₁ →
      Hstar.Observation.Completion.Classifies (T.prod T).toTestable R₂ r₂ →
        have d₁ := Hstar.Observation.Completion.igPred T d r₁;
        have r' :=
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app r₂).app
            (Hstar.Observation.Completion.pullSnd T.toTestable T.toTestable d₁);
        Hstar.Observation.Completion.Classifies T.toTestable
          (Hstar.Observation.Completion.AccIn (Hstar.Observation.Completion.AccIn D fun y x => R₁ (x, y)) fun y x =>
            R₂ (x, y) ∧ Hstar.Observation.Completion.AccIn D (fun z w => R₁ (w, z)) y)
          (Hstar.Observation.Completion.igPred T d₁ r')
-/
#guard_msgs in
#check @Hstar.Observation.Completion.classifies_igPred_with_ig_rel
/--
info: 'Hstar.Observation.Completion.classifies_igPred_with_ig_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.classifies_igPred_with_ig_rel
/--
info: @Hstar.Observation.Completion.evalClass_functional : ∀ {α β : Type}
  (T₁ : Hstar.Observation.Completion.DiscreteTestable α) (T₂ : Hstar.Observation.Completion.DiscreteTestable β)
  (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.relComp T₂ T₁.toTestable T₂
      (Hstar.Observation.Completion.converseClass T₁.toTestable T₂.toTestable
        (Hstar.Observation.Completion.evalClass T₁ T₂ f))
      (Hstar.Observation.Completion.evalClass T₁ T₂ f) ≤
    Hstar.Observation.Completion.eqClass T₂
-/
#guard_msgs in
#check @Hstar.Observation.Completion.evalClass_functional
/--
info: 'Hstar.Observation.Completion.evalClass_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.evalClass_functional
/--
info: @Hstar.Observation.Completion.igPred_box_eq : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {D : α → Prop} {R : α × α → Prop} {d r : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable D d →
    Hstar.Observation.Completion.Classifies (T.prod T).toTestable R r →
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app d).app
          (Hstar.Observation.Completion.relBox T T
            (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app r).app
              (Hstar.Observation.Completion.pullSnd T.toTestable T.toTestable d))
            (Hstar.Observation.Completion.igPred T d r)) =
        Hstar.Observation.Completion.igPred T d r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igPred_box_eq
/--
info: 'Hstar.Observation.Completion.igPred_box_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igPred_box_eq
/--
info: @Hstar.Observation.Completion.igPred_box_induct : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {D Q : α → Prop} {R : α × α → Prop} {d r q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable D d →
    Hstar.Observation.Completion.Classifies (T.prod T).toTestable R r →
      Hstar.Observation.Completion.Classifies T.toTestable Q q →
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app d).app
              (Hstar.Observation.Completion.relBox T T
                (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app r).app
                  (Hstar.Observation.Completion.pullSnd T.toTestable T.toTestable d))
                q) ≤
            q →
          Hstar.Observation.Completion.igPred T d r ≤ q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igPred_box_induct
/--
info: 'Hstar.Observation.Completion.igPred_box_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igPred_box_induct
/--
info: @Hstar.Observation.Completion.relComp_assoc : ∀ {α β γ δ : Type} {T₁ : Hstar.Observation.Completion.DiscreteTestable α}
  {T₂ : Hstar.Observation.Completion.DiscreteTestable β} {T₃ : Hstar.Observation.Completion.DiscreteTestable γ}
  {T₄ : Hstar.Observation.Completion.DiscreteTestable δ} {R : α × β → Prop} {S_rel : β × γ → Prop} {U : γ × δ → Prop}
  {r s u : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies (T₁.prod T₂.toTestable) R r →
    Hstar.Observation.Completion.Classifies (T₂.prod T₃.toTestable) S_rel s →
      Hstar.Observation.Completion.Classifies (T₃.prod T₄.toTestable) U u →
        Hstar.Observation.Completion.relComp T₁ T₃.toTestable T₄
            (Hstar.Observation.Completion.relComp T₁ T₂.toTestable T₃ r s) u =
          Hstar.Observation.Completion.relComp T₁ T₂.toTestable T₄ r
            (Hstar.Observation.Completion.relComp T₂ T₃.toTestable T₄ s u)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.relComp_assoc
/--
info: 'Hstar.Observation.Completion.relComp_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.relComp_assoc
/--
info: @Hstar.Observation.Completion.relComp_evalClass_le : ∀ {α β γ : Type}
  (T₁ : Hstar.Observation.Completion.DiscreteTestable α) (T₂ : Hstar.Observation.Completion.DiscreteTestable β)
  (T₃ : Hstar.Observation.Completion.DiscreteTestable γ) (f g : Hstar.Observation.Completion),
  Hstar.Observation.Completion.relComp T₁ T₂.toTestable T₃ (Hstar.Observation.Completion.evalClass T₁ T₂ f)
      (Hstar.Observation.Completion.evalClass T₂ T₃ g) ≤
    Hstar.Observation.Completion.evalClass T₁ T₃ (g.comp f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.relComp_evalClass_le
/--
info: 'Hstar.Observation.Completion.relComp_evalClass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.relComp_evalClass_le
/--
info: @Hstar.Observation.Completion.relDiamond_relBox_adj : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {R : α × β → Prop} {P : α → Prop} {Q : β → Prop} {r p q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies (T₁.prod T₂).toTestable R r →
    Hstar.Observation.Completion.Classifies T₁.toTestable P p →
      Hstar.Observation.Completion.Classifies T₂.toTestable Q q →
        (Hstar.Observation.Completion.relDiamond T₁.toTestable T₂ r p ≤ q ↔
          p ≤ Hstar.Observation.Completion.relBox T₁ T₂ r q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.relDiamond_relBox_adj
/--
info: 'Hstar.Observation.Completion.relDiamond_relBox_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.relDiamond_relBox_adj
/--
info: @Hstar.Observation.Completion.representsTrans_relTrans : ∀ {α : Type}
  {T : Hstar.Observation.Completion.DiscreteTestable α} {R : α × α → Prop} {r : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies (T.prod T).toTestable R r →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable (fun y x => R (x, y))
      (Hstar.Observation.Completion.relTrans T r)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.representsTrans_relTrans
/--
info: 'Hstar.Observation.Completion.representsTrans_relTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.representsTrans_relTrans

/-! ## Hstar.Oracle.RelationalHorn -/

/--
info: @Hstar.Observation.Completion.RelHorn.MorEq.sound : ∀ {A B : Hstar.Observation.Completion.RelHorn.RType}
  {f g : Hstar.Observation.Completion.RelHorn.RMor A B} (e : Hstar.Observation.Completion.RelHorn.MorEq f g),
  f.fn = g.fn
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.MorEq.sound
/--
info: 'Hstar.Observation.Completion.RelHorn.MorEq.sound' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.MorEq.sound
/--
info: @Hstar.Observation.Completion.RelHorn.RelProof.sound : ∀ {Γ : Hstar.Observation.Completion.RelHorn.RelTheory}
  {env : Hstar.Observation.Completion.RelHorn.RelEnv},
  Hstar.Observation.Completion.RelHorn.RelModels env Γ →
    ∀ {A : Hstar.Observation.Completion.RelHorn.RType} {p q : Hstar.Observation.Completion.RelHorn.RPred A}
      (d : Hstar.Observation.Completion.RelHorn.RelProof Γ p q),
      Hstar.Observation.Completion.RelHorn.RPred.sem env p ≤ Hstar.Observation.Completion.RelHorn.RPred.sem env q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.RelProof.sound
/--
info: 'Hstar.Observation.Completion.RelHorn.RelProof.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.RelProof.sound
/--
info: Hstar.Observation.Completion.RelHorn.peanoTheory_models : ∀ (env : Hstar.Observation.Completion.RelHorn.RelEnv),
  Hstar.Observation.Completion.RelHorn.RelModels env Hstar.Observation.Completion.RelHorn.peanoTheory
-/
#guard_msgs in
#check @Hstar.Observation.Completion.RelHorn.peanoTheory_models
/--
info: 'Hstar.Observation.Completion.RelHorn.peanoTheory_models' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.RelHorn.peanoTheory_models

/-! ## Hstar.Oracle.RelativeCollection -/

/--
info: @Hstar.Observation.Completion.Reflection.arithmetic_witness : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k e : Hstar.Observation.Completion} {Γ : Hstar.Power.Ctx},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.RelativeComplements M
                (Hstar.Observation.Completion.Reflection.Data z s) →
              ∀ (p : Hstar.Power.Pred (Hstar.Power.Base.num :: Γ)),
                Hstar.Power.arith p = true →
                  M e →
                    Hstar.Observation.Completion.Reflection.Fits z s Γ e →
                      ∃ q,
                        M q ∧
                          ∀ (x : Hstar.Observation.Completion),
                            Hstar.Observation.Completion.Reflection.Data z s x →
                              (q.app x = Hstar.Observation.Completion.embed ⊥ ↔
                                (Hstar.Observation.Completion.Reflection.lower z s k p).Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.arithmetic_witness
/--
info: 'Hstar.Observation.Completion.Reflection.arithmetic_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.arithmetic_witness
/--
info: @Hstar.Observation.Completion.Reflection.relative_tables_iff : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            (Hstar.Observation.Completion.Reflection.RelativeTables M z s k ↔
              Hstar.Observation.Completion.Reflection.RelativeComplements M
                (Hstar.Observation.Completion.Reflection.Data z s))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.relative_tables_iff
/--
info: 'Hstar.Observation.Completion.Reflection.relative_tables_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.relative_tables_iff

/-! ## Hstar.Oracle.Representation -/

/--
info: @Hstar.Observation.Completion.Universal.to_sketch : ∀ {o : Hstar.Observation.Completion},
  o.Universal → o.sketch.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Universal.to_sketch
/--
info: 'Hstar.Observation.Completion.Universal.to_sketch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Universal.to_sketch
/--
info: Hstar.Observation.Completion.diagram_covariant : ∀ (f g : Hstar.Observation.Behavior)
  {x : Hstar.Observation.Completion},
  ((Hstar.Observation.Completion.embed f).covariantSup (Hstar.Observation.Completion.embed g)).Relative x → x.Diagram
-/
#guard_msgs in
#check @Hstar.Observation.Completion.diagram_covariant
/--
info: 'Hstar.Observation.Completion.diagram_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.diagram_covariant
/--
info: Hstar.Observation.Completion.universal_allNum : Hstar.Observation.Completion.AllNum.oracle.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.universal_allNum
/--
info: 'Hstar.Observation.Completion.universal_allNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.universal_allNum
/--
info: Hstar.Observation.Completion.universal_bind : ∃ r, (Hstar.Observation.Completion.wellFoundedPart r).Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.universal_bind
/--
info: 'Hstar.Observation.Completion.universal_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.universal_bind

/-! ## Hstar.Oracle.Residual -/

/--
info: @Hstar.Observation.Completion.Additive.adjunction : ∀ {f : Hstar.Observation.Completion},
  f.Additive → GaloisConnection f.app (Hstar.Observation.Completion.ruleStep Set.univ f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.adjunction
/--
info: 'Hstar.Observation.Completion.Additive.adjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.adjunction
/--
info: @Hstar.Observation.Completion.Additive.reflect : ∀ {f : Hstar.Observation.Completion},
  f.Additive → ∀ (g y : Hstar.Observation.Completion), y ≤ f.covariantSup g ↔ f.app y ≤ g.app (f.covariantSup g)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Additive.reflect
/--
info: 'Hstar.Observation.Completion.Additive.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Additive.reflect
/--
info: Hstar.Observation.Completion.div_residual_discontinuous : have r :=
  Hstar.Observation.Completion.ruleStep Set.univ (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div);
∃ x, Monotone x ∧ ⨆ n, r (x n) < r (⨆ n, x n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.div_residual_discontinuous
/--
info: 'Hstar.Observation.Completion.div_residual_discontinuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.div_residual_discontinuous

/-! ## Hstar.Oracle.ResidualAlgebra -/

/--
info: @Hstar.Observation.Completion.diamondOp_boxOp_adjunction : ∀ {α β : Type}
  {T₁ : Hstar.Observation.Completion.DiscreteTestable α} {T₂ : Hstar.Observation.Completion.DiscreteTestable β}
  {P : α → Prop} {D Q : β → Prop} {R : β → α → Prop} {p d q trans : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T₁.toTestable P p →
    Hstar.Observation.Completion.Classifies T₂.toTestable D d →
      Hstar.Observation.Completion.Classifies T₂.toTestable Q q →
        Hstar.Observation.Completion.RepresentsTrans₂ T₁.toTestable T₂.toTestable R trans →
          (Hstar.Observation.Completion.diamondOp T₁.toTestable T₂
                ((Hstar.Observation.Completion.boxMask T₂.cast d).comp trans.bindC) p ≤
              q ↔
            p ≤
              Hstar.Observation.Completion.boxOp T₁ T₂.toTestable
                ((Hstar.Observation.Completion.boxMask T₂.cast d).comp trans.bindC) q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.diamondOp_boxOp_adjunction
/--
info: 'Hstar.Observation.Completion.diamondOp_boxOp_adjunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.diamondOp_boxOp_adjunction
/--
info: @Hstar.Observation.Completion.igClass_box_eq : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P : α → Prop} {R : α → α → Prop} {d trans : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R trans →
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app d).app
          (Hstar.Observation.Completion.boxRel T d trans (Hstar.Observation.Completion.igClass T d trans)) =
        Hstar.Observation.Completion.igClass T d trans
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igClass_box_eq
/--
info: 'Hstar.Observation.Completion.igClass_box_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igClass_box_eq
/--
info: @Hstar.Observation.Completion.igClass_box_induct : ∀ {α : Type} {T : Hstar.Observation.Completion.DiscreteTestable α}
  {P Q : α → Prop} {R : α → α → Prop} {d trans q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T.toTestable P d →
    Hstar.Observation.Completion.RepresentsTrans T.toTestable R trans →
      Hstar.Observation.Completion.Classifies T.toTestable Q q →
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app d).app
              (Hstar.Observation.Completion.boxRel T d trans q) ≤
            q →
          Hstar.Observation.Completion.igClass T d trans ≤ q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.igClass_box_induct
/--
info: 'Hstar.Observation.Completion.igClass_box_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.igClass_box_induct
/--
info: @Hstar.Observation.Completion.nat_algebraic_induct : ∀ {Q : ℕ → Prop} {q : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies Hstar.TestingLogic.Testable.nat Q q →
    Hstar.Observation.Completion.zeroClass ≤ q →
      q ≤
          Hstar.Observation.Completion.pullbackClass Hstar.TestingLogic.Testable.nat
            (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)) q →
        Hstar.Observation.Completion.embed Hstar.TestingLogic.Testable.nat.testOn ≤ q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.nat_algebraic_induct
/--
info: 'Hstar.Observation.Completion.nat_algebraic_induct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.nat_algebraic_induct

/-! ## Hstar.Oracle.ResidualStage -/

/--
info: Hstar.Observation.Completion.ResidualStage.full : ∀ (f : Hstar.Observation.Behavior),
  Hstar.Observation.Completion.ResidualStage.stage (Hstar.Observation.Completion.embed f) Hstar.QLess.cutoff =
    Hstar.Observation.Completion.inductiveSup Set.univ (Hstar.Observation.Completion.embed f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.ResidualStage.full
/--
info: 'Hstar.Observation.Completion.ResidualStage.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.ResidualStage.full

/-! ## Hstar.Oracle.RestrictedDomain -/

/--
info: Hstar.Observation.Completion.ackFix_total : ∀ (m n : ℕ),
  Hstar.Observation.Completion.ackFix.app
      (Hstar.Observation.Completion.embed
        (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
    Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num (Hstar.Observation.Completion.ackNat m n))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.ackFix_total
/--
info: 'Hstar.Observation.Completion.ackFix_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.ackFix_total
/--
info: @Hstar.Observation.Completion.ackFix_unique : ∀ {a : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.guardOp (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).cast
            (Hstar.Observation.Completion.embed
              (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).testOn)).app
        a =
      (Hstar.Observation.Completion.guardOp (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).cast
            (Hstar.Observation.Completion.embed
              (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).testOn)).app
        ((Hstar.Observation.Completion.Restricted.op Hstar.Observation.Completion.natLexFilter
              (Hstar.Observation.Completion.embed Hstar.Observation.Completion.ackStep)).app
          ((Hstar.Observation.Completion.guardOp
                (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).cast
                (Hstar.Observation.Completion.embed
                  (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).testOn)).app
            a)) →
    (Hstar.Observation.Completion.guardOp (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).cast
            (Hstar.Observation.Completion.embed
              (Hstar.TestingLogic.Testable.nat.prod Hstar.TestingLogic.Testable.nat).testOn)).app
        a =
      Hstar.Observation.Completion.ackFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.ackFix_unique
/--
info: 'Hstar.Observation.Completion.ackFix_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.ackFix_unique
/--
info: @Hstar.Observation.Completion.guard_Y_le : ∀ {h F b : Hstar.Observation.Completion},
  h.comp F ≤ h.comp (F.comp h) →
    h.app (F.app (h.app b)) ≤ h.app b →
      h.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app F) ≤ h.app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.guard_Y_le
/--
info: 'Hstar.Observation.Completion.guard_Y_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.guard_Y_le
/--
info: @Hstar.Observation.Completion.guard_fix_fusion_eq : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α} {P : α → Prop}
  {Rel : α → α → Prop} {d rel s s' h : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P d →
    Hstar.Observation.Completion.RepresentsRel T Rel rel →
      (∀ (x : α), P x → Acc Rel x) →
        (∀ (x y : α), P x → Rel y x → P y) →
          h.app (Hstar.Observation.Completion.embed ⊥) = Hstar.Observation.Completion.embed ⊥ →
            h.app (Hstar.Observation.Completion.embed TOP) = Hstar.Observation.Completion.embed TOP →
              (Hstar.Observation.Completion.guardOp T.cast d).comp
                    ((Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.filterRel T rel) s').comp
                      (Hstar.Observation.Completion.guardOp T.cast d)) =
                  (Hstar.Observation.Completion.guardOp T.cast d).comp
                    (Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.filterRel T rel) s') →
                (∀ (x : α) (t : Hstar.Observation.Completion),
                    P x →
                      h.app ((s.app (Hstar.Observation.Completion.embed (T.encode x))).app t) =
                        (s'.app (Hstar.Observation.Completion.embed (T.encode x))).app (h.comp t)) →
                  (Hstar.Observation.Completion.guardOp T.cast d).app
                      (h.comp
                        (Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.filterRel T rel)
                          ((Hstar.Observation.Completion.guardOp T.cast d).app s))) =
                    Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.filterRel T rel)
                      ((Hstar.Observation.Completion.guardOp T.cast d).app s')
-/
#guard_msgs in
#check @Hstar.Observation.Completion.guard_fix_fusion_eq
/--
info: 'Hstar.Observation.Completion.guard_fix_fusion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.guard_fix_fusion_eq
/--
info: @Hstar.Observation.Completion.guard_fix_unique : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α} {P : α → Prop}
  {Rel : α → α → Prop} {d rel s a : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P d →
    Hstar.Observation.Completion.RepresentsRel T Rel rel →
      (∀ (x : α), P x → Acc Rel x) →
        (Hstar.Observation.Completion.guardOp T.cast d).app a =
            (Hstar.Observation.Completion.guardOp T.cast d).app
              ((Hstar.Observation.Completion.Restricted.op (Hstar.Observation.Completion.filterRel T rel) s).app
                ((Hstar.Observation.Completion.guardOp T.cast d).app a)) →
          (Hstar.Observation.Completion.guardOp T.cast d).app a =
            Hstar.Observation.Completion.Restricted.fix (Hstar.Observation.Completion.filterRel T rel)
              ((Hstar.Observation.Completion.guardOp T.cast d).app s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.guard_fix_unique
/--
info: 'Hstar.Observation.Completion.guard_fix_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.guard_fix_unique
/--
info: @Hstar.Observation.Completion.natGuard_induct_from_wfix : ∀ {a b s : Hstar.Observation.Completion},
  a.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) ≤
      b.app (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)) →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
          (a.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))) ≤
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
          (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app a) →
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
            (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app s).app b) ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
            (b.comp (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))) →
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app a ≤
          (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.natGuard_induct_from_wfix
/--
info: 'Hstar.Observation.Completion.natGuard_induct_from_wfix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.natGuard_induct_from_wfix
/--
info: @Hstar.Observation.Completion.observer_commute_table : ∀ {h r a : Hstar.Observation.Completion}
  {x : Hstar.Observation.Behavior},
  h.app (Hstar.Observation.Completion.embed ⊥) = Hstar.Observation.Completion.embed ⊥ →
    h.app (Hstar.Observation.Completion.embed TOP) = Hstar.Observation.Completion.embed TOP →
      (∀ (y : Hstar.Observation.Behavior),
          (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawSemi).app
              ((r.app (Hstar.Observation.Completion.embed y)).app (Hstar.Observation.Completion.embed x)) =
            (r.app (Hstar.Observation.Completion.embed y)).app (Hstar.Observation.Completion.embed x)) →
        h.comp (Hstar.Observation.Completion.Restricted.table r a (Hstar.Observation.Completion.embed x)) =
          Hstar.Observation.Completion.Restricted.table r (h.comp a) (Hstar.Observation.Completion.embed x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.observer_commute_table
/--
info: 'Hstar.Observation.Completion.observer_commute_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.observer_commute_table
/--
info: @Hstar.Observation.Completion.wellFounded_guard_edge : ∀ {α : Type} {T : Hstar.TestingLogic.Testable α} {P : α → Prop}
  {Rel : α → α → Prop} {d rel : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Classifies T P d →
    Hstar.Observation.Completion.RepresentsRel T Rel rel →
      (∀ (a : α), P a → Acc Rel a) →
        ∀ (s : Hstar.Observation.Completion),
          WellFounded
            (Hstar.Observation.Completion.Restricted.Edge (Hstar.Observation.Completion.filterRel T rel)
              ((Hstar.Observation.Completion.guardOp T.cast d).app s))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.wellFounded_guard_edge
/--
info: 'Hstar.Observation.Completion.wellFounded_guard_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.wellFounded_guard_edge

/-! ## Hstar.Oracle.RestrictedRecursion -/

/--
info: @Hstar.Observation.Completion.Restricted.fix_le : ∀ {r s b : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.Restricted.op r s).app b ≤ b → Hstar.Observation.Completion.Restricted.fix r s ≤ b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.fix_le
/--
info: 'Hstar.Observation.Completion.Restricted.fix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.fix_le
/--
info: @Hstar.Observation.Completion.Restricted.le_fix : ∀ {r s a : Hstar.Observation.Completion},
  WellFounded (Hstar.Observation.Completion.Restricted.Edge r s) →
    a ≤ (Hstar.Observation.Completion.Restricted.op r s).app a → a ≤ Hstar.Observation.Completion.Restricted.fix r s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.le_fix
/--
info: 'Hstar.Observation.Completion.Restricted.le_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.le_fix
/--
info: @Hstar.Observation.Completion.Restricted.le_fix_at : ∀ {r s a : Hstar.Observation.Completion}
  {x : Hstar.Observation.Behavior},
  Acc (Hstar.Observation.Completion.Restricted.Edge r s) x →
    a ≤ (Hstar.Observation.Completion.Restricted.op r s).app a →
      a.app (Hstar.Observation.Completion.embed x) ≤
        (Hstar.Observation.Completion.Restricted.fix r s).app (Hstar.Observation.Completion.embed x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.le_fix_at
/--
info: 'Hstar.Observation.Completion.Restricted.le_fix_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.le_fix_at
/--
info: @Hstar.Observation.Completion.Restricted.unique : ∀ {r s a : Hstar.Observation.Completion},
  WellFounded (Hstar.Observation.Completion.Restricted.Edge r s) →
    a = (Hstar.Observation.Completion.Restricted.op r s).app a → a = Hstar.Observation.Completion.Restricted.fix r s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Restricted.unique
/--
info: 'Hstar.Observation.Completion.Restricted.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Restricted.unique

/-! ## Hstar.Oracle.RouteRecursion -/

/--
info: @Hstar.Observation.Completion.DataPrograms.readsData_iff : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {f : Hstar.Observation.Completion},
  A.ReadsData f ↔ f.comp A.restrict = f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.readsData_iff
/--
info: 'Hstar.Observation.Completion.DataPrograms.readsData_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.readsData_iff
/--
info: @Hstar.Observation.Completion.DataPrograms.rows_universal : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {e : Hstar.Observation.Completion},
  A.Clean e →
    ((A.rows e).UniqueFix ↔
      ∀ (f : Hstar.Observation.Completion),
        A.ReadsData f → (Hstar.Observation.Completion.DataPrograms.route e f).Seeded)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.rows_universal
/--
info: 'Hstar.Observation.Completion.DataPrograms.rows_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.rows_universal

/-! ## Hstar.Oracle.RuleInduction -/

/--
info: @Hstar.Observation.Completion.Kernel.Box.generates : ∀ {b : Hstar.Observation.Completion} {B : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box b B →
    ∀ (a p : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Kernel.Generates a b p ↔
        Hstar.Observation.Completion.Kernel.extent p ⊆ OrderHom.lfp (Hstar.Observation.Completion.Kernel.infer a B)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.generates
/--
info: 'Hstar.Observation.Completion.Kernel.Box.generates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.generates
/--
info: @Hstar.Observation.Completion.Kernel.Box.reflected : ∀ {M : Hstar.Observation.Completion → Prop}
  {a b : Hstar.Observation.Completion} {B : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box b B →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
        M a →
          M b →
            M
              (Hstar.Observation.Completion.Kernel.reprSet
                (OrderHom.lfp (Hstar.Observation.Completion.Kernel.infer a B)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.reflected
/--
info: 'Hstar.Observation.Completion.Kernel.Box.reflected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.reflected
/--
info: @Hstar.Observation.Completion.Kernel.Generates.weaken : ∀ {a b a' b' p : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Generates a b p →
    Hstar.Observation.Completion.Kernel.step a' ≤ Hstar.Observation.Completion.Kernel.step a →
      Hstar.Observation.Completion.Kernel.step b ≤ Hstar.Observation.Completion.Kernel.step b' →
        Hstar.Observation.Completion.Kernel.Generates a' b' p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Generates.weaken
/--
info: 'Hstar.Observation.Completion.Kernel.Generates.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Generates.weaken
/--
info: Hstar.Observation.Completion.Kernel.alternatives_iff : ∀ (F : Set ℕ →o Set ℕ),
  Hstar.Observation.Completion.Kernel.Alternatives F ↔
    ∃ a b A B,
      Hstar.Observation.Completion.Kernel.Box a A ∧
        Hstar.Observation.Completion.Kernel.Box b B ∧ Hstar.Observation.Completion.Kernel.infer a B = F
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.alternatives_iff
/--
info: 'Hstar.Observation.Completion.Kernel.alternatives_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.alternatives_iff
/--
info: Hstar.Observation.Completion.Kernel.generates_total : ∀ (a : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.Generates a
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))
      (Hstar.Observation.Completion.embed ⊥) ↔
    Hstar.Observation.Completion.Kernel.Total a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.generates_total
/--
info: 'Hstar.Observation.Completion.Kernel.generates_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.generates_total

/-! ## Hstar.Oracle.RuleProjection -/

/--
info: Hstar.Observation.Completion.Kernel.box_left : Hstar.Observation.Completion.Kernel.Box
  (Hstar.Observation.Completion.Orbit.shift (Hstar.Observation.Completion.embed Hstar.PartrecCompiler.leftC)) fun i j =>
  (Nat.unpair i).1 = j
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.box_left
/--
info: 'Hstar.Observation.Completion.Kernel.box_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.box_left
/--
info: Hstar.Observation.Completion.Kernel.collapse_cost : Hstar.Observation.Completion.Kernel.collapseTerm.appCount = 123 ∧
  Hstar.Observation.Completion.Kernel.compactCollapse.appCount = 8 ∧ Hstar.Term.identity.appCount = 2
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.collapse_cost
/--
info: 'Hstar.Observation.Completion.Kernel.collapse_cost' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.collapse_cost
/--
info: Hstar.Observation.Completion.Kernel.collapse_not_operator : ¬∃ f,
    Hstar.Observation.Completion.Kernel.operator f =
      Hstar.Observation.Completion.Kernel.infer
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) fun x j => 0 = j
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.collapse_not_operator
/--
info: 'Hstar.Observation.Completion.Kernel.collapse_not_operator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.collapse_not_operator
/--
info: Hstar.Observation.Completion.Kernel.compactCollapse_exact : Hstar.Observation.Completion.embed
    (Hstar.Algebra.denote Hstar.Observation.Completion.Kernel.compactCollapse) =
  Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Observation.Completion.Kernel.collapseTerm)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.compactCollapse_exact
/--
info: 'Hstar.Observation.Completion.Kernel.compactCollapse_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.compactCollapse_exact
/--
info: Hstar.Observation.Completion.Kernel.infer_left : ∀ (a : Hstar.Observation.Completion) (X : Set ℕ) (j : ℕ),
  j ∈ (Hstar.Observation.Completion.Kernel.infer a fun i j => (Nat.unpair i).1 = j) X ↔
    ∃ k, Nat.pair j k ∈ (Hstar.Observation.Completion.Kernel.operator a) X
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.infer_left
/--
info: 'Hstar.Observation.Completion.Kernel.infer_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.infer_left

/-! ## Hstar.Oracle.RuleStrategy -/

/--
info: @Hstar.Observation.Completion.Kernel.Box.strategy : ∀ {a b : Hstar.Observation.Completion} {B : ℕ → ℕ → Prop},
  Hstar.Observation.Completion.Kernel.Box b B →
    (Hstar.Observation.Completion.Kernel.Generates a b (Hstar.Observation.Completion.embed ⊥) ↔
      ∃ l,
        Hstar.Observation.Completion.Kernel.step
              (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ≤
            Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product l b) ∧
          Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.product l a))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Box.strategy
/--
info: 'Hstar.Observation.Completion.Kernel.Box.strategy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Box.strategy
/--
info: @Hstar.Observation.Completion.Kernel.Generates.fire : ∀ {a b l p : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Generates a b p →
    Hstar.Observation.Completion.Kernel.step
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ≤
        Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product l b) →
      Hstar.Observation.Completion.Kernel.Generates a b
        ((Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product l a)).app p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Generates.fire
/--
info: 'Hstar.Observation.Completion.Kernel.Generates.fire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Generates.fire
/--
info: @Hstar.Observation.Completion.Kernel.Generates.of_strategy : ∀ {a b l : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Kernel.Total (Hstar.Observation.Completion.Kernel.product l a) →
    Hstar.Observation.Completion.Kernel.step
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ≤
        Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product l b) →
      Hstar.Observation.Completion.Kernel.Generates a b (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.Generates.of_strategy
/--
info: 'Hstar.Observation.Completion.Kernel.Generates.of_strategy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.Generates.of_strategy

/-! ## Hstar.Oracle.Saturation -/

/--
info: Hstar.Semiset.expand_name : ∀ (t : Hstar.Term),
  Hstar.QLess.meaning Hstar.QLess.qlessTable
      (Hstar.Semiset.expand.app (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))) =
    Hstar.Semiset.name (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.Semiset.expand_name
/--
info: 'Hstar.Semiset.expand_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.expand_name
/--
info: Hstar.Semiset.grow_stage : ∀ (F : Finset (Hstar.Term × Hstar.Term)) (t : Hstar.Term),
  Hstar.Observation.Completion.embed ((Hstar.Semiset.grow.app (Hstar.QLess.oracle F)).app (Hstar.PlotkinFlat.quote t)) =
    Hstar.Semiset.pack (Hstar.Semiset.neighbors (↑F) t)
-/
#guard_msgs in
#check @Hstar.Semiset.grow_stage
/--
info: 'Hstar.Semiset.grow_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.grow_stage

/-! ## Hstar.Oracle.ScottCases -/

/--
info: @Hstar.Observation.Completion.Shallow.Splits.isFold : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Shallow.Basis.IsFold z s (Hstar.Observation.Completion.Shallow.Splits.fold k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.isFold
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.isFold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.isFold
/--
info: @Hstar.Observation.Completion.Shallow.Splits.translation : ∀ {z s k : Hstar.Observation.Completion}
  {V : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Shallow.Splits.Uniform V →
    Hstar.Observation.Completion.Shallow.Splits z s k →
      ∀ {q : Hstar.Power.Pred []} (proof : Hstar.Power.Deriv Hstar.Power.Scope.full q),
        V
          (Hstar.Observation.Completion.Shallow.transPred
            (Hstar.Observation.Completion.Shallow.Enumerated.language z s
              (Hstar.Observation.Completion.Shallow.Splits.fold k))
            q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.translation
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.translation
/--
info: Hstar.Observation.Completion.Shallow.Splits.tree_closed : ∀ (a l : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Shallow.Enumerated.language (Hstar.Observation.Completion.Generation.Trees.leaf.app a)
        (Hstar.Observation.Completion.Generation.Trees.fork.app l)
        (Hstar.Observation.Completion.Shallow.Splits.fold
          Hstar.Observation.Completion.Shallow.Splits.spineDecoder)).Closed
    Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.tree_closed
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.tree_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.tree_closed
/--
info: Hstar.Observation.Completion.Shallow.Splits.uniform_valid : Hstar.Observation.Completion.Shallow.Splits.Uniform
  Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Splits.uniform_valid
/--
info: 'Hstar.Observation.Completion.Shallow.Splits.uniform_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Splits.uniform_valid

/-! ## Hstar.Oracle.ScottCode -/

/--
info: @Hstar.Observation.Completion.Structural.cast_clash : ∀ {t u : Hstar.Term},
  t ≠ u → Hstar.Observation.Completion.Structural.CODE.app (Hstar.ScottTree.tree t ⊔ Hstar.ScottTree.tree u) = TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.cast_clash
/--
info: 'Hstar.Observation.Completion.Structural.cast_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.cast_clash
/--
info: Hstar.Observation.Completion.Structural.passing : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.TESTCODE).app x =
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ↔
    ∃ t,
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.CODE).app x =
        Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.passing
/--
info: 'Hstar.Observation.Completion.Structural.passing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.passing
/--
info: Hstar.Observation.Completion.Structural.total_iff : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.CODE).app x = x ∧
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.check).app x =
        Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ↔
    ∃ t, x = Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.total_iff
/--
info: 'Hstar.Observation.Completion.Structural.total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.total_iff

/-! ## Hstar.Oracle.ScottEnum -/

/--
info: Hstar.ScottTree.enum_le : ∀ (f : Hstar.Observation.Behavior) (z : Hstar.Observation.Completion),
  Hstar.Observation.Completion.embed (Hstar.ScottTree.enumCode.app f) ≤ z ↔
    ∀ (t : Hstar.Term), Hstar.Observation.Completion.embed (f.app (Hstar.ScottTree.tree t)) ≤ z
-/
#guard_msgs in
#check @Hstar.ScottTree.enum_le
/--
info: 'Hstar.ScottTree.enum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.ScottTree.enum_le

/-! ## Hstar.Oracle.ScottFold -/

/--
info: Hstar.Observation.Completion.Shallow.ScottFold.closed : (Hstar.Observation.Completion.Shallow.Basis.concrete.byFolds
      Hstar.Observation.Completion.Shallow.ScottFold.program).Closed
  Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ScottFold.closed
/--
info: 'Hstar.Observation.Completion.Shallow.ScottFold.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ScottFold.closed
/--
info: @Hstar.Observation.Completion.Shallow.ScottFold.export_eq : ∀
  {x y : Hstar.Power.Term [Hstar.Power.Base.num] Hstar.Power.Base.num}
  (proof :
    Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Expr.all Hstar.Power.Base.num (Hstar.Power.Expr.eq x y))),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      (Hstar.Observation.Completion.Shallow.prog
        (Hstar.Observation.Completion.Shallow.Basis.concrete.byFolds
          Hstar.Observation.Completion.Shallow.ScottFold.program)
        x) =
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      (Hstar.Observation.Completion.Shallow.prog
        (Hstar.Observation.Completion.Shallow.Basis.concrete.byFolds
          Hstar.Observation.Completion.Shallow.ScottFold.program)
        y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ScottFold.export_eq
/--
info: 'Hstar.Observation.Completion.Shallow.ScottFold.export_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ScottFold.export_eq
/--
info: Hstar.Observation.Completion.Shallow.ScottFold.isFold : Hstar.Observation.Completion.Shallow.Basis.IsFold
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr))
  Hstar.Observation.Completion.Shallow.ScottFold.program
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ScottFold.isFold
/--
info: 'Hstar.Observation.Completion.Shallow.ScottFold.isFold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ScottFold.isFold

/-! ## Hstar.Oracle.ScottGame -/

/--
info: Hstar.Observation.Completion.Structural.boxed : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.box)).app x ≤
      Hstar.Observation.Completion.Structural.WIN ↔
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.r).app x ≤
      Hstar.Observation.Completion.Structural.QWIN
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.boxed
/--
info: 'Hstar.Observation.Completion.Structural.boxed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.boxed
/--
info: Hstar.Observation.Completion.Structural.game_rule : ∀ (x : Hstar.Observation.Completion),
  x ≤ Hstar.Observation.Completion.Structural.WIN ↔
    ((Hstar.Observation.Completion.embed Hstar.Observation.Behavior.rawBoox).app x).app
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.r) ≤
      Hstar.Observation.Completion.Structural.QWIN
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.game_rule
/--
info: 'Hstar.Observation.Completion.Structural.game_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.game_rule
/--
info: Hstar.Observation.Completion.Structural.game_sharp : ∀ (o : Ordinal.{0}),
  Hstar.Observation.Completion.Structural.arena.gameStage o = Hstar.Observation.Completion.Structural.WIN ↔
    Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.game_sharp
/--
info: 'Hstar.Observation.Completion.Structural.game_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.game_sharp
/--
info: Hstar.Observation.Completion.Structural.game_universal : Hstar.Observation.Completion.Structural.WIN.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.game_universal
/--
info: 'Hstar.Observation.Completion.Structural.game_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.game_universal
/--
info: Hstar.Observation.Completion.Structural.testwin_code : ∀ (t : Hstar.Term),
  Hstar.Observation.Completion.Structural.TESTWIN.app (Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t)) =
    if
        Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t).box ≤
          Hstar.Observation.Completion.Structural.WIN then
      Hstar.Observation.Completion.embed Hstar.Plotkin.idB
    else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.testwin_code
/--
info: 'Hstar.Observation.Completion.Structural.testwin_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.testwin_code
/--
info: Hstar.Observation.Completion.Structural.testwin_universal : Hstar.Observation.Completion.Structural.TESTWIN.Universal
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.testwin_universal
/--
info: 'Hstar.Observation.Completion.Structural.testwin_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.testwin_universal

/-! ## Hstar.Oracle.ScottProjection -/

/--
info: Hstar.Observation.Completion.Kernel.scott_compatible : Hstar.Observation.Completion.Kernel.scott.JoinCompatible
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.scott_compatible
/--
info: 'Hstar.Observation.Completion.Kernel.scott_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.scott_compatible
/--
info: Hstar.Observation.Completion.Kernel.scott_generates : ∀ (f g p : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.scott.Generates Hstar.Observation.Completion.Kernel.scott f g p ↔
    Hstar.Observation.Completion.Kernel.Generates f g p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.scott_generates
/--
info: 'Hstar.Observation.Completion.Kernel.scott_generates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.scott_generates
/--
info: Hstar.Observation.Completion.Kernel.scott_total : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Kernel.scott.Total f ↔ Hstar.Observation.Completion.Kernel.Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.scott_total
/--
info: 'Hstar.Observation.Completion.Kernel.scott_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.scott_total

/-! ## Hstar.Oracle.ScottRules -/

/--
info: Hstar.Observation.Completion.Structural.all_code : ∀ (t : Hstar.Term) (f : Hstar.Observation.Behavior),
  Hstar.Algebra.denote t = Hstar.ScottTree.enumCode.app (Hstar.Algebra.comp (Hstar.Algebra.denote Hstar.Term.box) f) →
    (Hstar.Observation.Completion.Structural.TESTWIN.app (Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t)) =
        Hstar.Observation.Completion.embed Hstar.Plotkin.idB ↔
      ∀ (u : Hstar.Term),
        Hstar.Observation.Completion.embed (f.app (Hstar.ScottTree.tree u)).box ≤
          Hstar.Observation.Completion.Structural.QWIN)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.all_code
/--
info: 'Hstar.Observation.Completion.Structural.all_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.all_code
/--
info: Hstar.Observation.Completion.Structural.map_cast : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Structural.WIN.app
      (f.comp (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.CODE)) =
    Hstar.Observation.Completion.Structural.WIN.app f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.map_cast
/--
info: 'Hstar.Observation.Completion.Structural.map_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.map_cast
/--
info: Hstar.Observation.Completion.Structural.maximal : ∀ (t : Hstar.Term) {x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t) ≤ x →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.CODE).app x =
        Hstar.Observation.Completion.embed (Hstar.ScottTree.tree t) ∨
      (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.CODE).app x =
        Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.maximal
/--
info: 'Hstar.Observation.Completion.Structural.maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.maximal
/--
info: Hstar.Observation.Completion.Structural.membership : ∀ (x : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.box)).app x ≤
      Hstar.Observation.Completion.Structural.WIN ↔
    Hstar.Observation.Completion.Structural.TESTWIN.app x =
        (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.TESTCODE).app x ∧
      Hstar.Observation.Completion.Structural.TESTWIN.app x ≤ Hstar.Observation.Completion.embed Hstar.Plotkin.idB
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.membership
/--
info: 'Hstar.Observation.Completion.Structural.membership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.membership
/--
info: Hstar.Observation.Completion.Structural.qwin_additive : Hstar.Observation.Completion.Structural.QWIN.Additive
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.qwin_additive
/--
info: 'Hstar.Observation.Completion.Structural.qwin_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.qwin_additive
/--
info: @Hstar.Observation.Completion.Structural.r_output_reject : ∀ {x : Hstar.Observation.Completion},
  ¬(Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.runCode).app x ≤
        Hstar.Observation.Completion.embed TOP.box →
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.Structural.r).app x =
      Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Structural.r_output_reject
/--
info: 'Hstar.Observation.Completion.Structural.r_output_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Structural.r_output_reject

/-! ## Hstar.Oracle.ScottSyntax -/

/--
info: Hstar.ScottTree.eq_code : ∀ (t u : Hstar.Term),
  (Hstar.ScottTree.eqCode.app (Hstar.ScottTree.tree t)).app (Hstar.ScottTree.tree u) =
    if t = u then Hstar.Algebra.denote Hstar.Term.identity else ⊥
-/
#guard_msgs in
#check @Hstar.ScottTree.eq_code
/--
info: 'Hstar.ScottTree.eq_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.ScottTree.eq_code
/--
info: Hstar.ScottTree.execute : ∀ (t : Hstar.Term), Hstar.ScottTree.eval.app (Hstar.ScottTree.tree t) = Hstar.Algebra.denote t
-/
#guard_msgs in
#check @Hstar.ScottTree.execute
/--
info: 'Hstar.ScottTree.execute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.ScottTree.execute

/-! ## Hstar.Oracle.SearchEquations -/

/--
info: Hstar.Observation.Completion.Reflection.Experiment.consistent : ¬Hstar.Observation.Completion.Reflection.Finite.Proves
    Hstar.Observation.Completion.Reflection.Experiment.alphabet
    (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
      (Hstar.Observation.Completion.Reflection.Finite.Program
        Hstar.Observation.Completion.Reflection.Experiment.alphabet))
    (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
      (Hstar.Observation.Completion.Reflection.Finite.Program
        Hstar.Observation.Completion.Reflection.Experiment.alphabet))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Experiment.consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Experiment.consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Experiment.consistent
/--
info: @Hstar.Observation.Completion.Reflection.Experiment.sound : ∀ {x y : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Experiment.Extra x y →
    Hstar.Observation.Completion.DataTerms.value x = Hstar.Observation.Completion.DataTerms.value y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Experiment.sound
/--
info: 'Hstar.Observation.Completion.Reflection.Experiment.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Experiment.sound
/--
info: Hstar.Observation.Completion.Reflection.Experiment.valid : Hstar.Observation.Completion.Reflection.Experiment.alphabet.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Experiment.valid
/--
info: 'Hstar.Observation.Completion.Reflection.Experiment.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Experiment.valid

/-! ## Hstar.Oracle.SeededJoin -/

/--
info: @Hstar.Observation.Completion.Seeded.iff_eliminate : ∀ {f : Hstar.Observation.Completion},
  f.Seeded ↔
    ∀ (g : Hstar.Observation.Completion),
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp g).UniqueFix →
        (f ⊔ g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.iff_eliminate
/--
info: 'Hstar.Observation.Completion.Seeded.iff_eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.iff_eliminate
/--
info: @Hstar.Observation.Completion.Seeded.join : ∀ {f g : Hstar.Observation.Completion},
  f.Seeded →
    g.Seeded →
      (∀ (x y : Hstar.Observation.Completion), f.app (x ⊔ y) = f.app x ⊔ f.app y) →
        f.comp g ≤ g.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app (f ⊔ g)) →
          (f ⊔ g).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.join
/--
info: 'Hstar.Observation.Completion.Seeded.join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.join
/--
info: @Hstar.Observation.Completion.Seeded.rotate : ∀ {f g : Hstar.Observation.Completion},
  (f.comp g).Seeded → (∀ (x y : Hstar.Observation.Completion), f.app (x ⊔ y) = f.app x ⊔ f.app y) → (g.comp f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.rotate
/--
info: 'Hstar.Observation.Completion.Seeded.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.rotate

/-! ## Hstar.Oracle.SelectableTrees -/

/--
info: @Hstar.Observation.Completion.Generation.Trees.comprehension : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (φ : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Shallow.Basis.concrete.Form Hstar.Observation.Completion.Shallow.Basis.Valid φ →
          Hstar.Observation.Completion.Shallow.Basis.Valid
            (Hstar.Observation.Completion.Shallow.Basis.concrete.collect
              (Hstar.Observation.Completion.Generation.member
                (Hstar.Observation.Completion.Generation.Trees.enumerate e))
              φ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.Trees.comprehension
/--
info: 'Hstar.Observation.Completion.Generation.Trees.comprehension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.Trees.comprehension
/--
info: @Hstar.Observation.Completion.Generation.Trees.guards : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      Hstar.Observation.Completion.Guards (Hstar.Observation.Completion.Generation.Trees.Tree D)
        (Hstar.Observation.Completion.Generation.guard (Hstar.Observation.Completion.Generation.Trees.enumerate e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.Trees.guards
/--
info: 'Hstar.Observation.Completion.Generation.Trees.guards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.Trees.guards
/--
info: @Hstar.Observation.Completion.Generation.Trees.selectable : ∀ {D : Hstar.Observation.Completion → Prop},
  Hstar.Observation.Completion.Generation.Selectable D →
    Hstar.Observation.Completion.Generation.Selectable (Hstar.Observation.Completion.Generation.Trees.Tree D)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.Trees.selectable
/--
info: 'Hstar.Observation.Completion.Generation.Trees.selectable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.Trees.selectable

/-! ## Hstar.Oracle.Selection -/

/--
info: @Hstar.EffectiveHierarchy.Positive.select : ∀ {P : ℕ × ℕ → Prop},
  Hstar.EffectiveHierarchy.Positive P →
    (∀ (n : ℕ), ∃ k, P (n, k)) → ∃ f, (∀ (n : ℕ), P (n, f n)) ∧ Hstar.EffectiveHierarchy.Positive fun p => f p.1 = p.2
-/
#guard_msgs in
#check @Hstar.EffectiveHierarchy.Positive.select
/--
info: 'Hstar.EffectiveHierarchy.Positive.select' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.EffectiveHierarchy.Positive.select

/-! ## Hstar.Oracle.SelectorGuard -/

/--
info: @Hstar.Observation.Completion.Generation.guard_exact : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      Hstar.Observation.Completion.Guards D (Hstar.Observation.Completion.Generation.guard e)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.guard_exact
/--
info: 'Hstar.Observation.Completion.Generation.guard_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.guard_exact
/--
info: @Hstar.Observation.Completion.Generation.member_decodes : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (x : Hstar.Observation.Completion),
        Hstar.Observation.Completion.Shallow.Basis.Decodes ((Hstar.Observation.Completion.Generation.member e).app x)
          (D x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.member_decodes
/--
info: 'Hstar.Observation.Completion.Generation.member_decodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.member_decodes
/--
info: @Hstar.Observation.Completion.Generation.select_box_iff : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    Hstar.Observation.Completion.Generation.Selectable D →
      ∀ (x : Hstar.Observation.Completion),
        (∃ p, Hstar.Observation.Completion.Generation.select e p = Hstar.Observation.Completion.Generation.box.app x) ↔
          D x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.select_box_iff
/--
info: 'Hstar.Observation.Completion.Generation.select_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.select_box_iff
/--
info: @Hstar.Observation.Completion.Generation.selectable_iff : ∀ {D : Hstar.Observation.Completion → Prop}
  {e : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Enumerates D e →
    (Hstar.Observation.Completion.Generation.Selectable D ↔
      ∀ (x : Hstar.Observation.Completion),
        D x →
          ∃ p, Hstar.Observation.Completion.Generation.select e p = Hstar.Observation.Completion.Generation.box.app x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Generation.selectable_iff
/--
info: 'Hstar.Observation.Completion.Generation.selectable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Generation.selectable_iff

/-! ## Hstar.Oracle.Semantic -/

/--
info: Hstar.Observation.Completion.no_divergence : ∀ (o c : Hstar.Observation.Completion),
  ¬∀ (e : Hstar.Observation.Behavior),
      ((Hstar.Observation.Completion.embed e).app c = Hstar.Observation.Completion.embed ⊥ →
          (o.app (Hstar.Observation.Completion.embed e)).app c = Hstar.Observation.Completion.embed Hstar.Plotkin.idB) ∧
        ((Hstar.Observation.Completion.embed e).app c = Hstar.Observation.Completion.embed Hstar.Plotkin.idB →
          (o.app (Hstar.Observation.Completion.embed e)).app c = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_divergence
/--
info: 'Hstar.Observation.Completion.no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_divergence
/--
info: Hstar.Observation.Completion.no_totality : ∀ (o c : Hstar.Observation.Completion),
  ¬∀ (e : Hstar.Observation.Behavior),
      have r := fun i =>
        ((Hstar.Observation.Completion.embed e).app c).app
          (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i));
      (∀ (i : ℕ),
          r i = Hstar.Observation.Completion.embed Hstar.Plotkin.idB ∨ r i = Hstar.Observation.Completion.embed ⊥) →
        ((∀ (i : ℕ), r i = Hstar.Observation.Completion.embed Hstar.Plotkin.idB) →
            (o.app (Hstar.Observation.Completion.embed e)).app c =
              Hstar.Observation.Completion.embed Hstar.Plotkin.idB) ∧
          ((∃ i, r i = Hstar.Observation.Completion.embed ⊥) →
            (o.app (Hstar.Observation.Completion.embed e)).app c = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_totality
/--
info: 'Hstar.Observation.Completion.no_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_totality
/--
info: Hstar.Observation.Completion.no_totality_below_identity : ∀ (o c : Hstar.Observation.Completion),
  ¬∀ (e : Hstar.Observation.Behavior),
      have r := fun i =>
        ((Hstar.Observation.Completion.embed e).app c).app
          (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i));
      (∀ (i : ℕ),
          r i = Hstar.Observation.Completion.embed Hstar.Plotkin.idB ∨ r i = Hstar.Observation.Completion.embed ⊥) →
        ((∀ (i : ℕ), r i = Hstar.Observation.Completion.embed Hstar.Plotkin.idB) →
            (o.app (Hstar.Observation.Completion.embed e)).app c =
              Hstar.Observation.Completion.embed Hstar.Plotkin.idB) ∧
          ((∃ i, r i = Hstar.Observation.Completion.embed ⊥) →
            (o.app (Hstar.Observation.Completion.embed e)).app c ≤
                Hstar.Observation.Completion.embed Hstar.Plotkin.idB →
              (o.app (Hstar.Observation.Completion.embed e)).app c = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_totality_below_identity
/--
info: 'Hstar.Observation.Completion.no_totality_below_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_totality_below_identity

/-! ## Hstar.Oracle.Semi -/

/--
info: Hstar.QLess.computesSemiPredicate_iff_coanalytic : ∀ (P : ℕ → Prop),
  (∃ t, Hstar.QLess.ComputesSemiPredicate t P) ↔ Hstar.EffectiveHierarchy.Coanalytic P
-/
#guard_msgs in
#check @Hstar.QLess.computesSemiPredicate_iff_coanalytic
/--
info: 'Hstar.QLess.computesSemiPredicate_iff_coanalytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.computesSemiPredicate_iff_coanalytic

/-! ## Hstar.Oracle.Semiset -/

/--
info: Hstar.Semiset.consume : ∀ (s : Set Hstar.Term) (f : Hstar.Observation.Completion),
  (Hstar.Semiset.pack s).app f = ⨆ t ∈ s, f.app (Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t))
-/
#guard_msgs in
#check @Hstar.Semiset.consume
/--
info: 'Hstar.Semiset.consume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.consume
/--
info: Hstar.Semiset.pack_le_iff : ∀ (s r : Set Hstar.Term), Hstar.Semiset.pack s ≤ Hstar.Semiset.pack r ↔ s ⊆ r
-/
#guard_msgs in
#check @Hstar.Semiset.pack_le_iff
/--
info: 'Hstar.Semiset.pack_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.pack_le_iff

/-! ## Hstar.Oracle.SemisetCheck -/

/--
info: Hstar.Semiset.checked_isClosure : Hstar.Observation.OTerm.IsClosure (Hstar.QLess.approx Hstar.QLess.qlessTable)
  Hstar.Semiset.checked
-/
#guard_msgs in
#check @Hstar.Semiset.checked_isClosure
/--
info: 'Hstar.Semiset.checked_isClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.checked_isClosure
/--
info: @Hstar.Semiset.checked_nonempty : ∀ {x : Hstar.Observation.OTerm} {s : Set Hstar.Term} {t : Hstar.Term},
  Hstar.Semiset.sem x = Hstar.Semiset.pack s →
    t ∈ s →
      ¬Hstar.Semiset.mixed s →
        Hstar.Semiset.sem (Hstar.Semiset.checked.app x) = Hstar.Semiset.name (Hstar.Algebra.denote t)
-/
#guard_msgs in
#check @Hstar.Semiset.checked_nonempty
/--
info: 'Hstar.Semiset.checked_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.checked_nonempty
/--
info: @Hstar.Semiset.checked_spec : ∀ {x : Hstar.Observation.OTerm} {s : Set Hstar.Term},
  Hstar.Semiset.sem x = Hstar.Semiset.pack s →
    Hstar.Semiset.sem (Hstar.Semiset.checked.app x) =
      if Hstar.Semiset.mixed s then Hstar.Observation.Completion.embed TOP
      else Hstar.Semiset.pack (Hstar.Semiset.saturate s)
-/
#guard_msgs in
#check @Hstar.Semiset.checked_spec
/--
info: 'Hstar.Semiset.checked_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.checked_spec

/-! ## Hstar.Oracle.SemisetClosure -/

/--
info: Hstar.Semiset.cast_isClosure : Hstar.Observation.OTerm.IsClosure (Hstar.QLess.approx Hstar.QLess.qlessTable)
  Hstar.Semiset.cast
-/
#guard_msgs in
#check @Hstar.Semiset.cast_isClosure
/--
info: 'Hstar.Semiset.cast_isClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.cast_isClosure
/--
info: @Hstar.Semiset.cast_spec : ∀ {x : Hstar.Observation.OTerm} {s : Set Hstar.Term},
  Hstar.Semiset.sem x = Hstar.Semiset.pack s →
    Hstar.Semiset.sem (Hstar.Semiset.cast.app x) = Hstar.Semiset.pack (Hstar.Semiset.saturate s)
-/
#guard_msgs in
#check @Hstar.Semiset.cast_spec
/--
info: 'Hstar.Semiset.cast_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.cast_spec

/-! ## Hstar.Oracle.SemisetConsumer -/

/--
info: @Hstar.Semiset.Represents.apply : ∀ {s r : Set Hstar.Term} {x y : Hstar.Observation.Behavior},
  Hstar.Semiset.Represents s x →
    Hstar.Semiset.Represents r y →
      Hstar.Semiset.Represents (Hstar.Semiset.bind s fun t => Hstar.Semiset.bind r fun u => {t.app u}) (x.app y)
-/
#guard_msgs in
#check @Hstar.Semiset.Represents.apply
/--
info: 'Hstar.Semiset.Represents.apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.Represents.apply
/--
info: @Hstar.Semiset.binary_partial : ∀ {s r : Set Hstar.Term} {x y : Hstar.Observation.Behavior}
  {a b op : Hstar.Observation.OTerm} {z : Hstar.Observation.Completion},
  Hstar.Semiset.sem a = Hstar.Semiset.pack s →
    Hstar.Semiset.sem b = Hstar.Semiset.pack r →
      Hstar.Semiset.Represents s x →
        Hstar.Semiset.Represents r y →
          (∀ (t u : Hstar.Term),
              Hstar.Algebra.denote t = x →
                Hstar.Algebra.denote u = y →
                  Hstar.Semiset.sem
                      ((op.app (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))).app
                        (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote u))) =
                    z) →
            Hstar.Semiset.sem (Hstar.Semiset.binary op a b) = z
-/
#guard_msgs in
#check @Hstar.Semiset.binary_partial
/--
info: 'Hstar.Semiset.binary_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.binary_partial
/--
info: @Hstar.Semiset.bind_mono : ∀ {s r : Set Hstar.Term} {k l : Hstar.Term → Set Hstar.Term},
  Hstar.Semiset.saturate s ⊆ Hstar.Semiset.saturate r →
    (∀ (t u : Hstar.Term),
        Hstar.Algebra.denote t = Hstar.Algebra.denote u → Hstar.Semiset.saturate (k t) ⊆ Hstar.Semiset.saturate (l u)) →
      Hstar.Semiset.saturate (Hstar.Semiset.bind s k) ⊆ Hstar.Semiset.saturate (Hstar.Semiset.bind r l)
-/
#guard_msgs in
#check @Hstar.Semiset.bind_mono
/--
info: 'Hstar.Semiset.bind_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.bind_mono
/--
info: @Hstar.Semiset.compare_partial : ∀ {s r : Set Hstar.Term} {x y : Hstar.Observation.Behavior}
  {a b : Hstar.Observation.OTerm},
  Hstar.Semiset.sem a = Hstar.Semiset.pack s →
    Hstar.Semiset.sem b = Hstar.Semiset.pack r →
      Hstar.Semiset.Represents s x →
        Hstar.Semiset.Represents r y →
          Hstar.Semiset.sem (Hstar.Semiset.compareCode a b) =
            Hstar.QLess.verdict (Hstar.Observation.Completion.embed x ≤ Hstar.Semiset.sem (Hstar.QLess.prog y))
-/
#guard_msgs in
#check @Hstar.Semiset.compare_partial
/--
info: 'Hstar.Semiset.compare_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.compare_partial
/--
info: @Hstar.Semiset.consume_bind : ∀ {f : Hstar.Observation.Completion} (s : Set Hstar.Term)
  {k : Hstar.Term → Set Hstar.Term},
  (∀ (t : Hstar.Term),
      f.app (Hstar.Observation.Completion.embed (Hstar.PlotkinFlat.quote t)) = Hstar.Semiset.pack (k t)) →
    (Hstar.Semiset.pack s).app f = Hstar.Semiset.pack (Hstar.Semiset.bind s k)
-/
#guard_msgs in
#check @Hstar.Semiset.consume_bind
/--
info: 'Hstar.Semiset.consume_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.consume_bind
/--
info: Hstar.Semiset.consumer_le_iff : ∀ (s r : Set Hstar.Term),
  (∀ (f : Hstar.Observation.Completion),
      Hstar.Semiset.Extensional f → (Hstar.Semiset.pack s).app f ≤ (Hstar.Semiset.pack r).app f) ↔
    Hstar.Semiset.saturate s ⊆ Hstar.Semiset.saturate r
-/
#guard_msgs in
#check @Hstar.Semiset.consumer_le_iff
/--
info: 'Hstar.Semiset.consumer_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.consumer_le_iff
/--
info: Hstar.Semiset.extensional_iff : ∀ (f : Hstar.Observation.Completion),
  Hstar.Semiset.Extensional f ↔
    ∀ (s : Set Hstar.Term) (x : Hstar.Observation.Behavior),
      Hstar.Semiset.Represents s x → (Hstar.Semiset.pack s).app f = (Hstar.Semiset.name x).app f
-/
#guard_msgs in
#check @Hstar.Semiset.extensional_iff
/--
info: 'Hstar.Semiset.extensional_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.extensional_iff

/-! ## Hstar.Oracle.SemisetLearning -/

/--
info: @Hstar.QLess.meaning_iUnion : ∀ {R : ℕ → Hstar.QLess.Table},
  Monotone R → ∀ (a : Hstar.Observation.OTerm), Hstar.QLess.meaning (⋃ n, R n) a = ⨆ n, Hstar.QLess.meaning (R n) a
-/
#guard_msgs in
#check @Hstar.QLess.meaning_iUnion
/--
info: 'Hstar.QLess.meaning_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.meaning_iUnion
/--
info: @Hstar.Semiset.consume_stage : ∀ {R : Hstar.QLess.Table},
  R ⊆ Hstar.QLess.qlessTable →
    ∀ (t : Hstar.Term) {f : Hstar.Observation.Completion},
      Hstar.Semiset.Extensional f →
        (Hstar.QLess.meaning R
                (Hstar.Semiset.expand.app (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t)))).app
            f =
          (Hstar.Semiset.name (Hstar.Algebra.denote t)).app f
-/
#guard_msgs in
#check @Hstar.Semiset.consume_stage
/--
info: 'Hstar.Semiset.consume_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.consume_stage
/--
info: @Hstar.Semiset.expand_limit_iff : ∀ {tables : ℕ → Hstar.QLess.Table},
  Monotone tables →
    (∀ (n : ℕ), tables n ⊆ Hstar.QLess.qlessTable) →
      ∀ (t : Hstar.Term),
        ⨆ n,
              Hstar.QLess.meaning (tables n)
                (Hstar.Semiset.expand.app (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))) =
            Hstar.Semiset.name (Hstar.Algebra.denote t) ↔
          Hstar.Semiset.Covers tables t
-/
#guard_msgs in
#check @Hstar.Semiset.expand_limit_iff
/--
info: 'Hstar.Semiset.expand_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.expand_limit_iff

/-! ## Hstar.Oracle.SemisetLimit -/

/--
info: @Hstar.Semiset.class_not_re : ∀ {x : Hstar.Observation.Behavior},
  x ≠ TOP → ¬REPred fun n => ∃ t, Hstar.PartrecCompiler.encodeTerm t = n ∧ Hstar.Algebra.denote t = x
-/
#guard_msgs in
#check @Hstar.Semiset.class_not_re
/--
info: 'Hstar.Semiset.class_not_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.class_not_re
/--
info: Hstar.Semiset.pack_pure_iff : ∀ (s : Set Hstar.Term),
  (∃ b, Hstar.Semiset.pack s = Hstar.Observation.Completion.embed b) ↔
    REPred fun n => ∃ t, Hstar.PartrecCompiler.encodeTerm t = n ∧ t ∈ s
-/
#guard_msgs in
#check @Hstar.Semiset.pack_pure_iff
/--
info: 'Hstar.Semiset.pack_pure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.pack_pure_iff

/-! ## Hstar.Oracle.SemisetOperations -/

/--
info: @Hstar.Semiset.compareCode_spec : ∀ {x y : Hstar.Observation.OTerm} {a b : Hstar.Observation.Behavior},
  Hstar.Semiset.sem x = Hstar.Semiset.name a →
    Hstar.Semiset.sem y = Hstar.Semiset.name b →
      Hstar.Semiset.sem (Hstar.Semiset.compareCode x y) =
        Hstar.QLess.verdict (Hstar.Observation.Completion.embed a ≤ Hstar.Semiset.sem (Hstar.QLess.prog b))
-/
#guard_msgs in
#check @Hstar.Semiset.compareCode_spec
/--
info: 'Hstar.Semiset.compareCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.compareCode_spec
/--
info: @Hstar.Semiset.eval_spec : ∀ {x : Hstar.Observation.OTerm} {a : Hstar.Observation.Behavior},
  Hstar.Semiset.sem x = Hstar.Semiset.name a →
    Hstar.Semiset.sem (Hstar.Semiset.eval x) = Hstar.Observation.Completion.embed a
-/
#guard_msgs in
#check @Hstar.Semiset.eval_spec
/--
info: 'Hstar.Semiset.eval_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.eval_spec
/--
info: @Hstar.Semiset.qapp_spec : ∀ {f x : Hstar.Observation.OTerm} {a b : Hstar.Observation.Behavior},
  Hstar.Semiset.sem f = Hstar.Semiset.name a →
    Hstar.Semiset.sem x = Hstar.Semiset.name b →
      Hstar.Semiset.sem (Hstar.Semiset.qapp f x) = Hstar.Semiset.name (a.app b)
-/
#guard_msgs in
#check @Hstar.Semiset.qapp_spec
/--
info: 'Hstar.Semiset.qapp_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Semiset.qapp_spec

/-! ## Hstar.Oracle.SequentCalculus -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Derive.least : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {f : U} {p q : Hstar.Observation.Completion.Reflection.Sequent.Cell U},
  Hstar.Observation.Completion.Reflection.Sequent.Derive f d p q →
    Hstar.Observation.Completion.Reflection.Sequent.Rules r f d → r p q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Derive.least
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Derive.least' does not depend on any axioms
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Derive.least
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Rules.hilbert : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  (h :
    Hstar.Observation.Completion.Reflection.Sequent.Recursion
      (Hstar.Observation.Completion.Reflection.Sequent.basis U)),
  Hstar.Observation.Completion.Reflection.Sequent.Rules r h.prev d →
    ∀ {Γ : Hstar.Power.Ctx} {q : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
      (a :
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.Sequent.language d)
          h.fold Hstar.Observation.Completion.Reflection.Unrestricted Γ q),
      r (Hstar.Observation.Completion.Reflection.Sequent.context d Γ) q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Rules.hilbert
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Rules.hilbert' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Rules.hilbert
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.full : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  (h :
    Hstar.Observation.Completion.Reflection.Sequent.Recursion (Hstar.Observation.Completion.Reflection.Sequent.basis U))
  (d : Hstar.Observation.Completion.Reflection.Sequent.Cell U) {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (a : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Sequent.Derive h.prev d
    (Hstar.Observation.Completion.Reflection.Sequent.context d Γ)
    ((Hstar.Observation.Completion.Reflection.Sequent.language d).translate p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.full
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.full

/-! ## Hstar.Oracle.SequentEquality -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.congruence : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ {p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {x y : U},
      r p (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq x y) →
        ∀ (f : U),
          r p
            (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq
              ((Hstar.Observation.Completion.Reflection.Sequent.basis U).dot none f x)
              ((Hstar.Observation.Completion.Reflection.Sequent.basis U).dot none f y))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.congruence
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.congruence' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.congruence
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.covers_iff : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Core r →
    ∀ (a : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      Hstar.Observation.Completion.Reflection.Sequent.Covers r a ↔
        r (Hstar.Observation.Completion.Reflection.Sequent.trivialQ U)
          (Hstar.Observation.Completion.Reflection.Sequent.existsArg a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.covers_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.covers_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.covers_iff

/-! ## Hstar.Oracle.SequentExistence -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Core.reject_iff : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Core r →
    ∀ (p a : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      r p (Hstar.Observation.Completion.Reflection.Sequent.reject a) ↔
        r (a.pull (Hstar.Observation.Completion.Reflection.Sequent.repack U))
          (p.neg.pull (Hstar.Observation.Completion.Reflection.Sequent.basis U).tl)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Core.reject_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Core.reject_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Core.reject_iff
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Core.use_existence : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Core r →
    ∀ (a : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      r (Hstar.Observation.Completion.Reflection.Sequent.reject a)
          (Hstar.Observation.Completion.Reflection.Sequent.absurdQ U) →
        Hstar.Observation.Completion.Reflection.Sequent.Covers r a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Core.use_existence
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Core.use_existence' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Core.use_existence
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.existence_iff : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ (a : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      Hstar.Observation.Completion.Reflection.Sequent.Covers r a ↔
        r (Hstar.Observation.Completion.Reflection.Sequent.reject a)
          (Hstar.Observation.Completion.Reflection.Sequent.absurdQ U)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.existence_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.existence_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.existence_iff

/-! ## Hstar.Oracle.SequentFormation -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.forms : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀
      (h :
        Hstar.Observation.Completion.Reflection.Sequent.Recursion
          (Hstar.Observation.Completion.Reflection.Sequent.basis U)),
      Hstar.Observation.Completion.Reflection.Sequent.Constructors r d →
        Hstar.Observation.Completion.Reflection.Sequent.Inducts r d →
          Hstar.Observation.Completion.Reflection.Sequent.Collection r d →
            Hstar.Observation.Completion.Reflection.Sequent.Forms r d h
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.forms
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.forms' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.forms

/-! ## Hstar.Oracle.SequentFrame -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Cell.meet_pull : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  (p q : Hstar.Observation.Completion.Reflection.Sequent.Cell U) (t : U), (p.meet q).pull t = (p.pull t).meet (q.pull t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Cell.meet_pull
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Cell.meet_pull' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Cell.meet_pull
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.challenge_all : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  (p : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
  Hstar.Observation.Completion.Reflection.Sequent.challenge p.neg.rank p.all.body =
    (p.pull (Hstar.Observation.Completion.Reflection.Sequent.repack U)).neg
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.challenge_all
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.challenge_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.challenge_all

/-! ## Hstar.Oracle.SequentInduction -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.inducts : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀
      (h :
        Hstar.Observation.Completion.Reflection.Sequent.Recursion
          (Hstar.Observation.Completion.Reflection.Sequent.basis U)),
      Hstar.Observation.Completion.Reflection.Sequent.Cases r d →
        Hstar.Observation.Completion.Reflection.Sequent.Total r d h.prev →
          Hstar.Observation.Completion.Reflection.Sequent.Inducts r d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.inducts
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.inducts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.inducts

/-! ## Hstar.Oracle.SequentLanguage -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.collect_iff : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  (d : Hstar.Observation.Completion.Reflection.Sequent.Cell U)
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ (q : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      r (Hstar.Observation.Completion.Reflection.Sequent.trivialQ U)
          ((Hstar.Observation.Completion.Reflection.Sequent.language d).collect q) ↔
        Hstar.Observation.Completion.Reflection.Sequent.Covers r
          (Hstar.Observation.Completion.Reflection.Sequent.agreement d q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.collect_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.collect_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.collect_iff

/-! ## Hstar.Oracle.SequentLogic -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Core.stable : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Core r →
    ∀ (p : Hstar.Observation.Completion.Reflection.Sequent.Cell U), r p.neg.neg p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Core.stable
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Core.stable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Core.stable
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Core.universal : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Core r →
    ∀ (p q : Hstar.Observation.Completion.Reflection.Sequent.Cell U),
      r p q.all ↔
        r (p.pull (Hstar.Observation.Completion.Reflection.Sequent.basis U).tl)
          (q.pull (Hstar.Observation.Completion.Reflection.Sequent.repack U))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Core.universal
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Core.universal' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Core.universal

/-! ## Hstar.Oracle.SequentOrder -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.down : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ {j : U → U → U} {p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {x y z : U},
      Hstar.Observation.Completion.Reflection.Sequent.Logic.Pointwise j →
        j z x = x →
          r p (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq x y) →
            r p (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq (j z y) y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.down
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.down' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.down
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.up : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ {j : U → U → U} {p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} {x y z : U},
      Hstar.Observation.Completion.Reflection.Sequent.Logic.Pointwise j →
        (∀ (u v w : U), j (j u v) w = j u (j v w)) →
          j x y = y →
            r p (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq (j z x) x) →
              r p (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq (j z y) y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.up
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.up' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.up
/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.zero : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀ {j : U → U → U} {x z : U},
      Hstar.Observation.Completion.Reflection.Sequent.Logic.Pointwise j →
        ∀ (f bot : U),
          (Hstar.Observation.Completion.Reflection.Sequent.basis U).dot none f bot = bot →
            j z bot = z →
              j z ((Hstar.Observation.Completion.Reflection.Sequent.basis U).dot none f x) =
                  (Hstar.Observation.Completion.Reflection.Sequent.basis U).dot none f x →
                r (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq x bot)
                  (Hstar.Observation.Completion.Reflection.Sequent.Cell.eq z bot)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.zero
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.zero

/-! ## Hstar.Oracle.SequentSpelling -/

/--
info: Hstar.Observation.Completion.Reflection.Spelling.full : ∀ (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Infer
    (Hstar.Observation.Completion.Reflection.Finite.code a
      (Hstar.Observation.Completion.Reflection.Spelling.env
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) Γ).key)
    (Hstar.Observation.Completion.Reflection.Finite.code a
      (Hstar.Observation.Completion.Reflection.Spelling.query a
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p).key)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.full
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.full
/--
info: Hstar.Observation.Completion.Reflection.Spelling.meaning : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx},
  a.Valid →
    ∀ (p : Hstar.Power.Pred Γ) {e : Hstar.Observation.Completion} {ρ : Hstar.Power.Env Γ},
      (Hstar.Observation.Completion.Shallow.Splits.Matches (Hstar.Observation.Completion.DataTerms.value a.z)
          (Hstar.Observation.Completion.DataTerms.value a.s) (Hstar.Observation.Completion.DataTerms.value a.k) e
          fun {s} => ρ) →
        (Hstar.Observation.Completion.Reflection.Holds
            (Hstar.Observation.Completion.Reflection.Spelling.query a
                (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p).rank
            ((Hstar.Observation.Completion.DataTerms.value
                  (Hstar.Observation.Completion.Reflection.Spelling.query a
                      (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) p).body).app
              e) ↔
          Hstar.Power.eval (fun {s} => ρ) p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.meaning
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.meaning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.meaning
/--
info: Hstar.Observation.Completion.Reflection.Spelling.query_eq : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (d : Hstar.Observation.Completion.Reflection.Spelling.Raw) {Γ : Hstar.Power.Ctx} (p : Hstar.Power.Pred Γ),
  Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
      (Hstar.Observation.Completion.Reflection.Spelling.query a d p) =
    (Hstar.Observation.Completion.Reflection.Sequent.language
          (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a d)).translate
      p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.query_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.query_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.query_eq
/--
info: Hstar.Observation.Completion.Reflection.Spelling.term_eq : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet) {Γ : Hstar.Power.Ctx}
  (x : Hstar.Power.Term Γ Hstar.Power.Base.num),
  Hstar.Observation.Completion.Reflection.Finite.code a (Hstar.Observation.Completion.Reflection.Spelling.term a x) =
    Hstar.Observation.Completion.Shallow.transNum
      (Hstar.Observation.Completion.Reflection.Sequent.basis (Hstar.Observation.Completion.Reflection.Finite.Program a))
      x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.term_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.term_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.term_eq

/-! ## Hstar.Oracle.SequentTerms -/

/--
info: Hstar.Observation.Completion.Reflection.Spelling.Raw.data_eq : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.data a) =
    Hstar.Observation.Completion.Reflection.Finite.guardCell a
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.Raw.data_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.Raw.data_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.Raw.data_eq
/--
info: Hstar.Observation.Completion.Reflection.Spelling.Raw.key_eq : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet)
  (p : Hstar.Observation.Completion.Reflection.Spelling.Raw),
  Hstar.Observation.Completion.Reflection.Finite.code a p.key =
    (Hstar.Observation.Completion.Reflection.Board.send
        (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell a p)).key
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Spelling.Raw.key_eq
/--
info: 'Hstar.Observation.Completion.Reflection.Spelling.Raw.key_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Spelling.Raw.key_eq

/-! ## Hstar.Oracle.SequentTransfer -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.induction : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop}
  {d q : Hstar.Observation.Completion.Reflection.Sequent.Cell U},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    Hstar.Observation.Completion.Reflection.Sequent.Growth r d →
      Hstar.Observation.Completion.Reflection.Sequent.Inducts r d →
        Hstar.Observation.Completion.Reflection.Sequent.Covers r
            (Hstar.Observation.Completion.Reflection.Sequent.agreement d q) →
          r (Hstar.Observation.Completion.Reflection.Sequent.trivialQ U)
            (Hstar.Observation.Completion.Reflection.Sequent.inductionQuery d q)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.induction
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.induction' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.induction

/-! ## Hstar.Oracle.SequentTranslation -/

/--
info: @Hstar.Observation.Completion.Reflection.Sequent.Logic.translate : ∀ {U : Type}
  [inst : Hstar.Observation.Completion.Reflection.Sequent.Frame U]
  {d : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
  {r :
    Hstar.Observation.Completion.Reflection.Sequent.Cell U →
      Hstar.Observation.Completion.Reflection.Sequent.Cell U → Prop},
  Hstar.Observation.Completion.Reflection.Sequent.Logic r →
    ∀
      (h :
        Hstar.Observation.Completion.Reflection.Sequent.Recursion
          (Hstar.Observation.Completion.Reflection.Sequent.basis U)),
      Hstar.Observation.Completion.Reflection.Sequent.Forms r d h →
        Hstar.Observation.Completion.Reflection.Sequent.Inducts r d →
          ∀ {A : Hstar.Power.Ctx → Hstar.Observation.Completion.Reflection.Sequent.Cell U → Type},
            (∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Sequent.Cell U} (a : A Γ p),
                Hstar.Observation.Completion.Reflection.Sequent.Covers r
                  (Hstar.Observation.Completion.Reflection.Sequent.agreement d p)) →
              ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Sequent.Cell U}
                (a :
                  Hstar.Observation.Completion.Reflection.Proof
                    (Hstar.Observation.Completion.Reflection.Sequent.language d) h.fold A Γ p),
                r (Hstar.Observation.Completion.Reflection.Sequent.context d Γ) p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Sequent.Logic.translate
/--
info: 'Hstar.Observation.Completion.Reflection.Sequent.Logic.translate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Sequent.Logic.translate

/-! ## Hstar.Oracle.SetComparison -/

/--
info: @Hstar.Observation.Completion.Kernel.ComparableFamily.intersections : ∀ {p : Set ℕ → Prop},
  Hstar.Observation.Completion.Kernel.ComparableFamily p →
    ∀ {ι : Type u_1} [Nonempty ι] (s : ι → Set ℕ), (∀ (i : ι), p (s i)) → p (⋂ i, s i)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.ComparableFamily.intersections
/--
info: 'Hstar.Observation.Completion.Kernel.ComparableFamily.intersections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.ComparableFamily.intersections
/--
info: Hstar.Observation.Completion.Kernel.comparable_iff : ∀ (p : Set ℕ → Prop),
  Hstar.Observation.Completion.Kernel.ComparableFamily p ↔ Hstar.Observation.Completion.Kernel.Presented p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.comparable_iff
/--
info: 'Hstar.Observation.Completion.Kernel.comparable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.comparable_iff
/--
info: Hstar.Observation.Completion.Kernel.comparable_iff_raw : ∀ (p : Set ℕ → Prop),
  Hstar.Observation.Completion.Kernel.ComparableFamily p ↔
    ∃ f g, ∀ (x : Hstar.Observation.Completion), p (Hstar.Observation.Completion.Kernel.extent x) ↔ f.app x ≤ g.app x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.comparable_iff_raw
/--
info: 'Hstar.Observation.Completion.Kernel.comparable_iff_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.comparable_iff_raw
/--
info: @Hstar.Observation.Completion.Kernel.comparison_iff_tests : ∀ {α : Type u_1} (name : α → Hstar.Observation.Completion)
  (p : α → Prop),
  (∃ f g, ∀ (s : α), p s ↔ f.app (name s) ≤ g.app (name s)) ↔
    ∃ a b,
      ∀ (s : α),
        p s ↔
          ∀ (i : ℕ),
            (a i).app (name s) = Hstar.Observation.Completion.embed ⊥ →
              (b i).app (name s) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.comparison_iff_tests
/--
info: 'Hstar.Observation.Completion.Kernel.comparison_iff_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.comparison_iff_tests
/--
info: Hstar.Observation.Completion.Kernel.no_comparable_or : ¬Hstar.Observation.Completion.Kernel.ComparableFamily fun s =>
    0 ∈ s ∨ 1 ∈ s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.no_comparable_or
/--
info: 'Hstar.Observation.Completion.Kernel.no_comparable_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.no_comparable_or

/-! ## Hstar.Oracle.SetElements -/

/--
info: @Hstar.Observation.Completion.Insertion.elements_add : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : A.Nodes),
  Hstar.Observation.Completion.Insertion.elements
      (Hstar.Observation.Completion.Insertion.obj (Hstar.Observation.Completion.Insertion.add x y)) =
    Hstar.Observation.Completion.Generation.box.app
        ((Hstar.Observation.Completion.Insertion.sets A).point (Hstar.Observation.Completion.Insertion.obj x)) ⊔
      Hstar.Observation.Completion.Insertion.elements (Hstar.Observation.Completion.Insertion.obj y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.elements_add
/--
info: 'Hstar.Observation.Completion.Insertion.elements_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.elements_add
/--
info: @Hstar.Observation.Completion.Insertion.elements_order : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : Hstar.Observation.Completion.Insertion.Universe A),
  Hstar.Observation.Completion.Insertion.elements x ≤ Hstar.Observation.Completion.Insertion.elements y ↔
    Hstar.Observation.Completion.Insertion.members x ⊆ Hstar.Observation.Completion.Insertion.members y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.elements_order
/--
info: 'Hstar.Observation.Completion.Insertion.elements_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.elements_order
/--
info: @Hstar.Observation.Completion.Insertion.union_iff : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : Hstar.Observation.Completion.Insertion.Universe A),
  Hstar.Observation.Completion.Insertion.elements y =
      (Hstar.Observation.Completion.Insertion.elements x).comp
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
          (Hstar.Observation.Completion.Insertion.out A)) ↔
    Hstar.Observation.Completion.Insertion.members y =
      ⋃ z ∈ Hstar.Observation.Completion.Insertion.members x, Hstar.Observation.Completion.Insertion.members z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.union_iff
/--
info: 'Hstar.Observation.Completion.Insertion.union_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.union_iff

/-! ## Hstar.Oracle.SetPower -/

/--
info: @Hstar.Observation.Completion.Insertion.no_inverse : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α),
  ¬∃ f,
      ∀ (x : Hstar.Observation.Completion.Insertion.Universe A),
        f.app (Hstar.Observation.Completion.Insertion.elements x) =
          (Hstar.Observation.Completion.Insertion.sets A).point x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.no_inverse
/--
info: 'Hstar.Observation.Completion.Insertion.no_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.no_inverse
/--
info: @Hstar.Observation.Completion.Insertion.subsets_at : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : Hstar.Observation.Completion.Insertion.Universe A),
  Hstar.Observation.Completion.Insertion.members y =
      {z | Hstar.Observation.Completion.Insertion.members z ⊆ Hstar.Observation.Completion.Insertion.members x} →
    (Hstar.Observation.Completion.Insertion.subsets A).app ((Hstar.Observation.Completion.Insertion.sets A).point x) =
      Hstar.Observation.Completion.Insertion.elements y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.subsets_at
/--
info: 'Hstar.Observation.Completion.Insertion.subsets_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.subsets_at
/--
info: @Hstar.Observation.Completion.Insertion.value_out : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.outTerm d) =
      Hstar.Observation.Completion.Insertion.out A
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_out
/--
info: 'Hstar.Observation.Completion.Insertion.value_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_out
/--
info: @Hstar.Observation.Completion.Insertion.value_subsets : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.subsetsTerm d) =
      Hstar.Observation.Completion.Insertion.subsets A
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_subsets
/--
info: 'Hstar.Observation.Completion.Insertion.value_subsets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_subsets

/-! ## Hstar.Oracle.SetPowerObject -/

/--
info: @Hstar.Observation.Completion.Insertion.powerObject_at : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : Hstar.Observation.Completion.Insertion.Universe A),
  Hstar.Observation.Completion.Insertion.members y =
      {z | Hstar.Observation.Completion.Insertion.members z ⊆ Hstar.Observation.Completion.Insertion.members x} →
    (Hstar.Observation.Completion.Insertion.powerObject A).app
        ((Hstar.Observation.Completion.Insertion.sets A).point x) =
      (Hstar.Observation.Completion.Insertion.sets A).point y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.powerObject_at
/--
info: 'Hstar.Observation.Completion.Insertion.powerObject_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.powerObject_at
/--
info: @Hstar.Observation.Completion.Insertion.value_power : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {d : Hstar.Observation.Completion.DataTerms},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.powerTerm d) =
      Hstar.Observation.Completion.Insertion.powerObject A
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_power
/--
info: 'Hstar.Observation.Completion.Insertion.value_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_power

/-! ## Hstar.Oracle.SetRecursion -/

/--
info: @Hstar.Observation.Completion.Insertion.member_rows : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x : Hstar.Observation.Completion.Insertion.Universe A) (p : Hstar.Observation.Completion),
  (((Hstar.Observation.Completion.Insertion.sets A).rows Hstar.Observation.Completion.Insertion.member).app p).app
      ((Hstar.Observation.Completion.Insertion.sets A).point x) =
    (Hstar.Observation.Completion.Insertion.elements x).app p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.member_rows
/--
info: 'Hstar.Observation.Completion.Insertion.member_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.member_rows
/--
info: @Hstar.Observation.Completion.Insertion.member_signal : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x y : Hstar.Observation.Completion.Insertion.Universe A),
  Hstar.Observation.Completion.Insertion.Signals
    ((Hstar.Observation.Completion.Insertion.member.app ((Hstar.Observation.Completion.Insertion.sets A).point x)).app
      ((Hstar.Observation.Completion.Insertion.sets A).point y))
    (y ∈ Hstar.Observation.Completion.Insertion.members x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.member_signal
/--
info: 'Hstar.Observation.Completion.Insertion.member_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.member_signal
/--
info: @Hstar.Observation.Completion.Insertion.universe_seeded : ∀ {d : Hstar.Observation.Completion},
  d.DataEnum →
    ∀ (f : Hstar.Observation.Completion),
      (Hstar.Observation.Completion.DataEnum.body (Hstar.Observation.Completion.Insertion.universeEnum d)
          Hstar.Observation.Completion.Insertion.member f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.universe_seeded
/--
info: 'Hstar.Observation.Completion.Insertion.universe_seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.universe_seeded
/--
info: Hstar.Observation.Completion.Insertion.value_member : Hstar.Observation.Completion.DataTerms.value
    Hstar.Observation.Completion.Insertion.setMemberTerm =
  Hstar.Observation.Completion.Insertion.member
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_member
/--
info: 'Hstar.Observation.Completion.Insertion.value_member' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_member

/-! ## Hstar.Oracle.SetStages -/

/--
info: @Hstar.Observation.Completion.Insertion.stage_covers : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) (x : Hstar.Observation.Completion.Insertion.Universe A),
  ∃ n, x ∈ Hstar.Observation.Completion.Insertion.members (Hstar.Observation.Completion.Insertion.stage A i n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_covers
/--
info: 'Hstar.Observation.Completion.Insertion.stage_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_covers
/--
info: @Hstar.Observation.Completion.Insertion.stage_strict : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α),
  StrictMono fun n =>
    Hstar.Observation.Completion.Insertion.members (Hstar.Observation.Completion.Insertion.stage A i n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_strict
/--
info: 'Hstar.Observation.Completion.Insertion.stage_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_strict
/--
info: @Hstar.Observation.Completion.Insertion.stages_enum : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α),
  (Hstar.Observation.Completion.Generation.orbit (Hstar.Observation.Completion.Insertion.start A i)
          (Hstar.Observation.Completion.Insertion.powerObject A)).comp
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
        (Hstar.Observation.Completion.Insertion.out A)) =
    (Hstar.Observation.Completion.Insertion.sets A).enum
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stages_enum
/--
info: 'Hstar.Observation.Completion.Insertion.stages_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stages_enum
/--
info: @Hstar.Observation.Completion.Insertion.value_stages : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) {d : Hstar.Observation.Completion.DataTerms} {z : Hstar.Term},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value z = A.point i →
      Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.stagesTerm d z) =
        (Hstar.Observation.Completion.Insertion.sets A).enum
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_stages
/--
info: 'Hstar.Observation.Completion.Insertion.value_stages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_stages

/-! ## Hstar.Oracle.SetSubsets -/

/--
info: @Hstar.Observation.Completion.Insertion.parts_signal : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  (x : A.Nodes) (p : Hstar.Observation.Completion) (P : Set (Hstar.Observation.Completion.Insertion.Universe A) → Prop),
  (∀ (z : A.Nodes),
      Hstar.Observation.Completion.Insertion.Signals (p.app ↑z)
        (P (Hstar.Observation.Completion.Insertion.members (Hstar.Observation.Completion.Insertion.obj z)))) →
    Hstar.Observation.Completion.Insertion.Signals ((Hstar.Observation.Completion.Insertion.parts.app p).app ↑x)
      (∀ t ⊆ Hstar.Observation.Completion.Insertion.members (Hstar.Observation.Completion.Insertion.obj x), P t)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.parts_signal
/--
info: 'Hstar.Observation.Completion.Insertion.parts_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.parts_signal

/-! ## Hstar.Oracle.ShallowAlgebra -/

/--
info: @Hstar.Observation.Completion.Shallow.Basis.Compressed.ofClosed : ∀ {U : Type}
  {b : Hstar.Observation.Completion.Shallow.Basis U} {V : U → Prop},
  b.Closed V → b.PairOrder V → b.WellFormedInv V → b.Compressed V
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.Compressed.ofClosed
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.Compressed.ofClosed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.Compressed.ofClosed
/--
info: Hstar.Observation.Completion.Shallow.Compressed.checked : Hstar.Observation.Completion.Shallow.Basis.concrete.Compressed
  Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Compressed.checked
/--
info: 'Hstar.Observation.Completion.Shallow.Compressed.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Compressed.checked
/--
info: Hstar.Observation.Completion.Shallow.ackFix_opP_valid : Hstar.Observation.Completion.Shallow.AckOpP
  Hstar.Observation.Completion.Shallow.Basis.concrete Hstar.Observation.Completion.Shallow.Basis.Valid
  Hstar.Observation.Completion.ackFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_opP_valid
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_opP_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_opP_valid
/--
info: Hstar.Observation.Completion.Shallow.ackFix_row_guard_p : ∀ (m : ℕ),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.DiscreteTestable.nat.test).comp
        (Hstar.Observation.Completion.Shallow.ackRow m)) =
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_row_guard_p
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_row_guard_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_row_guard_p
/--
info: Hstar.Observation.Completion.Shallow.ackFix_total_from_compressed : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_total_from_compressed
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_total_from_compressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_total_from_compressed
/--
info: @Hstar.Observation.Completion.Shallow.ack_row_export_p : ∀ {U : Type} {b : Hstar.Observation.Completion.Shallow.Basis U}
  {V : U → Prop},
  b.Compressed V →
    ∀ {ack m : U},
      Hstar.Observation.Completion.Shallow.AckOpP b V ack →
        V (b.isNumP (b.ap none (b.k none) m)) →
          have row := b.dot none ack (b.push (b.ap none (b.k none) m) (b.i none));
          b.le none (b.ap none (b.natGuard none) (b.ap none (b.k none) (b.i none)))
              (b.ap none (b.natGuard none) (b.dot none (b.natTest none) row)) ∧
            b.le none (b.ap none (b.natGuard none) (b.dot none (b.natTest none) row))
              (b.ap none (b.natGuard none) (b.ap none (b.k none) (b.i none)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ack_row_export_p
/--
info: 'Hstar.Observation.Completion.Shallow.ack_row_export_p' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ack_row_export_p
/--
info: @Hstar.Observation.Completion.Shallow.ack_total_p : ∀ {U : Type} {b : Hstar.Observation.Completion.Shallow.Basis U}
  {V : U → Prop},
  b.Compressed V →
    ∀ {ack : U},
      Hstar.Observation.Completion.Shallow.AckOpP b V ack →
        V (b.allNP (b.allNP (b.isNumP (Hstar.Observation.Completion.Shallow.ackApp b ack b.v1 b.v0))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ack_total_p
/--
info: 'Hstar.Observation.Completion.Shallow.ack_total_p' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ack_total_p
/--
info: Hstar.Observation.Completion.Shallow.pair_le_iff : ∀ (a b c d : Hstar.Observation.Completion),
  a.pair c ≤ b.pair d ↔ a ≤ b ∧ c ≤ d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.pair_le_iff
/--
info: 'Hstar.Observation.Completion.Shallow.pair_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.pair_le_iff
/--
info: Hstar.Observation.Completion.Shallow.valid_atom_push : ∀ (a b c d : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Shallow.Basis.Valid
      (Hstar.Observation.Completion.Shallow.Basis.concrete.atom
        (Hstar.Observation.Completion.Shallow.Basis.concrete.push a c)
        (Hstar.Observation.Completion.Shallow.Basis.concrete.push b d)) ↔
    a ≤ b ∧ c ≤ d
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.valid_atom_push
/--
info: 'Hstar.Observation.Completion.Shallow.valid_atom_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.valid_atom_push
/--
info: Hstar.Observation.Completion.Shallow.valid_eqP_iff : ∀ (a c : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Shallow.Basis.Valid (Hstar.Observation.Completion.Shallow.Basis.concrete.eqP a c) ↔ a = c
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.valid_eqP_iff
/--
info: 'Hstar.Observation.Completion.Shallow.valid_eqP_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.valid_eqP_iff
/--
info: Hstar.Observation.Completion.Shallow.valid_mem_and : ∀ (a x c y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Shallow.Basis.Valid (Hstar.Observation.Completion.Shallow.Basis.concrete.mem a x) ∧
      Hstar.Observation.Completion.Shallow.Basis.Valid (Hstar.Observation.Completion.Shallow.Basis.concrete.mem c y) ↔
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app x).app a ⊔
        ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app y).app c ≤
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.valid_mem_and
/--
info: 'Hstar.Observation.Completion.Shallow.valid_mem_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.valid_mem_and
/--
info: Hstar.Observation.Completion.Shallow.valid_mem_imp : ∀ (a x c y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Shallow.Basis.Valid
      (Hstar.Observation.Completion.Shallow.Basis.concrete.imp
        (Hstar.Observation.Completion.Shallow.Basis.concrete.mem a x)
        (Hstar.Observation.Completion.Shallow.Basis.concrete.mem c y)) ↔
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app y).app c ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app x).app a)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.valid_mem_imp
/--
info: 'Hstar.Observation.Completion.Shallow.valid_mem_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.valid_mem_imp
/--
info: Hstar.Observation.Completion.Shallow.valid_mem_imp2 : ∀ (a x b y c z : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Shallow.Basis.Valid
      (Hstar.Observation.Completion.Shallow.Basis.concrete.imp
        (Hstar.Observation.Completion.Shallow.Basis.concrete.mem a x)
        (Hstar.Observation.Completion.Shallow.Basis.concrete.imp
          (Hstar.Observation.Completion.Shallow.Basis.concrete.mem b y)
          (Hstar.Observation.Completion.Shallow.Basis.concrete.mem c z))) ↔
    ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app z).app c ≤
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.div).comp
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app x).app a ⊔
          ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.s)).app y).app b)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.valid_mem_imp2
/--
info: 'Hstar.Observation.Completion.Shallow.valid_mem_imp2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.valid_mem_imp2

/-! ## Hstar.Oracle.ShallowArithmetic -/

/--
info: Hstar.Power.shallow_export_add_zero : (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
    (Hstar.Observation.Completion.Shallow.prog Hstar.Observation.Completion.Shallow.Basis.concrete
      ((Hstar.Power.Expr.var Hstar.Power.Var.here).add Hstar.Power.Expr.zero)) =
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
    (Hstar.Observation.Completion.Shallow.prog Hstar.Observation.Completion.Shallow.Basis.concrete
      (Hstar.Power.Expr.var Hstar.Power.Var.here))
-/
#guard_msgs in
#check @Hstar.Power.shallow_export_add_zero
/--
info: 'Hstar.Power.shallow_export_add_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.shallow_export_add_zero
/--
info: @Hstar.Power.shallow_export_eq : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop},
  b.Closed V →
    ∀ {a c : Hstar.Power.Term [Hstar.Power.Base.num] Hstar.Power.Base.num}
      (d :
        Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Expr.all Hstar.Power.Base.num (Hstar.Power.Expr.eq a c))),
      b.le (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog b a))
          (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog b c)) ∧
        b.le (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog b c))
          (b.ap b.natGuard (Hstar.Observation.Completion.Shallow.prog b a))
-/
#guard_msgs in
#check @Hstar.Power.shallow_export_eq
/--
info: 'Hstar.Power.shallow_export_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.shallow_export_eq
/--
info: @Hstar.Power.shallow_export_eq_completion : ∀ {a c : Hstar.Power.Term [Hstar.Power.Base.num] Hstar.Power.Base.num}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full (Hstar.Power.Expr.all Hstar.Power.Base.num (Hstar.Power.Expr.eq a c))),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      (Hstar.Observation.Completion.Shallow.prog Hstar.Observation.Completion.Shallow.Basis.concrete a) =
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      (Hstar.Observation.Completion.Shallow.prog Hstar.Observation.Completion.Shallow.Basis.concrete c)
-/
#guard_msgs in
#check @Hstar.Power.shallow_export_eq_completion
/--
info: 'Hstar.Power.shallow_export_eq_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.shallow_export_eq_completion
/--
info: Hstar.Power.shallow_sound : ∀ (q : Hstar.Power.Pred []),
  Hstar.Observation.Completion.Shallow.Basis.Valid
      (Hstar.Observation.Completion.Shallow.transPred Hstar.Observation.Completion.Shallow.Basis.concrete q) →
    Hstar.Power.Holds (fun {s} v => nomatch v) q
-/
#guard_msgs in
#check @Hstar.Power.shallow_sound
/--
info: 'Hstar.Power.shallow_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.shallow_sound
/--
info: @Hstar.Power.shallow_translation : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop},
  b.Closed V →
    ∀ {q : Hstar.Power.Pred []} (d : Hstar.Power.Deriv Hstar.Power.Scope.full q),
      V (Hstar.Observation.Completion.Shallow.transPred b q)
-/
#guard_msgs in
#check @Hstar.Power.shallow_translation
/--
info: 'Hstar.Power.shallow_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Power.shallow_translation

/-! ## Hstar.Oracle.ShallowCanaries -/

/--
info: Hstar.Observation.Completion.Shallow.ackFix_op_valid : Hstar.Observation.Completion.Shallow.AckOp
  Hstar.Observation.Completion.Shallow.Basis.concrete Hstar.Observation.Completion.Shallow.Basis.Valid
  Hstar.Observation.Completion.ackFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_op_valid
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_op_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_op_valid
/--
info: Hstar.Observation.Completion.Shallow.ackFix_row_guard : ∀ (m : ℕ),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      ((Hstar.Observation.Completion.embed Hstar.Observation.Completion.DiscreteTestable.nat.test).comp
        (Hstar.Observation.Completion.Shallow.ackRow m)) =
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_row_guard
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_row_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_row_guard
/--
info: Hstar.Observation.Completion.Shallow.ackFix_search_terminates : ∀ (m : ℕ),
  (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      (Hstar.Observation.Completion.Shallow.natRangeCheck (Hstar.Observation.Completion.Shallow.ackRow m)
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))) =
    (Hstar.Observation.Completion.embed Hstar.Observation.Completion.natGuard).app
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_search_terminates
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_search_terminates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_search_terminates
/--
info: Hstar.Observation.Completion.Shallow.ackFix_total_from_shallow : ∀ (m n : ℕ),
  ∃ k,
    Hstar.Observation.Completion.ackFix.app
        (Hstar.Observation.Completion.embed
          (Hstar.Algebra.pair (Hstar.PartrecCompiler.num m) (Hstar.PartrecCompiler.num n))) =
      Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ackFix_total_from_shallow
/--
info: 'Hstar.Observation.Completion.Shallow.ackFix_total_from_shallow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ackFix_total_from_shallow
/--
info: @Hstar.Observation.Completion.Shallow.ack_row_export : ∀ {U : Type} {b : Hstar.Observation.Completion.Shallow.Basis U}
  {V : U → Prop},
  b.Closed V →
    ∀ {ack m : U},
      Hstar.Observation.Completion.Shallow.AckOp b V ack →
        V (b.isNum (b.ap none (b.k none) m)) →
          have row := b.dot none ack (b.push (b.ap none (b.k none) m) (b.i none));
          b.le none (b.ap none (b.natGuard none) (b.ap none (b.k none) (b.i none)))
              (b.ap none (b.natGuard none) (b.dot none (b.natTest none) row)) ∧
            b.le none (b.ap none (b.natGuard none) (b.dot none (b.natTest none) row))
              (b.ap none (b.natGuard none) (b.ap none (b.k none) (b.i none)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ack_row_export
/--
info: 'Hstar.Observation.Completion.Shallow.ack_row_export' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ack_row_export
/--
info: @Hstar.Observation.Completion.Shallow.ack_total : ∀ {U : Type} {b : Hstar.Observation.Completion.Shallow.Basis U}
  {V : U → Prop},
  b.Closed V →
    ∀ {ack : U},
      Hstar.Observation.Completion.Shallow.AckOp b V ack →
        V (b.allN (b.allN (b.isNum (Hstar.Observation.Completion.Shallow.ackApp b ack b.v1 b.v0))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.ack_total
/--
info: 'Hstar.Observation.Completion.Shallow.ack_total' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.ack_total
/--
info: @Hstar.Observation.Completion.Shallow.formula_induct_ctx : ∀ {U : Type}
  {b : Hstar.Observation.Completion.Shallow.Basis U} {V : U → Prop},
  b.Closed V →
    ∀ {g φ : U},
      b.Form V g →
        b.Form V φ →
          V (b.imp g (b.dot none φ (b.plug b.zeroT))) →
            V (b.imp g (b.allN (b.imp φ (b.dot none φ (b.push (b.succT b.hd) b.tl))))) → V (b.imp g (b.allN φ))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.formula_induct_ctx
/--
info: 'Hstar.Observation.Completion.Shallow.formula_induct_ctx' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.formula_induct_ctx
/--
info: @Hstar.Observation.Completion.Shallow.search_export : ∀ {U : Type} {b : Hstar.Observation.Completion.Shallow.Basis U}
  {V : U → Prop},
  b.Closed V →
    ∀ {eqC f g searchProg : U},
      V (b.allN (b.eq (b.bin eqC b.v0 b.v0) (b.ap none (b.k none) (b.i none)))) →
        V (b.allN (b.allN (b.atom (b.bin eqC (b.dot none f b.v1) (b.dot none g b.v0)) (b.dot none searchProg b.v1)))) →
          V (b.allN (b.isNum (b.dot none f b.v0))) →
            V (b.allN (b.neg (b.allN (b.neg (b.eq (b.dot none f b.v1) (b.dot none g b.v0)))))) →
              b.le none (b.ap none (b.natGuard none) (b.ap none (b.k none) (b.i none)))
                (b.ap none (b.natGuard none) searchProg)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.search_export
/--
info: 'Hstar.Observation.Completion.Shallow.search_export' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.search_export

/-! ## Hstar.Oracle.ShallowLogic -/

/--
info: @Hstar.Observation.Completion.Shallow.Basis.Closed.set_export : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop},
  b.Closed V →
    ∀ (L p q : U), V (b.all (b.atom (b.dot p (b.dot L b.hd)) (b.dot q (b.dot L b.hd)))) → b.le (b.dot p L) (b.dot q L)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.Closed.set_export
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.Closed.set_export' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.Closed.set_export
/--
info: @Hstar.Observation.Completion.Shallow.Basis.Closed.set_import : ∀ {U : Type} {domain : Option U}
  {b : Hstar.Observation.Completion.Shallow.Basis U domain} {V : U → Prop},
  b.Closed V →
    ∀ (L p q : U), b.le (b.dot p L) (b.dot q L) → V (b.all (b.atom (b.dot p (b.dot L b.hd)) (b.dot q (b.dot L b.hd))))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.Closed.set_import
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.Closed.set_import' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.Closed.set_import
/--
info: @Hstar.Observation.Completion.Shallow.Basis.Decodes.unique : ∀ {v : Hstar.Observation.Completion} {P Q : Prop},
  Hstar.Observation.Completion.Shallow.Basis.Decodes v P →
    Hstar.Observation.Completion.Shallow.Basis.Decodes v Q → P = Q
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.Decodes.unique
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.Decodes.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.Decodes.unique
/--
info: Hstar.Observation.Completion.Shallow.Basis.checked : Hstar.Observation.Completion.Shallow.Basis.concrete.Closed
  Hstar.Observation.Completion.Shallow.Basis.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Shallow.Basis.checked
/--
info: 'Hstar.Observation.Completion.Shallow.Basis.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Shallow.Basis.checked

/-! ## Hstar.Oracle.Sharp -/

/--
info: @Hstar.Observation.Completion.Reach.rank_cutoff : ∀ {r : ℕ → ℕ → Prop} {root : ℕ → ℕ},
  PrimrecRel r →
    Primrec root →
      (∀ (n : ℕ), n ∈ Hstar.QLess.Trees.tableIndex ↔ Acc r (root n)) →
        ∀ {o : Ordinal.{0}}, (∀ (n : ℕ) (h : Acc r (root n)), h.rank < o) → Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.rank_cutoff
/--
info: 'Hstar.Observation.Completion.Reach.rank_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.rank_cutoff
/--
info: Hstar.Observation.Completion.Reach.sharp : ∃ e,
  ∀ (o : Ordinal.{0}),
    Hstar.Observation.Completion.Reach.stage e o =
        Hstar.Observation.Completion.wellFoundedPart (Hstar.Observation.Completion.Reach.transition e) ↔
      Hstar.QLess.cutoff ≤ o
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.sharp
/--
info: 'Hstar.Observation.Completion.Reach.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.sharp

/-! ## Hstar.Oracle.SignedFolds -/

/--
info: @Hstar.Observation.Completion.Principal.Acts.fold_dual : ∀ {k s : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Principal.Acts k s →
    Hstar.Observation.Completion.Principal.Dual (Hstar.Observation.Completion.Principal.foldTest k)
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).comp s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.Acts.fold_dual
/--
info: 'Hstar.Observation.Completion.Principal.Acts.fold_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.Acts.fold_dual
/--
info: @Hstar.Observation.Completion.Principal.Acts.iter_dual : ∀ {k s : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Principal.Acts k s →
    Hstar.Observation.Completion.Principal.Dual (Hstar.Observation.Completion.Principal.iterTest k)
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).comp s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.Acts.iter_dual
/--
info: 'Hstar.Observation.Completion.Principal.Acts.iter_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.Acts.iter_dual
/--
info: @Hstar.Observation.Completion.Principal.dual_lists : ∀ {n a : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Principal.Dual n a →
    Hstar.Observation.Completion.Principal.Dual
      (Hstar.Observation.Completion.Principal.iterTest
        (Hstar.Observation.Completion.Principal.prefixArg n Hstar.Observation.Completion.Principal.endo))
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).comp
        (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.c)).app
              (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity))).app
          a))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Principal.dual_lists
/--
info: 'Hstar.Observation.Completion.Principal.dual_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Principal.dual_lists

/-! ## Hstar.Oracle.Sketch -/

/--
info: Hstar.Observation.Completion.sketch_apply : ∀ (o c : Hstar.Observation.Completion),
  o.sketch.app (c.pair (Hstar.Observation.Completion.embed ⊥)) = c.pair (o.app c)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.sketch_apply
/--
info: 'Hstar.Observation.Completion.sketch_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.sketch_apply
/--
info: Hstar.Observation.Completion.sketch_fixed : ∀ (o : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app o.sketch = o.sketch
-/
#guard_msgs in
#check @Hstar.Observation.Completion.sketch_fixed
/--
info: 'Hstar.Observation.Completion.sketch_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.sketch_fixed
/--
info: Hstar.Observation.Completion.sketch_intersection : ∀ (o u c : Hstar.Observation.Completion),
  o.app c ≤ u.app c →
    (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.intersection)).app o.sketch).app
            u.sketch).app
        (c.pair (Hstar.Observation.Completion.embed ⊥)) =
      c.pair (u.app c)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.sketch_intersection
/--
info: 'Hstar.Observation.Completion.sketch_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.sketch_intersection
/--
info: Hstar.Observation.Completion.sketch_le_iff : ∀ (o u : Hstar.Observation.Completion), o.sketch ≤ u.sketch ↔ o ≤ u
-/
#guard_msgs in
#check @Hstar.Observation.Completion.sketch_le_iff
/--
info: 'Hstar.Observation.Completion.sketch_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.sketch_le_iff
/--
info: Hstar.Observation.Completion.sketch_read : ∀ (o c : Hstar.Observation.Completion),
  (o.sketch.app (c.pair (Hstar.Observation.Completion.embed ⊥))).app
      (Hstar.Observation.Completion.embed Hstar.Observation.Behavior.falseSelector) =
    o.app c
-/
#guard_msgs in
#check @Hstar.Observation.Completion.sketch_read
/--
info: 'Hstar.Observation.Completion.sketch_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.sketch_read

/-! ## Hstar.Oracle.StageArithmetic -/

/--
info: @Hstar.Observation.Completion.Insertion.iterateData_at : ∀ {T : Hstar.Observation.Completion.DataPrograms ℕ}
  {s : Hstar.Observation.Completion},
  (∀ (n : ℕ), s.app (T.point n) = T.point (n + 1)) →
    ∀ (f g x : Hstar.Observation.Completion) (n : ℕ),
      ((Hstar.Observation.Completion.Shallow.Basis.concrete.foldWith
                  (Hstar.Observation.Completion.Insertion.iterateData T s) f g).app
              x).app
          (T.point n) =
        Nat.rec (f.app x) (fun x_1 a => (g.app a).app x) n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.iterateData_at
/--
info: 'Hstar.Observation.Completion.Insertion.iterateData_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.iterateData_at
/--
info: @Hstar.Observation.Completion.Insertion.stage_arithmetic : ∀ {α : Type}
  (A : Hstar.Observation.Completion.DataPrograms α) (i : α) (m n : ℕ),
  have T := Hstar.Observation.Completion.Insertion.stages A i;
  have s := Hstar.Observation.Completion.Insertion.powerObject A;
  ((Hstar.Observation.Completion.Insertion.plus T s).app (T.point m)).app (T.point n) = T.point (m + n) ∧
    ((Hstar.Observation.Completion.Insertion.times T s).app (T.point m)).app (T.point n) = T.point (m * n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_arithmetic
/--
info: 'Hstar.Observation.Completion.Insertion.stage_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_arithmetic
/--
info: @Hstar.Observation.Completion.Insertion.value_arithmetic : ∀ {T : Hstar.Observation.Completion.DataPrograms ℕ}
  {s : Hstar.Observation.Completion} {d : Hstar.Observation.Completion.DataTerms} {z u : Hstar.Term},
  d.Spells T →
    Hstar.Observation.Completion.DataTerms.value z = T.point 0 →
      Hstar.Observation.Completion.DataTerms.value u = s →
        Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.plusTerm d z u) =
            Hstar.Observation.Completion.Insertion.plus T s ∧
          Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.timesTerm d z u) =
            Hstar.Observation.Completion.Insertion.times T s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_arithmetic
/--
info: 'Hstar.Observation.Completion.Insertion.value_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_arithmetic

/-! ## Hstar.Oracle.StageData -/

/--
info: @Hstar.Observation.Completion.Insertion.spells_stages : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) {d : Hstar.Observation.Completion.DataTerms} {z : Hstar.Term},
  d.Spells A →
    Hstar.Observation.Completion.DataTerms.value z = A.point i →
      (Hstar.Observation.Completion.Insertion.stageTerms d z).Spells (Hstar.Observation.Completion.Insertion.stages A i)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.spells_stages
/--
info: 'Hstar.Observation.Completion.Insertion.spells_stages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.spells_stages
/--
info: @Hstar.Observation.Completion.Insertion.stage_body : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.DataEnum.body
      (Hstar.Observation.Completion.Generation.orbit (Hstar.Observation.Completion.Insertion.start A i)
        (Hstar.Observation.Completion.Insertion.powerObject A))
      Hstar.Observation.Completion.Insertion.member f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_body
/--
info: 'Hstar.Observation.Completion.Insertion.stage_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_body
/--
info: @Hstar.Observation.Completion.Insertion.stage_member : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) (m n : ℕ),
  Hstar.Observation.Completion.Insertion.stage A i m ∈
      Hstar.Observation.Completion.Insertion.members (Hstar.Observation.Completion.Insertion.stage A i n) ↔
    m < n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_member
/--
info: 'Hstar.Observation.Completion.Insertion.stage_member' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_member
/--
info: @Hstar.Observation.Completion.Insertion.stage_order : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) (m n : ℕ),
  Hstar.Observation.Completion.Insertion.Signals
    ((Hstar.Observation.Completion.Insertion.member.app
          ((Hstar.Observation.Completion.Insertion.stages A i).point n)).app
      ((Hstar.Observation.Completion.Insertion.stages A i).point m))
    (m < n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_order
/--
info: 'Hstar.Observation.Completion.Insertion.stage_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_order

/-! ## Hstar.Oracle.StageDecoder -/

/--
info: @Hstar.Observation.Completion.Insertion.no_global_split : ∀ {s k z : Hstar.Observation.Completion},
  s.app (Hstar.Observation.Completion.embed TOP) = Hstar.Observation.Completion.embed TOP →
    ¬Hstar.Observation.Completion.Shallow.Splits z s k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.no_global_split
/--
info: 'Hstar.Observation.Completion.Insertion.no_global_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.no_global_split
/--
info: @Hstar.Observation.Completion.Insertion.no_power_split : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α) (k : Hstar.Observation.Completion),
  ¬Hstar.Observation.Completion.Shallow.Splits (Hstar.Observation.Completion.Insertion.start A i)
      (Hstar.Observation.Completion.Insertion.powerObject A) k
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.no_power_split
/--
info: 'Hstar.Observation.Completion.Insertion.no_power_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.no_power_split
/--
info: @Hstar.Observation.Completion.Insertion.stage_decoder : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (i : α),
  have k :=
    Hstar.Observation.Completion.Insertion.decode (Hstar.Observation.Completion.Insertion.stages A i)
      (Hstar.Observation.Completion.Insertion.powerObject A);
  k.app (Hstar.Observation.Completion.Insertion.start A i) =
      Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k) ∧
    ∀ (n : ℕ),
      k.app
          ((Hstar.Observation.Completion.Insertion.powerObject A).app
            ((Hstar.Observation.Completion.Insertion.stages A i).point n)) =
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)).app
          ((Hstar.Observation.Completion.Insertion.stages A i).point n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.stage_decoder
/--
info: 'Hstar.Observation.Completion.Insertion.stage_decoder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.stage_decoder
/--
info: @Hstar.Observation.Completion.Insertion.value_decode : ∀ {T : Hstar.Observation.Completion.DataPrograms ℕ}
  {s : Hstar.Observation.Completion} {d : Hstar.Observation.Completion.DataTerms} {z u : Hstar.Term},
  d.Spells T →
    Hstar.Observation.Completion.DataTerms.value z = T.point 0 →
      Hstar.Observation.Completion.DataTerms.value u = s →
        Hstar.Observation.Completion.DataTerms.value (Hstar.Observation.Completion.Insertion.decodeTerm d z u) =
          Hstar.Observation.Completion.Insertion.decode T s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Insertion.value_decode
/--
info: 'Hstar.Observation.Completion.Insertion.value_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Insertion.value_decode

/-! ## Hstar.Oracle.StreamAnalytic -/

/--
info: @Hstar.Observation.Completion.StreamOrder.solvable_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  [inst : TopologicalSpace α] [DiscreteTopology α] {P : Set (ℕ → α)} [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.Solvable a P ↔ MeasureTheory.AnalyticSet P)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.solvable_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.solvable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.solvable_iff

/-! ## Hstar.Oracle.StreamComparison -/

/--
info: @Hstar.Observation.Completion.StreamOrder.all_live_of_isGδ : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  [inst : TopologicalSpace α] [DiscreteTopology α] {P : Set (ℕ → α)},
  Hstar.Observation.Completion.StreamOrder.Separated a →
    IsGδ P →
      ∃ f,
        ∀ (s : ℕ → α) (x : Hstar.Observation.Completion),
          Hstar.Observation.Completion.StreamOrder.Names a s x →
            (s ∈ P ↔
              Hstar.Observation.Completion.Kernel.project.app (Hstar.Observation.Completion.embed TOP) ≤
                Hstar.Observation.Completion.Kernel.project.app (f.app x))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.all_live_of_isGδ
/--
info: 'Hstar.Observation.Completion.StreamOrder.all_live_of_isGδ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.all_live_of_isGδ
/--
info: @Hstar.Observation.Completion.StreamOrder.expresses_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  [inst : TopologicalSpace α] [DiscreteTopology α] {P : Set (ℕ → α)},
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.Expresses a P ↔ IsGδ P)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.expresses_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.expresses_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.expresses_iff

/-! ## Hstar.Oracle.StreamMaps -/

/--
info: @Hstar.Observation.Completion.StreamOrder.lift_iff : ∀ {α β : Type} {a : α → Hstar.Observation.Completion}
  {b : β → Hstar.Observation.Completion} [inst : TopologicalSpace α] [DiscreteTopology α] [inst_2 : TopologicalSpace β]
  [DiscreteTopology β],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    Hstar.Observation.Completion.StreamOrder.Separated b →
      ∀ (F : (ℕ → α) → ℕ → β),
        (∃ p,
            ∀ (s : ℕ → α) (x : Hstar.Observation.Completion),
              Hstar.Observation.Completion.StreamOrder.Names a s x →
                Hstar.Observation.Completion.StreamOrder.Names b (F s) (p.app x)) ↔
          Continuous F
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.lift_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.lift_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.lift_iff

/-! ## Hstar.Oracle.StreamNames -/

/--
info: @Hstar.Observation.Completion.StreamOrder.names_table : ∀ {α : Type} (a : α → Hstar.Observation.Completion) (s : ℕ → α),
  Hstar.Observation.Completion.StreamOrder.Names a s (Hstar.Observation.Completion.StreamOrder.table a s)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.names_table
/--
info: 'Hstar.Observation.Completion.StreamOrder.names_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.names_table
/--
info: @Hstar.Observation.Completion.StreamOrder.open_live : ∀ {α : Type} (a : α → Hstar.Observation.Completion)
  [inst : TopologicalSpace α] [DiscreteTopology α] (f : Hstar.Observation.Completion),
  IsOpen {s | f.app (Hstar.Observation.Completion.StreamOrder.table a s) ≠ Hstar.Observation.Completion.embed ⊥}
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.open_live
/--
info: 'Hstar.Observation.Completion.StreamOrder.open_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.open_live
/--
info: @Hstar.Observation.Completion.StreamOrder.select_open : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  [inst : TopologicalSpace α] [DiscreteTopology α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    ∀ {U : Set (ℕ → α)},
      IsOpen U →
        ∃ p,
          ∀ (t : ℕ → α) (x : Hstar.Observation.Completion),
            Hstar.Observation.Completion.StreamOrder.Names a t x →
              (t ∈ U → p.app x = Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)) ∧
                (t ∉ U → p.app x = Hstar.Observation.Completion.embed ⊥)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.select_open
/--
info: 'Hstar.Observation.Completion.StreamOrder.select_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.select_open

/-! ## Hstar.Oracle.StreamReflection -/

/--
info: Hstar.Observation.Completion.StreamOrder.hasRoot_not_order : ¬∃ f g,
    ∀ (e : Hstar.Observation.Completion), ¬Hstar.Observation.Completion.Reflection.NoRoot e ↔ f.app e ≤ g.app e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.hasRoot_not_order
/--
info: 'Hstar.Observation.Completion.StreamOrder.hasRoot_not_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.hasRoot_not_order
/--
info: Hstar.Observation.Completion.StreamOrder.noRoot_not_order : ¬∃ f g,
    ∀ (e : Hstar.Observation.Completion), Hstar.Observation.Completion.Reflection.NoRoot e ↔ f.app e ≤ g.app e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.noRoot_not_order
/--
info: 'Hstar.Observation.Completion.StreamOrder.noRoot_not_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.noRoot_not_order
/--
info: @Hstar.Observation.Completion.StreamOrder.reflected_iff : ∀ {α : Type} [inst : TopologicalSpace α] [DiscreteTopology α]
  [PolishSpace α] {a : α → Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Separated a →
    ∀ (P : Set (ℕ → α)), Hstar.Observation.Completion.StreamOrder.Reflected a P ↔ MeasureTheory.AnalyticSet Pᶜ
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.reflected_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.reflected_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.reflected_iff

/-! ## Hstar.Oracle.StreamWitness -/

/--
info: Hstar.Observation.Completion.StreamOrder.check_iff : ∀ (y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.StreamOrder.checkLeft.app y = Hstar.Observation.Completion.StreamOrder.checkRight.app y ↔
    ∃ t,
      Hstar.Observation.Completion.StreamOrder.Names
        (fun i => Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) t y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.check_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.check_iff
/--
info: Hstar.Observation.Completion.StreamOrder.graph_iff : ∀ (p x y : Hstar.Observation.Completion),
  Hstar.Observation.Completion.StreamOrder.graphLeft.app (x.pair y) =
      (Hstar.Observation.Completion.StreamOrder.graphRight p).app (x.pair y) ↔
    (∀ (n : ℕ),
        x.app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n)) =
          (p.app y).app (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num n))) ∧
      ∃ t,
        Hstar.Observation.Completion.StreamOrder.Names
          (fun i => Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) t y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.graph_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.graph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.graph_iff
/--
info: @Hstar.Observation.Completion.StreamOrder.solvable_range : ∀ {α : Type} {a : α → Hstar.Observation.Completion},
  Hstar.Observation.Completion.StreamOrder.Separated a →
    ∀ [inst : TopologicalSpace α] [DiscreteTopology α] {F : (ℕ → ℕ) → ℕ → α},
      Continuous F → Hstar.Observation.Completion.StreamOrder.Solvable a (Set.range F)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.solvable_range
/--
info: 'Hstar.Observation.Completion.StreamOrder.solvable_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.solvable_range

/-! ## Hstar.Oracle.Streams -/

/--
info: Hstar.Observation.Completion.Streams.boxes_stream : Hstar.Observation.Completion.boxes
    (Set.range Hstar.Observation.Completion.Streams.stream) =
  Hstar.Observation.Completion.Streams.tables
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Streams.boxes_stream
/--
info: 'Hstar.Observation.Completion.Streams.boxes_stream' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Streams.boxes_stream
/--
info: Hstar.Observation.Completion.Streams.streamTerm_eq : Hstar.Observation.Completion.embed
    (Hstar.Algebra.denote Hstar.Observation.Completion.Streams.streamTerm) =
  Hstar.Observation.Completion.boxes (Set.range Hstar.Observation.Completion.Streams.stream)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Streams.streamTerm_eq
/--
info: 'Hstar.Observation.Completion.Streams.streamTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Streams.streamTerm_eq
/--
info: Hstar.Observation.Completion.Streams.stream_num : ∀ (a : ℕ → Bool) (i : ℕ),
  (Hstar.Observation.Completion.Streams.stream a).app
      (Hstar.Observation.Completion.embed (Hstar.PartrecCompiler.num i)) =
    Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Streams.bit (a i))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Streams.stream_num
/--
info: 'Hstar.Observation.Completion.Streams.stream_num' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Streams.stream_num
/--
info: Hstar.Observation.Completion.Streams.tables_eq_partial : Hstar.Observation.Completion.Streams.tables =
  ⨆ bs, Hstar.Observation.Completion.embed (Hstar.Observation.Completion.Streams.partialTable bs).box
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Streams.tables_eq_partial
/--
info: 'Hstar.Observation.Completion.Streams.tables_eq_partial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Streams.tables_eq_partial
/--
info: Hstar.Observation.Completion.Streams.tables_lt_total : Hstar.Observation.Completion.Streams.tables <
  Hstar.Observation.Completion.boxes Hstar.Observation.Completion.Streams.total
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Streams.tables_lt_total
/--
info: 'Hstar.Observation.Completion.Streams.tables_lt_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Streams.tables_lt_total

/-! ## Hstar.Oracle.Strength -/

/--
info: @Hstar.QLess.coanalytic_reduces_to_tableIndex : ∀ {P : ℕ → Prop},
  Hstar.EffectiveHierarchy.Coanalytic P → ∃ f, Primrec f ∧ ∀ (n : ℕ), f n ∈ Hstar.QLess.Trees.tableIndex ↔ P n
-/
#guard_msgs in
#check @Hstar.QLess.coanalytic_reduces_to_tableIndex
/--
info: 'Hstar.QLess.coanalytic_reduces_to_tableIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.coanalytic_reduces_to_tableIndex
/--
info: Hstar.QLess.computesPredicate_iff_hyperarithmetical : ∀ (P : ℕ → Prop),
  (∃ t, Hstar.QLess.ComputesPredicate t P) ↔ Hstar.EffectiveHierarchy.Hyperarithmetical P
-/
#guard_msgs in
#check @Hstar.QLess.computesPredicate_iff_hyperarithmetical
/--
info: 'Hstar.QLess.computesPredicate_iff_hyperarithmetical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.computesPredicate_iff_hyperarithmetical
/--
info: @Hstar.QLess.observation_coanalytic : ∀ {m : ℕ → Hstar.Term},
  (Primrec fun n => Hstar.PartrecCompiler.encodeTerm (m n)) →
    ∀ (args : List Hstar.Term),
      Hstar.EffectiveHierarchy.Coanalytic fun n =>
        List.map Hstar.Observation.Code.ofTerm args ∈ (Hstar.QLess.sem Hstar.QLess.qlessTable (m n)).carrier
-/
#guard_msgs in
#check @Hstar.QLess.observation_coanalytic
/--
info: 'Hstar.QLess.observation_coanalytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.observation_coanalytic
/--
info: Hstar.QLess.tableIndex_coanalytic : Hstar.EffectiveHierarchy.Coanalytic fun n => n ∈ Hstar.QLess.Trees.tableIndex
-/
#guard_msgs in
#check @Hstar.QLess.tableIndex_coanalytic
/--
info: 'Hstar.QLess.tableIndex_coanalytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.tableIndex_coanalytic

/-! ## Hstar.Oracle.Subtest -/

/--
info: Hstar.Subtesting.meaning_quotedNot : ∀ (v : Hstar.TestingLogic.Verdict),
  Hstar.Subtesting.meaning (Hstar.Subtesting.quotedNot (Hstar.Subtesting.quoted v.val)) =
    Hstar.Observation.Completion.embed
      (match v with
      | Hstar.TestingLogic.Verdict.fail => Hstar.Algebra.denote Hstar.Term.identity
      | Hstar.TestingLogic.Verdict.pass => ⊥
      | Hstar.TestingLogic.Verdict.error => TOP)
-/
#guard_msgs in
#check @Hstar.Subtesting.meaning_quotedNot
/--
info: 'Hstar.Subtesting.meaning_quotedNot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.meaning_quotedNot
/--
info: Hstar.Subtesting.quotedNot_spelling : ∀ (v : Hstar.TestingLogic.Verdict) (t : Hstar.Term)
  (ht : Hstar.Algebra.denote t = v.val),
  Hstar.Subtesting.meaning (Hstar.Subtesting.quotedNot (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))) =
    Hstar.Observation.Completion.embed
      (match v, ht with
      | Hstar.TestingLogic.Verdict.fail, ht => Hstar.Algebra.denote Hstar.Term.identity
      | Hstar.TestingLogic.Verdict.pass, ht => ⊥
      | Hstar.TestingLogic.Verdict.error, ht => TOP)
-/
#guard_msgs in
#check @Hstar.Subtesting.quotedNot_spelling
/--
info: 'Hstar.Subtesting.quotedNot_spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.quotedNot_spelling
/--
info: Hstar.Subtesting.subtestOperator_type : Hstar.Subtesting.meaning
    ((Hstar.Observation.OTerm.const
          (Hstar.TypeConstruction.arrow Hstar.Quoting.CODE
            (Hstar.TypeConstruction.arrow Hstar.Quoting.CODE Hstar.Observation.Behavior.rawSemi))).app
      Hstar.Subtesting.subtestOperator) =
  Hstar.Subtesting.meaning Hstar.Subtesting.subtestOperator
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOperator_type
/--
info: 'Hstar.Subtesting.subtestOperator_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOperator_type
/--
info: Hstar.Subtesting.subtestOracle_bot_left : ∀ (t : Hstar.Observation.Behavior),
  Hstar.Subtesting.meaning
      (Hstar.Subtesting.subtestOracle (Hstar.Observation.OTerm.const ⊥) (Hstar.Subtesting.quoted t)) =
    Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_bot_left
/--
info: 'Hstar.Subtesting.subtestOracle_bot_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_bot_left
/--
info: Hstar.Subtesting.subtestOracle_bot_right : ∀ (s : Hstar.Observation.Behavior),
  Hstar.Subtesting.meaning
      (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Observation.OTerm.const ⊥)) =
    Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_bot_right
/--
info: 'Hstar.Subtesting.subtestOracle_bot_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_bot_right
/--
info: @Hstar.Subtesting.subtestOracle_error_iff : ∀ {s t : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest s →
    Hstar.TestingLogic.IsTest t →
      (Hstar.Subtesting.meaning
            (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) =
          Hstar.Observation.Completion.embed TOP ↔
        Hstar.Subtesting.SubtestError s t)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_error_iff
/--
info: 'Hstar.Subtesting.subtestOracle_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_error_iff
/--
info: @Hstar.Subtesting.subtestOracle_error_left : ∀ {u : Hstar.Observation.OTerm} {x : Hstar.Observation.Behavior},
  Hstar.Subtesting.meaning u = Hstar.Observation.Completion.embed x →
    Hstar.Quoting.CODE.app x = TOP →
      ∀ (v : Hstar.Observation.OTerm),
        Hstar.Subtesting.meaning (Hstar.Subtesting.subtestOracle u v) = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_error_left
/--
info: 'Hstar.Subtesting.subtestOracle_error_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_error_left
/--
info: Hstar.Subtesting.subtestOracle_error_right : ∀ (u : Hstar.Observation.OTerm) {v : Hstar.Observation.OTerm}
  {x : Hstar.Observation.Behavior},
  Hstar.Subtesting.meaning v = Hstar.Observation.Completion.embed x →
    Hstar.Quoting.CODE.app x = TOP →
      Hstar.Subtesting.meaning (Hstar.Subtesting.subtestOracle u v) = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_error_right
/--
info: 'Hstar.Subtesting.subtestOracle_error_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_error_right
/--
info: @Hstar.Subtesting.subtestOracle_fail_iff : ∀ {s t : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest s →
    Hstar.TestingLogic.IsTest t →
      (Hstar.Subtesting.meaning
            (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) =
          Hstar.Observation.Completion.embed ⊥ ↔
        Hstar.Subtesting.SubtestFailure s t ∧ ¬Hstar.Subtesting.SubtestError s t)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_fail_iff
/--
info: 'Hstar.Subtesting.subtestOracle_fail_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_fail_iff
/--
info: Hstar.Subtesting.subtestOracle_left_antitone_counterexample : Hstar.TestingLogic.IsTest ⊥ ∧
  Hstar.TestingLogic.IsTest (Hstar.TestingLogic.constant (Hstar.Algebra.denote Hstar.Term.identity)) ∧
    Hstar.TestingLogic.IsTest TOP ∧
      Hstar.TestingLogic.Subtest ⊥ (Hstar.TestingLogic.constant (Hstar.Algebra.denote Hstar.Term.identity)) ∧
        ¬Hstar.Subtesting.meaning
              (Hstar.Subtesting.subtestOracle
                (Hstar.Subtesting.quoted (Hstar.TestingLogic.constant (Hstar.Algebra.denote Hstar.Term.identity)))
                (Hstar.Subtesting.quoted TOP)) ≤
            Hstar.Subtesting.meaning
              (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted ⊥) (Hstar.Subtesting.quoted TOP))
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_left_antitone_counterexample
/--
info: 'Hstar.Subtesting.subtestOracle_left_antitone_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_left_antitone_counterexample
/--
info: @Hstar.Subtesting.subtestOracle_left_antitone_of_le : ∀ {r s t : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest r →
    Hstar.TestingLogic.IsTest s →
      Hstar.TestingLogic.IsTest t →
        Hstar.TestingLogic.Subtest r s →
          Hstar.Subtesting.meaning
                (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) ≤
              Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) →
            Hstar.Subtesting.meaning
                (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) ≤
              Hstar.Subtesting.meaning
                (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted r) (Hstar.Subtesting.quoted t))
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_left_antitone_of_le
/--
info: 'Hstar.Subtesting.subtestOracle_left_antitone_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_left_antitone_of_le
/--
info: @Hstar.Subtesting.subtestOracle_pass_iff : ∀ {s t : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest s →
    Hstar.TestingLogic.IsTest t →
      (Hstar.Subtesting.meaning
            (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) =
          Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ↔
        Hstar.TestingLogic.Subtest s t)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_pass_iff
/--
info: 'Hstar.Subtesting.subtestOracle_pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_pass_iff
/--
info: @Hstar.Subtesting.subtestOracle_pass_trans : ∀ {r s t : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest r →
    Hstar.TestingLogic.IsTest s →
      Hstar.TestingLogic.IsTest t →
        Hstar.Subtesting.meaning
              (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted r) (Hstar.Subtesting.quoted s)) =
            Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) →
          Hstar.Subtesting.meaning
                (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) =
              Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) →
            Hstar.Subtesting.meaning
                (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted r) (Hstar.Subtesting.quoted t)) =
              Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_pass_trans
/--
info: 'Hstar.Subtesting.subtestOracle_pass_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_pass_trans
/--
info: @Hstar.Subtesting.subtestOracle_right_mono : ∀ {s t u : Hstar.Observation.Behavior},
  Hstar.TestingLogic.IsTest s →
    Hstar.TestingLogic.IsTest t →
      Hstar.TestingLogic.IsTest u →
        t ≤ u →
          Hstar.Subtesting.meaning
              (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted t)) ≤
            Hstar.Subtesting.meaning
              (Hstar.Subtesting.subtestOracle (Hstar.Subtesting.quoted s) (Hstar.Subtesting.quoted u))
-/
#guard_msgs in
#check @Hstar.Subtesting.subtestOracle_right_mono
/--
info: 'Hstar.Subtesting.subtestOracle_right_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtestOracle_right_mono
/--
info: @Hstar.Subtesting.subtest_partial : ∀ {a b : Hstar.Observation.OTerm} {u v : Set Hstar.Term}
  {s t : Hstar.Observation.Behavior},
  Hstar.Subtesting.meaning a = Hstar.Semiset.pack u →
    Hstar.Subtesting.meaning b = Hstar.Semiset.pack v →
      Hstar.Semiset.Represents u s →
        Hstar.Semiset.Represents v t →
          Hstar.TestingLogic.IsTest s →
            Hstar.TestingLogic.IsTest t →
              Hstar.Subtesting.meaning (Hstar.Semiset.binary Hstar.Subtesting.subtestOperator a b) =
                Hstar.Observation.Completion.embed
                  (if Hstar.Subtesting.SubtestError s t then TOP
                  else if Hstar.Subtesting.SubtestFailure s t then ⊥ else Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtest_partial
/--
info: 'Hstar.Subtesting.subtest_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtest_partial
/--
info: @Hstar.Subtesting.subtest_spelling : ∀ {a t : Hstar.Term},
  Hstar.TestingLogic.IsTest (Hstar.Algebra.denote a) →
    Hstar.TestingLogic.IsTest (Hstar.Algebra.denote t) →
      Hstar.Subtesting.meaning
          (Hstar.Subtesting.subtestOracle (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote a))
            (Hstar.Observation.OTerm.const (Hstar.PlotkinFlat.quote t))) =
        Hstar.Observation.Completion.embed
          (if Hstar.Subtesting.SubtestError (Hstar.Algebra.denote a) (Hstar.Algebra.denote t) then TOP
          else
            if Hstar.Subtesting.SubtestFailure (Hstar.Algebra.denote a) (Hstar.Algebra.denote t) then ⊥
            else Hstar.Algebra.denote Hstar.Term.identity)
-/
#guard_msgs in
#check @Hstar.Subtesting.subtest_spelling
/--
info: 'Hstar.Subtesting.subtest_spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Subtesting.subtest_spelling

/-! ## Hstar.Oracle.SumPrograms -/

/--
info: @Hstar.Observation.Completion.DataPrograms.Inside.sum : ∀ {α β : Type} {M : Hstar.Observation.Completion → Prop}
  {A : Hstar.Observation.Completion.DataPrograms α} {D : Hstar.Observation.Completion.DataPrograms β},
  A.Inside M → D.Inside M → Hstar.Observation.Completion.Reflection.ClosedPrograms M → (A.sum D).Inside M
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Inside.sum
/--
info: 'Hstar.Observation.Completion.DataPrograms.Inside.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Inside.sum
/--
info: @Hstar.Observation.Completion.DataPrograms.iterates_mem : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion} (h : Hstar.Observation.Completion.Shallow.Splits z s k),
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    M z → M s → M k → (Hstar.Observation.Completion.DataPrograms.iterates h).Inside M
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.iterates_mem
/--
info: 'Hstar.Observation.Completion.DataPrograms.iterates_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.iterates_mem

/-! ## Hstar.Oracle.SupportReflection -/

/--
info: @Hstar.Observation.Completion.Reflection.maximumCheck_at : ∀ {α : Type}
  (X : Hstar.Observation.Completion.DataPrograms α) (a b p : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Reflection.maximumCheck X.enum a b).Accepts p ↔
    Hstar.Observation.Completion.Reflection.MaxSupport X a b p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.maximumCheck_at
/--
info: 'Hstar.Observation.Completion.Reflection.maximumCheck_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.maximumCheck_at
/--
info: @Hstar.Observation.Completion.Reflection.reflected_maximum : ∀ {M : Hstar.Observation.Completion → Prop}
  {a b : Hstar.Observation.Completion} {α : Type} {X : Hstar.Observation.Completion.DataPrograms α},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    Hstar.Observation.Completion.Reflection.ReflectsAt M 1 →
      M X.enum →
        M a →
          M b →
            (∃ p, Hstar.Observation.Completion.Reflection.MaxSupport X a b p) →
              ∃ p, M p ∧ Hstar.Observation.Completion.Reflection.MaxSupport X a b p
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.reflected_maximum
/--
info: 'Hstar.Observation.Completion.Reflection.reflected_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.reflected_maximum
/--
info: @Hstar.Observation.Completion.Reflection.reflected_point : ∀ {M : Hstar.Observation.Completion → Prop}
  {a b x : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    Hstar.Observation.Completion.Reflection.ReflectsAt M 0 →
      M a →
        M b →
          M x →
            (∃ p, a.app p ≤ b.app p ∧ p.app x ≠ Hstar.Observation.Completion.embed ⊥) →
              ∃ p, M p ∧ a.app p ≤ b.app p ∧ p.app x ≠ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.reflected_point
/--
info: 'Hstar.Observation.Completion.Reflection.reflected_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.reflected_point

/-! ## Hstar.Oracle.TablePrograms -/

/--
info: @Hstar.Observation.Completion.Reflection.ClosedPrograms.test : ∀ {M : Hstar.Observation.Completion → Prop}
  {k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Reflection.ClosedPrograms M →
    M k → M (Hstar.Observation.Completion.Reflection.equalityTest k)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.ClosedPrograms.test
/--
info: 'Hstar.Observation.Completion.Reflection.ClosedPrograms.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.ClosedPrograms.test
/--
info: @Hstar.Observation.Completion.Reflection.equalityTest_zero : ∀ {z s k x y : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.Data z s x →
      Hstar.Observation.Completion.Reflection.Data z s y →
        (((Hstar.Observation.Completion.Reflection.equalityTest k).app x).app y = Hstar.Observation.Completion.embed ⊥ ↔
          x ≠ y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.equalityTest_zero
/--
info: 'Hstar.Observation.Completion.Reflection.equalityTest_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.equalityTest_zero

/-! ## Hstar.Oracle.TableRealization -/

/--
info: @Hstar.Observation.Completion.Reflection.ByTable.witness : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k e : Hstar.Observation.Completion} {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.TableComplements M z s →
              Hstar.Observation.Completion.Reflection.Fits z s Γ e →
                M e →
                  ∀
                    (d :
                      Hstar.Observation.Completion.Reflection.ByTable
                        (Hstar.Observation.Completion.Reflection.ranked z s k)
                        (Hstar.Observation.Completion.Shallow.Splits.fold k) Γ p),
                    ∃ q,
                      M q ∧
                        ∀ (x : Hstar.Observation.Completion),
                          Hstar.Observation.Completion.Reflection.Data z s x →
                            (q.app x = Hstar.Observation.Completion.embed ⊥ ↔ p.Accepts (x.pair e))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.ByTable.witness
/--
info: 'Hstar.Observation.Completion.Reflection.ByTable.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.ByTable.witness
/--
info: @Hstar.Observation.Completion.Reflection.Table.realize : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k e : Hstar.Observation.Completion} {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.TableComplements M z s →
              Hstar.Observation.Completion.Reflection.Fits z s Γ e →
                M e →
                  ∀ {n : ℕ} {v : Bool}
                    (d :
                      Hstar.Observation.Completion.Reflection.Table
                        (Hstar.Observation.Completion.Reflection.ranked z s k)
                        (Hstar.Observation.Completion.Shallow.Splits.fold k) Γ n p v),
                    ∃ q,
                      M q ∧
                        ∀ (t : Hstar.Observation.Completion),
                          Hstar.Observation.Completion.Reflection.Tuples z s n t →
                            (q.app t = Hstar.Observation.Completion.embed ⊥ ↔
                              Hstar.Observation.Completion.Reflection.Signed v
                                (p.Accepts ((Hstar.Observation.Completion.Reflection.splice n e).app t)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Table.realize
/--
info: 'Hstar.Observation.Completion.Reflection.Table.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Table.realize
/--
info: @Hstar.Observation.Completion.Reflection.arithmetic_sound : ∀ {z s k e : Hstar.Observation.Completion}
  {Γ : Hstar.Power.Ctx} {p : Hstar.Observation.Completion.Reflection.Query},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀
      (d :
        Hstar.Observation.Completion.Reflection.Proof (Hstar.Observation.Completion.Reflection.ranked z s k)
          (Hstar.Observation.Completion.Shallow.Splits.fold k)
          (Hstar.Observation.Completion.Reflection.ByTable (Hstar.Observation.Completion.Reflection.ranked z s k)
            (Hstar.Observation.Completion.Shallow.Splits.fold k))
          Γ p),
      Hstar.Observation.Completion.Reflection.Fits z s Γ e → p.Accepts e
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.arithmetic_sound
/--
info: 'Hstar.Observation.Completion.Reflection.arithmetic_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.arithmetic_sound

/-! ## Hstar.Oracle.Total -/

/--
info: Hstar.GuardedExport.Ty.completed_total_iff : ∀ (a : Hstar.GuardedExport.Ty) (X : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.embed a.testable.cast).app X = X ∧
      (Hstar.Observation.Completion.embed a.testable.test).app X =
        Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.identity) ↔
    ∃ v, X = Hstar.Observation.Completion.embed (a.encode v)
-/
#guard_msgs in
#check @Hstar.GuardedExport.Ty.completed_total_iff
/--
info: 'Hstar.GuardedExport.Ty.completed_total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.GuardedExport.Ty.completed_total_iff

/-! ## Hstar.Oracle.Transfer -/

/--
info: @Hstar.Observation.OTerm.embed_le_osem_iff : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (b : Hstar.Observation.Behavior) (u : Hstar.Observation.OTerm),
      Hstar.Observation.Completion.embed b ≤ Hstar.Observation.OTerm.osem X u ↔
        ∀ (c : Hstar.Observation.Code),
          Hstar.Observation.Completion.embed (b.app (Hstar.Observation.Behavior.ofCode c)) ≤
            Hstar.Observation.OTerm.osem X (u.app (Hstar.Observation.OTerm.const (Hstar.Observation.Behavior.ofCode c)))
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.embed_le_osem_iff
/--
info: 'Hstar.Observation.OTerm.embed_le_osem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.embed_le_osem_iff
/--
info: @Hstar.Observation.OTerm.embed_top_le_osem_of_app_bot : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {t : Hstar.Observation.OTerm},
      Hstar.Observation.Completion.embed TOP ≤
          Hstar.Observation.OTerm.osem X (t.app (Hstar.Observation.OTerm.const ⊥)) →
        Hstar.Observation.Completion.embed TOP ≤ Hstar.Observation.OTerm.osem X t
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.embed_top_le_osem_of_app_bot
/--
info: 'Hstar.Observation.OTerm.embed_top_le_osem_of_app_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.embed_top_le_osem_of_app_bot
/--
info: @Hstar.Observation.OTerm.osem_V_le : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {f x : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (f.app x) ≤ Hstar.Observation.OTerm.osem X x →
        Hstar.Observation.OTerm.osem X (((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.V).app f).app x) ≤
          Hstar.Observation.OTerm.osem X x
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_V_le
/--
info: 'Hstar.Observation.OTerm.osem_V_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_V_le
/--
info: @Hstar.Observation.OTerm.osem_Y_le : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {f x : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (f.app x) ≤ Hstar.Observation.OTerm.osem X x →
        Hstar.Observation.OTerm.osem X ((Hstar.Observation.OTerm.const Hstar.Observation.OTerm.Y).app f) ≤
          Hstar.Observation.OTerm.osem X x
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_Y_le
/--
info: 'Hstar.Observation.OTerm.osem_Y_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_Y_le
/--
info: @Hstar.Observation.OTerm.osem_le_embed_bot_of_app_top : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ {t : Hstar.Observation.OTerm},
      Hstar.Observation.OTerm.osem X (t.app (Hstar.Observation.OTerm.const TOP)) ≤
          Hstar.Observation.Completion.embed ⊥ →
        Hstar.Observation.OTerm.osem X t ≤ Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_le_embed_bot_of_app_top
/--
info: 'Hstar.Observation.OTerm.osem_le_embed_bot_of_app_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_le_embed_bot_of_app_top
/--
info: @Hstar.Observation.OTerm.osem_le_iff_app : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior} [Nonempty ι],
  Directed (fun x1 x2 => x1 ≤ x2) X →
    ∀ (t u : Hstar.Observation.OTerm),
      Hstar.Observation.OTerm.osem X t ≤ Hstar.Observation.OTerm.osem X u ↔
        ∀ (c : Hstar.Observation.Code),
          Hstar.Observation.OTerm.osem X (t.app (Hstar.Observation.OTerm.const (Hstar.Observation.Behavior.ofCode c))) ≤
            Hstar.Observation.OTerm.osem X (u.app (Hstar.Observation.OTerm.const (Hstar.Observation.Behavior.ofCode c)))
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_le_iff_app
/--
info: 'Hstar.Observation.OTerm.osem_le_iff_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_le_iff_app
/--
info: @Hstar.Observation.OTerm.osem_le_of_forall_interp : ∀ {ι : Sort u_1} {X : ι → Hstar.Observation.Behavior}
  {t u : Hstar.Observation.OTerm},
  (∀ (o : Hstar.Observation.Behavior), Hstar.Observation.OTerm.interp o t ≤ Hstar.Observation.OTerm.interp o u) →
    Hstar.Observation.OTerm.osem X t ≤ Hstar.Observation.OTerm.osem X u
-/
#guard_msgs in
#check @Hstar.Observation.OTerm.osem_le_of_forall_interp
/--
info: 'Hstar.Observation.OTerm.osem_le_of_forall_interp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.OTerm.osem_le_of_forall_interp
/--
info: Hstar.Observation.not_compact_top : ∃ X,
  Monotone X ∧
    (∀ (n : ℕ), X n ≠ TOP) ∧ ⨆ n, Hstar.Observation.Completion.embed (X n) = Hstar.Observation.Completion.embed TOP
-/
#guard_msgs in
#check @Hstar.Observation.not_compact_top
/--
info: 'Hstar.Observation.not_compact_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.not_compact_top

/-! ## Hstar.Oracle.TreeLaws -/

/--
info: @Hstar.QLess.TreeLaws.hard : ∀ {α : Type} {F : Set α →o Set α} {code : α → ℕ},
  Function.Injective code →
    (∀ (e : ℕ → Bool),
        Primrec e → ∃ q, Primrec (code ∘ q) ∧ Hstar.QLess.TreeLaws F q fun i n => e (Nat.pair n i) = true) →
      ∀ {P : ℕ → Prop},
        Hstar.EffectiveHierarchy.Coanalytic P → ∃ f, Primrec f ∧ ∀ (n : ℕ), f n ∈ code '' OrderHom.lfp F ↔ P n
-/
#guard_msgs in
#check @Hstar.QLess.TreeLaws.hard
/--
info: 'Hstar.QLess.TreeLaws.hard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.TreeLaws.hard
/--
info: @Hstar.QLess.TreeLaws.mem_iff : ∀ {α : Type} {F : Set α →o Set α} {q : ℕ → α} {child : ℕ → ℕ → Prop},
  Hstar.QLess.TreeLaws F q child → ∀ (n : ℕ), q n ∈ OrderHom.lfp F ↔ Acc child n
-/
#guard_msgs in
#check @Hstar.QLess.TreeLaws.mem_iff
/--
info: 'Hstar.QLess.TreeLaws.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.TreeLaws.mem_iff
/--
info: Hstar.QLess.TreeLaws.unfolding_insufficient : ∃ F,
  (∀ (n : ℕ), n ∈ OrderHom.lfp F ↔ ∀ (i : ℕ), i = n → i ∈ OrderHom.lfp F) ∧
    0 ∈ OrderHom.lfp F ∧ ¬Acc (fun i n => i = n) 0
-/
#guard_msgs in
#check @Hstar.QLess.TreeLaws.unfolding_insufficient
/--
info: 'Hstar.QLess.TreeLaws.unfolding_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.TreeLaws.unfolding_insufficient
/--
info: @Hstar.QLess.query_stage_iff : ∀ {edge : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild edge child →
    ∀ (o : Ordinal.{0}) (n : ℕ), Hstar.QLess.Trees.query edge n ∈ Hstar.QLess.stage o ↔ ∃ (h : Acc child n), h.rank < o
-/
#guard_msgs in
#check @Hstar.QLess.query_stage_iff
/--
info: 'Hstar.QLess.query_stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.query_stage_iff
/--
info: Hstar.QLess.treeLaws_uniform : ∀ (e : ℕ → Bool),
  Primrec e →
    ∃ q,
      Primrec (Hstar.QLess.pairIndex ∘ q) ∧ Hstar.QLess.TreeLaws Hstar.QLess.step q fun i n => e (Nat.pair n i) = true
-/
#guard_msgs in
#check @Hstar.QLess.treeLaws_uniform
/--
info: 'Hstar.QLess.treeLaws_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.treeLaws_uniform

/-! ## Hstar.Oracle.TreePrograms -/

/--
info: @Hstar.Observation.Completion.DataPrograms.Inside.trees : ∀ {α : Type} {M : Hstar.Observation.Completion → Prop}
  {D : Hstar.Observation.Completion.DataPrograms α},
  D.Inside M → Hstar.Observation.Completion.Reflection.ClosedPrograms M → D.trees.Inside M
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Inside.trees
/--
info: 'Hstar.Observation.Completion.DataPrograms.Inside.trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Inside.trees
/--
info: Hstar.Observation.Completion.DataPrograms.treeTest_both : ∀ (a u v x y : Hstar.Observation.Completion),
  ((Hstar.Observation.Completion.DataPrograms.treeTest a).app
          ((Hstar.Observation.Completion.Generation.Trees.fork.app u).app v)).app
      ((Hstar.Observation.Completion.Generation.Trees.fork.app x).app y) =
    (((Hstar.Observation.Completion.DataPrograms.treeTest a).app u).app x).app
      (((Hstar.Observation.Completion.DataPrograms.treeTest a).app v).app y)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.treeTest_both
/--
info: 'Hstar.Observation.Completion.DataPrograms.treeTest_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.treeTest_both
/--
info: @Hstar.Observation.Completion.DataPrograms.treeTest_diff : ∀ {α : Type}
  (A : Hstar.Observation.Completion.DataPrograms α) {t : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Generation.Trees.Tree (Set.range A.point) t →
    ∀ (u : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Generation.Trees.Tree (Set.range A.point) u →
        t ≠ u →
          ((Hstar.Observation.Completion.DataPrograms.treeTest A.test).app t).app u =
            Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.treeTest_diff
/--
info: 'Hstar.Observation.Completion.DataPrograms.treeTest_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.treeTest_diff

/-! ## Hstar.Oracle.TreeRules -/

/--
info: @Hstar.QLess.Trees.finite_verdict : ∀ {edge : Hstar.Observation.Behavior} {e : ℕ → Bool},
  (Hstar.QLess.Trees.ComputesChild edge fun i n => e (Nat.pair n i) = true) →
    ∀ (xs : List ℕ),
      (∀ i ∈ xs, ∀ (j : ℕ), e (Nat.pair i j) = true → j ∈ xs) →
        ∀ {n : ℕ},
          n ∈ xs →
            Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge n) =
              Hstar.QLess.verdict ((Hstar.QLess.Trees.survivors e xs.length xs).contains n = false)
-/
#guard_msgs in
#check @Hstar.QLess.Trees.finite_verdict
/--
info: 'Hstar.QLess.Trees.finite_verdict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.finite_verdict
/--
info: @Hstar.QLess.Trees.reduce : ∀ {edge : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild edge child →
    ∀ (n : ℕ) (ns : List ℕ),
      (∀ i ∈ ns, child i n) →
        (∀ (i : ℕ), child i n → i ∈ ns ∨ Hstar.QLess.Trees.query edge i ∈ Hstar.QLess.qlessTable) →
          Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge n) =
            Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.requests edge ns)
-/
#guard_msgs in
#check @Hstar.QLess.Trees.reduce
/--
info: 'Hstar.QLess.Trees.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.reduce
/--
info: @Hstar.QLess.Trees.reduce_step : ∀ {edge : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild edge child →
    ∀ (R : Hstar.QLess.Table) (n : ℕ) (ns : List ℕ),
      (∀ i ∈ ns, child i n) →
        (∀ (i : ℕ), child i n → i ∈ ns ∨ Hstar.QLess.Trees.query edge i ∈ R) →
          Hstar.QLess.meaning (Hstar.QLess.step R) (Hstar.QLess.Trees.request edge n) =
            Hstar.QLess.meaning R (Hstar.QLess.Trees.requests edge ns)
-/
#guard_msgs in
#check @Hstar.QLess.Trees.reduce_step
/--
info: 'Hstar.QLess.Trees.reduce_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.reduce_step
/--
info: @Hstar.QLess.Trees.reject : ∀ {edge : Hstar.Observation.Behavior} {child : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild edge child →
    ∀ (s : Set ℕ),
      (∀ i ∈ s, ∃ j ∈ s, child j i) →
        ∀ n ∈ s, Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge n) = ⊥
-/
#guard_msgs in
#check @Hstar.QLess.Trees.reject
/--
info: 'Hstar.QLess.Trees.reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.reject
/--
info: @Hstar.QLess.Trees.trapped_complete : ∀ {edge : Hstar.Observation.Behavior} {e : ℕ → Bool},
  (Hstar.QLess.Trees.ComputesChild edge fun i n => e (Nat.pair n i) = true) →
    ∀ (xs : List ℕ),
      (∀ i ∈ xs, ∀ (j : ℕ), e (Nat.pair i j) = true → j ∈ xs) →
        ∀ {n : ℕ},
          n ∈ xs →
            (Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge n) = ⊥ ↔
              ∃ ys, ys.Sublist xs ∧ Hstar.QLess.Trees.trapped e n ys = true)
-/
#guard_msgs in
#check @Hstar.QLess.Trees.trapped_complete
/--
info: 'Hstar.QLess.Trees.trapped_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.trapped_complete
/--
info: @Hstar.QLess.Trees.trapped_sound : ∀ {edge : Hstar.Observation.Behavior} {e : ℕ → Bool},
  (Hstar.QLess.Trees.ComputesChild edge fun i n => e (Nat.pair n i) = true) →
    ∀ {n : ℕ} {xs : List ℕ},
      Hstar.QLess.Trees.trapped e n xs = true →
        Hstar.QLess.meaning Hstar.QLess.qlessTable (Hstar.QLess.Trees.request edge n) = ⊥
-/
#guard_msgs in
#check @Hstar.QLess.Trees.trapped_sound
/--
info: 'Hstar.QLess.Trees.trapped_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.Trees.trapped_sound
/--
info: @Hstar.QLess.induction_rule : ∀ {ι : Type} {r : ι → ι → Prop},
  WellFounded r →
    ∀ (goal : ι → Hstar.Term × Hstar.Term) {R : Hstar.QLess.Table},
      R ⊆ Hstar.QLess.qlessTable →
        (∀ (i : ι), Hstar.QLess.Follows (R ∪ goal '' {j | r j i}) (goal i)) → ∀ (i : ι), goal i ∈ Hstar.QLess.qlessTable
-/
#guard_msgs in
#check @Hstar.QLess.induction_rule
/--
info: 'Hstar.QLess.induction_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.QLess.induction_rule

/-! ## Hstar.Oracle.TupleTables -/

/--
info: Hstar.Observation.Completion.Reflection.scan_at : ∀ (z s f t : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Reflection.scan z s f).app t = Hstar.Observation.Completion.embed ⊥ ↔
    ∀ (x : Hstar.Observation.Completion),
      Hstar.Observation.Completion.Reflection.Data z s x → f.app (x.pair t) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.scan_at
/--
info: 'Hstar.Observation.Completion.Reflection.scan_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.scan_at
/--
info: @Hstar.Observation.Completion.Reflection.tuples_selectable : ∀ {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    ∀ (n : ℕ), Hstar.Observation.Completion.Generation.Selectable (Hstar.Observation.Completion.Reflection.Tuples z s n)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.tuples_selectable
/--
info: 'Hstar.Observation.Completion.Reflection.tuples_selectable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.tuples_selectable

/-! ## Hstar.Oracle.TypedRules -/

/--
info: @Hstar.Observation.Completion.PredicateSpace.Box.generates : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.PredicateSpace α} {Y : Hstar.Observation.Completion.PredicateSpace β}
  {b : Hstar.Observation.Completion} {B : β → α → Prop},
  Y.Box X b B →
    ∀ (a p : Hstar.Observation.Completion),
      X.projection.Generates Y.projection a b p ↔ X.extent p ⊆ OrderHom.lfp (X.infer Y a B)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.Box.generates
/--
info: 'Hstar.Observation.Completion.PredicateSpace.Box.generates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.Box.generates
/--
info: @Hstar.Observation.Completion.PredicateSpace.defended_iff : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.PredicateSpace α} {Y : Hstar.Observation.Completion.PredicateSpace β}
  {a b : Hstar.Observation.Completion} {A B : β → α → Prop},
  Y.Box X a A →
    Y.Box X b B →
      ∀ (x : α),
        (∃ U, Hstar.Observation.Completion.PredicateSpace.Defends A B U ∧ x ∈ U) ↔ x ∉ OrderHom.lfp (X.infer Y a B)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.defended_iff
/--
info: 'Hstar.Observation.Completion.PredicateSpace.defended_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.defended_iff
/--
info: @Hstar.Observation.Completion.PredicateSpace.dual_closed : ∀ {α β : Type}
  {X : Hstar.Observation.Completion.PredicateSpace α} {Y : Hstar.Observation.Completion.PredicateSpace β}
  {a b : Hstar.Observation.Completion} {A B : β → α → Prop},
  Y.Box X a A →
    Y.Box X b B →
      ∀ (p : Hstar.Observation.Completion),
        X.projection.Closed Y.projection a b p ↔ Hstar.Observation.Completion.PredicateSpace.Defends A B (X.support p)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.dual_closed
/--
info: 'Hstar.Observation.Completion.PredicateSpace.dual_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.dual_closed

/-! ## Hstar.Oracle.UnaryGrid -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.Grid.unpack : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    ∀ {z : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Unary.Grid put z →
        Hstar.Observation.Completion.Reflection.Board.Unary.Image put
          Hstar.Observation.Completion.Reflection.Board.Align z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.Grid.unpack
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.Grid.unpack' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.Grid.unpack
/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.faithful : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful Hstar.Observation.Completion.Reflection.Board.tuple
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.faithful
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.faithful' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.faithful
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.grid_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    ∀ (x y : Hstar.Observation.Completion.Reflection.Finite.Program a),
      Hstar.Observation.Completion.Reflection.Board.Unary.Grid put (put x y) ↔
        Hstar.Observation.Completion.Reflection.Board.Align x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.grid_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.grid_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.grid_iff

/-! ## Hstar.Oracle.UnaryKnown -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.Known.readback : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    a.Valid →
      ∀ {x : Hstar.Observation.Completion.Reflection.Finite.Program a},
        Hstar.Observation.Completion.Reflection.Board.Unary.Known put x →
          Hstar.Observation.Completion.Reflection.Board.Infer
            (Hstar.Observation.Completion.Reflection.Board.send
                (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
                  (Hstar.Observation.Completion.Reflection.Finite.Program a))).key
            x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.Known.readback
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.Known.readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.Known.readback
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.known_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    a.Valid →
      ∀ (x : Hstar.Observation.Completion.Reflection.Finite.Program a),
        Hstar.Observation.Completion.Reflection.Board.Unary.Known put x ↔
          Hstar.Observation.Completion.Reflection.Board.Unary.Judgment put
            (put
              (Hstar.Observation.Completion.Reflection.Board.send
                  (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
                    (Hstar.Observation.Completion.Reflection.Finite.Program a))).key
              x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.known_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.known_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.known_iff
/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.ordered_pair : Hstar.Observation.Completion.Reflection.Board.Unary.Faithful
  Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.ordered_pair
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.ordered_pair' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.ordered_pair
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.paired_zeros : ∀ {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below Hstar.Observation.Completion.Reflection.Board.Unary.ordered g
      (Hstar.Term.div.comp f) →
    Hstar.Observation.Completion.Reflection.Board.Unary.Judgment
      Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
      (Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
        (Hstar.Observation.Completion.Reflection.Board.address
          Hstar.Observation.Completion.Reflection.Board.Unary.ordered
          (Hstar.Observation.Completion.Reflection.Finite.zeroTest f))
        (Hstar.Observation.Completion.Reflection.Board.address
          Hstar.Observation.Completion.Reflection.Board.Unary.ordered
          (Hstar.Observation.Completion.Reflection.Finite.zeroTest g)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.paired_zeros
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.paired_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.paired_zeros

/-! ## Hstar.Oracle.UnaryPair -/

/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.pair_faithful : ∀
  (a : Hstar.Observation.Completion.Reflection.Finite.Alphabet),
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful
    Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.pair_faithful
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.pair_faithful' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.pair_faithful
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.paired_full : ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ}
  (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
  Hstar.Observation.Completion.Reflection.Board.Unary.Judgment
    Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
    (Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
      (Hstar.Observation.Completion.Reflection.Board.send
          (Hstar.Observation.Completion.Reflection.Sequent.context
            (Hstar.Observation.Completion.Reflection.Finite.guardCell
              Hstar.Observation.Completion.Reflection.Board.Unary.selected)
            Γ)).key
      (Hstar.Observation.Completion.Reflection.Board.send
          (Hstar.Observation.Completion.Reflection.Finite.output
            Hstar.Observation.Completion.Reflection.Board.Unary.selected p)).key)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.paired_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.paired_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.paired_full
/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.paired_iff : ∀
  (x y :
    Hstar.Observation.Completion.Reflection.Finite.Program
      Hstar.Observation.Completion.Reflection.Board.Unary.selected),
  Hstar.Observation.Completion.Reflection.Board.Unary.Judgment
      Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
      (Hstar.Observation.Completion.Reflection.Board.Unary.pairKey x y) ↔
    Hstar.Observation.Completion.Reflection.Board.Infer x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.paired_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.paired_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.paired_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.paired_valid : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid → (Hstar.Observation.Completion.Reflection.Board.Unary.paired a).Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.paired_valid
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.paired_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.paired_valid

/-! ## Hstar.Oracle.UnaryProof -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.Judgment.unpack : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    ∀ {z : Hstar.Observation.Completion.Reflection.Finite.Program a},
      Hstar.Observation.Completion.Reflection.Board.Unary.Judgment put z →
        Hstar.Observation.Completion.Reflection.Board.Unary.Image put
          Hstar.Observation.Completion.Reflection.Board.Table.Proof z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.Judgment.unpack
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.Judgment.unpack' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.Judgment.unpack
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.consistent : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    a.Valid →
      ¬Hstar.Observation.Completion.Reflection.Board.Unary.Judgment put
          (put
            (Hstar.Observation.Completion.Reflection.Board.send
                (Hstar.Observation.Completion.Reflection.Sequent.trivialQ
                  (Hstar.Observation.Completion.Reflection.Finite.Program a))).key
            (Hstar.Observation.Completion.Reflection.Board.send
                (Hstar.Observation.Completion.Reflection.Sequent.absurdQ
                  (Hstar.Observation.Completion.Reflection.Finite.Program a))).key)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.consistent
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.consistent
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.fact_iff : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    a.Valid →
      ∀ (x y : Hstar.Observation.Completion.Reflection.Finite.Program a),
        Hstar.Observation.Completion.Reflection.Board.Unary.Judgment put (put x y) ↔
          Hstar.Observation.Completion.Reflection.Board.Infer x y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.fact_iff
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.fact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.fact_iff
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.unary_full : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet},
  a.Valid →
    ∀ {Γ : Hstar.Power.Ctx} {p : Hstar.Power.Pred Γ} (d : Hstar.Power.Deriv Hstar.Power.Scope.full p),
      Hstar.Observation.Completion.Reflection.Board.Unary.Judgment Hstar.Observation.Completion.Reflection.Board.tuple
        (Hstar.Observation.Completion.Reflection.Board.tuple
          (Hstar.Observation.Completion.Reflection.Board.send
              (Hstar.Observation.Completion.Reflection.Sequent.context
                (Hstar.Observation.Completion.Reflection.Finite.guardCell a) Γ)).key
          (Hstar.Observation.Completion.Reflection.Board.send
              (Hstar.Observation.Completion.Reflection.Finite.output a p)).key)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.unary_full
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.unary_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.unary_full

/-! ## Hstar.Oracle.UnarySpecialize -/

/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.specialize : ∀
  {a : Hstar.Observation.Completion.Reflection.Finite.Alphabet}
  {put :
    Hstar.Observation.Completion.Reflection.Finite.Program a →
      Hstar.Observation.Completion.Reflection.Finite.Program a →
        Hstar.Observation.Completion.Reflection.Finite.Program a},
  Hstar.Observation.Completion.Reflection.Board.Unary.Faithful put →
    a.Valid →
      ∀ (n : ℕ) (x : Hstar.Observation.Completion.Reflection.Finite.Program a),
        Hstar.Observation.Completion.Reflection.Board.Unary.Known put
          (Hstar.Observation.Completion.Reflection.Board.Unary.instanceKey a n x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.specialize
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.specialize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.specialize
/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.unpaired : ∀ (n : ℕ)
  (x :
    Hstar.Observation.Completion.Reflection.Finite.Program Hstar.Observation.Completion.Reflection.Board.Unary.ordered),
  Hstar.Observation.Completion.Reflection.Board.Unary.Known Hstar.Observation.Completion.Reflection.Board.Unary.pairKey
    (Hstar.Observation.Completion.Reflection.Board.Unary.instanceKey
      Hstar.Observation.Completion.Reflection.Board.Unary.ordered n x)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.unpaired
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.unpaired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.unpaired

/-! ## Hstar.Oracle.UnaryTables -/

/--
info: @Hstar.Observation.Completion.Reflection.tuples_scott : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            ∀ (n : ℕ),
              Hstar.Observation.Completion.Reflection.Retracts M (Hstar.Observation.Completion.Reflection.Tuples z s n)
                (Hstar.Observation.Completion.Reflection.Data
                  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k))
                  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.inr)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.tuples_scott
/--
info: 'Hstar.Observation.Completion.Reflection.tuples_scott' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.tuples_scott
/--
info: @Hstar.Observation.Completion.Reflection.unary_tables : ∀ {M : Hstar.Observation.Completion → Prop}
  {z s k : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Shallow.Splits z s k →
    Hstar.Observation.Completion.Reflection.ClosedPrograms M →
      M z →
        M s →
          M k →
            Hstar.Observation.Completion.Reflection.RelativeComplements M
                (Hstar.Observation.Completion.Reflection.Data z s) →
              Hstar.Observation.Completion.Reflection.TableComplements M z s
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.unary_tables
/--
info: 'Hstar.Observation.Completion.Reflection.unary_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.unary_tables

/-! ## Hstar.Oracle.UnaryZeros -/

/--
info: Hstar.Observation.Completion.Reflection.Board.Unary.ordered_valid : Hstar.Observation.Completion.Reflection.Board.Unary.ordered.Valid
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.ordered_valid
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.ordered_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.ordered_valid
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.zero_proof : ∀ {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below Hstar.Observation.Completion.Reflection.Board.Unary.ordered g
      (Hstar.Term.div.comp f) →
    Hstar.Observation.Completion.Reflection.Finite.Proves Hstar.Observation.Completion.Reflection.Board.Unary.ordered
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell
        Hstar.Observation.Completion.Reflection.Board.Unary.ordered
        (Hstar.Observation.Completion.Reflection.Finite.zeroTest f))
      (Hstar.Observation.Completion.Reflection.Spelling.Raw.cell
        Hstar.Observation.Completion.Reflection.Board.Unary.ordered
        (Hstar.Observation.Completion.Reflection.Finite.zeroTest g))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.zero_proof
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.zero_proof' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.zero_proof
/--
info: @Hstar.Observation.Completion.Reflection.Board.Unary.zeros : ∀ {f g : Hstar.Term},
  Hstar.Observation.Completion.Reflection.Finite.Below Hstar.Observation.Completion.Reflection.Board.Unary.ordered g
      (Hstar.Term.div.comp f) →
    Hstar.Observation.Completion.Reflection.Board.Unary.Judgment Hstar.Observation.Completion.Reflection.Board.tuple
      (Hstar.Observation.Completion.Reflection.Board.tuple
        (Hstar.Observation.Completion.Reflection.Board.address
          Hstar.Observation.Completion.Reflection.Board.Unary.ordered
          (Hstar.Observation.Completion.Reflection.Finite.zeroTest f))
        (Hstar.Observation.Completion.Reflection.Board.address
          Hstar.Observation.Completion.Reflection.Board.Unary.ordered
          (Hstar.Observation.Completion.Reflection.Finite.zeroTest g)))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reflection.Board.Unary.zeros
/--
info: 'Hstar.Observation.Completion.Reflection.Board.Unary.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reflection.Board.Unary.zeros

/-! ## Hstar.Oracle.UniqueFix -/

/--
info: @Hstar.Observation.Completion.UniqueFix.fusion : ∀ {f g h : Hstar.Observation.Completion},
  g.UniqueFix →
    h.comp f = g.comp h →
      h.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f) =
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.fusion
/--
info: 'Hstar.Observation.Completion.UniqueFix.fusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.fusion
/--
info: @Hstar.Observation.Completion.UniqueFix.fusion_le : ∀ {f g h : Hstar.Observation.Completion},
  g.UniqueFix →
    h.comp f ≤ g.comp h →
      h.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f) ≤
        (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app g
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.fusion_le
/--
info: 'Hstar.Observation.Completion.UniqueFix.fusion_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.fusion_le
/--
info: @Hstar.Observation.Completion.UniqueFix.iff_commutes : ∀ {f : Hstar.Observation.Completion},
  f.UniqueFix ↔
    ∀ (g : Hstar.Observation.Completion),
      g.comp f = f.comp g →
        g.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f) =
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.iff_commutes
/--
info: 'Hstar.Observation.Completion.UniqueFix.iff_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.iff_commutes
/--
info: @Hstar.Observation.Completion.UniqueFix.iff_fixed : ∀ {f : Hstar.Observation.Completion},
  f.UniqueFix ↔ ∃! x, f.app x = x
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.iff_fixed
/--
info: 'Hstar.Observation.Completion.UniqueFix.iff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.iff_fixed
/--
info: @Hstar.Observation.Completion.UniqueFix.rotate : ∀ {f g : Hstar.Observation.Completion},
  (f.comp g).UniqueFix → (g.comp f).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.rotate
/--
info: 'Hstar.Observation.Completion.UniqueFix.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.rotate
/--
info: @Hstar.Observation.Completion.UniqueFix.square : ∀ {f : Hstar.Observation.Completion},
  (f.comp f).UniqueFix ↔ f.UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.square
/--
info: 'Hstar.Observation.Completion.UniqueFix.square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.square

/-! ## Hstar.Oracle.UniqueGraph -/

/--
info: @Hstar.Observation.Completion.PredicateSpace.Box.seeded_iff : ∀ {α : Type}
  {A : Hstar.Observation.Completion.PredicateSpace α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Box A f R → ((A.projection.norm A.projection f).Seeded ↔ A.projection.Total f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.Box.seeded_iff
/--
info: 'Hstar.Observation.Completion.PredicateSpace.Box.seeded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.Box.seeded_iff
/--
info: @Hstar.Observation.Completion.PredicateSpace.Box.unique_iff : ∀ {α : Type}
  {A : Hstar.Observation.Completion.PredicateSpace α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Box A f R → ((A.projection.norm A.projection f).UniqueFix ↔ A.projection.Total f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.Box.unique_iff
/--
info: 'Hstar.Observation.Completion.PredicateSpace.Box.unique_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.Box.unique_iff
/--
info: @Hstar.Observation.Completion.PredicateSpace.Box.wellFounded : ∀ {α : Type}
  {A : Hstar.Observation.Completion.PredicateSpace α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Box A f R → (A.projection.Total f ↔ WellFounded fun j i => R i j)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.PredicateSpace.Box.wellFounded
/--
info: 'Hstar.Observation.Completion.PredicateSpace.Box.wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.PredicateSpace.Box.wellFounded

/-! ## Hstar.Oracle.UniqueKernel -/

/--
info: Hstar.Observation.Completion.Kernel.seeded_step : ∀ (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Kernel.step f).Seeded ↔ (Hstar.Observation.Completion.Kernel.step f).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.seeded_step
/--
info: 'Hstar.Observation.Completion.Kernel.seeded_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.seeded_step
/--
info: Hstar.Observation.Completion.Kernel.unique_extremes : ∀ (f : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Kernel.step f).UniqueFix ↔
    OrderHom.lfp (Hstar.Observation.Completion.Kernel.operator f) =
      OrderHom.gfp (Hstar.Observation.Completion.Kernel.operator f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.unique_extremes
/--
info: 'Hstar.Observation.Completion.Kernel.unique_extremes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.unique_extremes
/--
info: @Hstar.Observation.Completion.Kernel.unique_quasi : ∀ {f g : Hstar.Observation.Completion},
  (Hstar.Observation.Completion.Kernel.step f).UniqueFix →
    (Hstar.Observation.Completion.Kernel.step g).UniqueFix →
      Hstar.Observation.Completion.Kernel.step (Hstar.Observation.Completion.Kernel.product g f) ≤
          Hstar.Observation.Completion.Kernel.step
            (Hstar.Observation.Completion.Kernel.product f (Hstar.Observation.Completion.Kernel.paths (f ⊔ g))) →
        (Hstar.Observation.Completion.Kernel.step (f ⊔ g)).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Kernel.unique_quasi
/--
info: 'Hstar.Observation.Completion.Kernel.unique_quasi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Kernel.unique_quasi

/-! ## Hstar.Oracle.UniqueLimits -/

/--
info: Hstar.Observation.Completion.Seeded.counterexample : ∃ f g,
  f.UniqueFix ∧ ¬f.Seeded ∧ g.UniqueFix ∧ f.comp g ≤ g.comp f ∧ ¬(f ⊔ g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.counterexample
/--
info: 'Hstar.Observation.Completion.Seeded.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.counterexample
/--
info: Hstar.Observation.Completion.Seeded.reset_square : (Hstar.Observation.Completion.DataTerms.value
        Hstar.Observation.Completion.Seeded.reset).comp
    (Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.Seeded.reset) =
  (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app
    ((Hstar.Observation.Completion.embed ⊥).pair (Hstar.Observation.Completion.embed ⊥))
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.reset_square
/--
info: 'Hstar.Observation.Completion.Seeded.reset_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.reset_square
/--
info: @Hstar.Observation.Completion.UniqueFix.strict : ∀ {f : Hstar.Observation.Completion},
  f.UniqueFix →
    f.app (Hstar.Observation.Completion.embed ⊥) = Hstar.Observation.Completion.embed ⊥ →
      f = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.strict
/--
info: 'Hstar.Observation.Completion.UniqueFix.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.strict

/-! ## Hstar.Oracle.UniqueProjection -/

/--
info: Hstar.Observation.Completion.Projection.total_iff_unique : ∀ (P : Hstar.Observation.Completion.Projection)
  (f : Hstar.Observation.Completion),
  P.Total f ↔ (P.norm P f).UniqueFix ∧ (P.norm P f).app (Hstar.Observation.Completion.embed ⊥) = P.base
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Projection.total_iff_unique
/--
info: 'Hstar.Observation.Completion.Projection.total_iff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Projection.total_iff_unique
/--
info: Hstar.Observation.Completion.UniqueFix.close_right : ∀ (f : Hstar.Observation.Completion),
  (f.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f)).UniqueFix ↔
    f.UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.close_right
/--
info: 'Hstar.Observation.Completion.UniqueFix.close_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.close_right
/--
info: Hstar.Observation.Completion.UniqueFix.iff_total : ∀ (f : Hstar.Observation.Completion),
  f.UniqueFix ↔ (Hstar.Observation.Completion.Projection.ofClosure f).Total f
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.iff_total
/--
info: 'Hstar.Observation.Completion.UniqueFix.iff_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.iff_total
/--
info: @Hstar.Observation.Completion.UniqueFix.interval : ∀ {f g : Hstar.Observation.Completion},
  g.UniqueFix →
    f ≤ g →
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app g ≤
          (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f →
        f.UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.interval
/--
info: 'Hstar.Observation.Completion.UniqueFix.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.interval

/-! ## Hstar.Oracle.UniqueQuery -/

/--
info: Hstar.Observation.Completion.UniqueFix.noRoot : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.NoRoot
      ((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.UniqueFix.testTerm).app f) ↔
    f.UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.noRoot
/--
info: 'Hstar.Observation.Completion.UniqueFix.noRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.noRoot
/--
info: Hstar.Observation.Completion.UniqueFix.noRoot_seed : ∀ (f : Hstar.Observation.Completion),
  Hstar.Observation.Completion.Reflection.NoRoot
      ((Hstar.Observation.Completion.DataTerms.value Hstar.Observation.Completion.UniqueFix.seedTerm).app f) ↔
    f.Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.noRoot_seed
/--
info: 'Hstar.Observation.Completion.UniqueFix.noRoot_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.noRoot_seed

/-! ## Hstar.Oracle.UniqueRecursion -/

/--
info: @Hstar.Observation.Completion.DataPrograms.Depends.compare : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Depends R f →
    (WellFounded fun j i => R i j) →
      ∀ {x y : Hstar.Observation.Completion},
        A.restrict.app x ≤ A.restrict.app (y ⊔ f.app x) →
          A.restrict.app (f.app y) ≤ A.restrict.app y → A.restrict.app x ≤ A.restrict.app y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Depends.compare
/--
info: 'Hstar.Observation.Completion.DataPrograms.Depends.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Depends.compare
/--
info: @Hstar.Observation.Completion.DataPrograms.Depends.drop : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Depends R f →
    (WellFounded fun j i => R i j) →
      (Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app (A.restrict.comp f) =
        A.restrict.app ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Depends.drop
/--
info: 'Hstar.Observation.Completion.DataPrograms.Depends.drop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Depends.drop
/--
info: @Hstar.Observation.Completion.DataPrograms.Depends.seeded : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Depends R f → (WellFounded fun j i => R i j) → (A.restrict.comp f).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Depends.seeded
/--
info: 'Hstar.Observation.Completion.DataPrograms.Depends.seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Depends.seeded
/--
info: @Hstar.Observation.Completion.DataPrograms.Depends.solve : ∀ {α : Type}
  {A : Hstar.Observation.Completion.DataPrograms α} {f : Hstar.Observation.Completion} {R : α → α → Prop},
  A.Depends R f →
    (WellFounded fun j i => R i j) →
      ∀ {x : Hstar.Observation.Completion},
        A.restrict.app (f.app x) = A.restrict.app x →
          A.restrict.app x =
            A.restrict.app
              ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.leastFixedPoint)).app f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.Depends.solve
/--
info: 'Hstar.Observation.Completion.DataPrograms.Depends.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.Depends.solve

/-! ## Hstar.Oracle.UniqueRows -/

/--
info: @Hstar.Observation.Completion.DataPrograms.clean_iff : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (e : Hstar.Observation.Completion),
  A.Clean e ↔
    ∀ (i j : α), (A.gate e i j).app (Hstar.Observation.Completion.embed ⊥) = Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.clean_iff
/--
info: 'Hstar.Observation.Completion.DataPrograms.clean_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.clean_iff
/--
info: @Hstar.Observation.Completion.DataPrograms.rows_iff : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (e : Hstar.Observation.Completion), A.Clean e → ((A.rows e).UniqueFix ↔ WellFounded fun j i => A.link e i j)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.rows_iff
/--
info: 'Hstar.Observation.Completion.DataPrograms.rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.rows_iff
/--
info: @Hstar.Observation.Completion.DataPrograms.rows_seeded : ∀ {α : Type} (A : Hstar.Observation.Completion.DataPrograms α)
  (e : Hstar.Observation.Completion), (WellFounded fun j i => A.link e i j) → (A.rows e).Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.rows_seeded
/--
info: 'Hstar.Observation.Completion.DataPrograms.rows_seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.rows_seeded

/-! ## Hstar.Oracle.UniqueSeed -/

/--
info: @Hstar.Observation.Completion.Seeded.commute : ∀ {f g : Hstar.Observation.Completion},
  f.Seeded → g.UniqueFix → f.comp g ≤ g.comp f → (f ⊔ g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.commute
/--
info: 'Hstar.Observation.Completion.Seeded.commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.commute
/--
info: @Hstar.Observation.Completion.Seeded.eliminate : ∀ {f g : Hstar.Observation.Completion},
  f.Seeded →
    ((f ⊔ g).UniqueFix ↔
      (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp g).UniqueFix)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.eliminate
/--
info: 'Hstar.Observation.Completion.Seeded.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.eliminate
/--
info: @Hstar.Observation.Completion.Seeded.iff_unique : ∀ {f : Hstar.Observation.Completion},
  f.Seeded ↔
    ∀ (a : Hstar.Observation.Completion),
      ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.k)).app a ⊔ f).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.iff_unique
/--
info: 'Hstar.Observation.Completion.Seeded.iff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.iff_unique
/--
info: @Hstar.Observation.Completion.Seeded.quasi : ∀ {f g : Hstar.Observation.Completion},
  f.Seeded →
    g.UniqueFix →
      f.comp g ≤ g.comp ((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app (f ⊔ g)) →
        (f ⊔ g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Seeded.quasi
/--
info: 'Hstar.Observation.Completion.Seeded.quasi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Seeded.quasi
/--
info: @Hstar.Observation.Completion.UniqueFix.compose : ∀ {f g : Hstar.Observation.Completion},
  f.UniqueFix → g.comp f = f.comp g → (f.comp g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.compose
/--
info: 'Hstar.Observation.Completion.UniqueFix.compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.compose
/--
info: @Hstar.Observation.Completion.UniqueFix.nest : ∀ {f g : Hstar.Observation.Completion},
  (f ⊔ g).UniqueFix →
    (((Hstar.Observation.Completion.embed (Hstar.Algebra.denote Hstar.Term.closure)).app f).comp g).UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.UniqueFix.nest
/--
info: 'Hstar.Observation.Completion.UniqueFix.nest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.UniqueFix.nest

/-! ## Hstar.Oracle.UniqueStreams -/

/--
info: @Hstar.Observation.Completion.StreamOrder.bySeeded_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  {P : Set (ℕ → α)} [inst : TopologicalSpace α] [DiscreteTopology α] [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.ByUnique a P Hstar.Observation.Completion.Seeded ↔
      MeasureTheory.AnalyticSet Pᶜ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.bySeeded_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.bySeeded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.bySeeded_iff
/--
info: @Hstar.Observation.Completion.StreamOrder.byUnique_iff : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  {P : Set (ℕ → α)} [inst : TopologicalSpace α] [DiscreteTopology α] [PolishSpace α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    (Hstar.Observation.Completion.StreamOrder.ByUnique a P Hstar.Observation.Completion.UniqueFix ↔
      MeasureTheory.AnalyticSet Pᶜ)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.byUnique_iff
/--
info: 'Hstar.Observation.Completion.StreamOrder.byUnique_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.byUnique_iff
/--
info: Hstar.Observation.Completion.StreamOrder.seeded_beyond_order : Hstar.Observation.Completion.StreamOrder.BeyondOrder
  Hstar.Observation.Completion.Seeded
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.seeded_beyond_order
/--
info: 'Hstar.Observation.Completion.StreamOrder.seeded_beyond_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.seeded_beyond_order
/--
info: Hstar.Observation.Completion.StreamOrder.unique_beyond_order : Hstar.Observation.Completion.StreamOrder.BeyondOrder
  Hstar.Observation.Completion.UniqueFix
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.unique_beyond_order
/--
info: 'Hstar.Observation.Completion.StreamOrder.unique_beyond_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.unique_beyond_order
/--
info: @Hstar.Observation.Completion.StreamOrder.unique_family : ∀ {α : Type} {a : α → Hstar.Observation.Completion}
  {P : Set (ℕ → α)} [inst : TopologicalSpace α] [DiscreteTopology α],
  Hstar.Observation.Completion.StreamOrder.Separated a →
    MeasureTheory.AnalyticSet Pᶜ →
      ∃ f,
        ∀ (s : ℕ → α) (x : Hstar.Observation.Completion),
          Hstar.Observation.Completion.StreamOrder.Names a s x →
            (s ∈ P ↔ (f.app x).UniqueFix) ∧ (s ∈ P ↔ (f.app x).Seeded)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.StreamOrder.unique_family
/--
info: 'Hstar.Observation.Completion.StreamOrder.unique_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.StreamOrder.unique_family

/-! ## Hstar.Oracle.UniversalRecursion -/

/--
info: @Hstar.Observation.Completion.DataPrograms.all_seeded : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {r : Hstar.Observation.Completion} {R : α → α → Prop},
  A.space.Box A.space r R →
    ((WellFounded fun j i => R i j) ↔ ∀ (f : Hstar.Observation.Completion), A.Depends R f → (A.restrict.comp f).Seeded)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.all_seeded
/--
info: 'Hstar.Observation.Completion.DataPrograms.all_seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.all_seeded
/--
info: @Hstar.Observation.Completion.DataPrograms.all_unique : ∀ {α : Type} {A : Hstar.Observation.Completion.DataPrograms α}
  {r : Hstar.Observation.Completion} {R : α → α → Prop},
  A.space.Box A.space r R →
    ((WellFounded fun j i => R i j) ↔
      ∀ (f : Hstar.Observation.Completion), A.Depends R f → (A.restrict.comp f).UniqueFix)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.DataPrograms.all_unique
/--
info: 'Hstar.Observation.Completion.DataPrograms.all_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.DataPrograms.all_unique

/-! ## Hstar.Oracle.WellFounded -/

/--
info: @Hstar.Observation.Completion.Reach.readout : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    ∀ (i : ℕ),
      (Hstar.Observation.Completion.wellFoundedPart (Hstar.Observation.Completion.Reach.transition e)).app
          (Hstar.Observation.Completion.embed
            (Hstar.Observation.Completion.Reach.lookup.app (Hstar.PartrecCompiler.num i))) =
        if Acc r i then Hstar.Observation.Completion.embed Hstar.Plotkin.idB else Hstar.Observation.Completion.embed ⊥
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.readout
/--
info: 'Hstar.Observation.Completion.Reach.readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.readout
/--
info: @Hstar.Observation.Completion.Reach.wellFoundedPart_transition : ∀ {e : Hstar.Observation.Behavior} {r : ℕ → ℕ → Prop},
  Hstar.QLess.Trees.ComputesChild e r →
    Hstar.Observation.Completion.wellFoundedPart (Hstar.Observation.Completion.Reach.transition e) =
      Hstar.Observation.Completion.Reach.states r
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Reach.wellFoundedPart_transition
/--
info: 'Hstar.Observation.Completion.Reach.wellFoundedPart_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Reach.wellFoundedPart_transition

/-! ## Hstar.Oracle.ZeroCut -/

/--
info: @Hstar.Observation.Completion.Cut.cut_le : ∀ {f : Hstar.Observation.Completion → Hstar.Observation.Completion}
  {z : Hstar.Observation.Completion},
  Hstar.Observation.Completion.Cut.cut f ≤ z ↔
    ∀ (x : Hstar.Observation.Completion), f x = Hstar.Observation.Completion.embed ⊥ → x ≤ z
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.cut_le
/--
info: 'Hstar.Observation.Completion.Cut.cut_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.cut_le
/--
info: Hstar.Observation.Completion.Cut.name_le : ∀ (p : ℕ → Prop) (x : Hstar.Observation.Completion),
  x ≤ Hstar.Observation.Completion.Cut.name p ↔ ∀ (n : ℕ), p n → Hstar.Observation.Completion.Cut.reads x n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.name_le
/--
info: 'Hstar.Observation.Completion.Cut.name_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.name_le
/--
info: Hstar.Observation.Completion.Cut.order_iff : ∀ (x y : Hstar.Observation.Completion),
  (Hstar.Observation.Completion.Cut.cut fun h => h.app y).app x = Hstar.Observation.Completion.embed ⊥ ↔ x ≤ y
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.order_iff
/--
info: 'Hstar.Observation.Completion.Cut.order_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.order_iff
/--
info: Hstar.Observation.Completion.Cut.reads_name : ∀ (p : ℕ → Prop) (n : ℕ),
  Hstar.Observation.Completion.Cut.reads (Hstar.Observation.Completion.Cut.name p) n ↔ p n
-/
#guard_msgs in
#check @Hstar.Observation.Completion.Cut.reads_name
/--
info: 'Hstar.Observation.Completion.Cut.reads_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.Cut.reads_name

/-! ## Hstar.Oracle.ZeroFiber -/

/--
info: @Hstar.Observation.Completion.no_uniform_rule : ∀ {s : Set Hstar.Observation.Completion},
  Hstar.Observation.Completion.allPairs ⊆ s →
    ∀ (o : Hstar.Observation.Completion),
      (¬∀ (f : Hstar.Observation.Behavior),
            o.app (Hstar.Observation.Completion.embed f) =
              Hstar.Observation.Completion.zeroFiber s (Hstar.Observation.Completion.embed f)) ∧
        ¬∀ (f : Hstar.Observation.Behavior),
            o.app (Hstar.Observation.Completion.embed f) =
              Hstar.Observation.Completion.inductiveSup s (Hstar.Observation.Completion.embed f)
-/
#guard_msgs in
#check @Hstar.Observation.Completion.no_uniform_rule
/--
info: 'Hstar.Observation.Completion.no_uniform_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.no_uniform_rule
/--
info: Hstar.Observation.Completion.zeroFiber_nondefinable : ∃ t,
  ∀ (s : Set Hstar.Observation.Completion),
    Hstar.Observation.Completion.allPairs ⊆ s →
      have w := Hstar.Observation.Completion.zeroFiber s (Hstar.Observation.Completion.embed (Hstar.Algebra.denote t));
      (w.Detects fun n => ¬Hstar.PartrecCompiler.ConvergesCode n) ∧
        ∀ (b : Hstar.Observation.Behavior), w ≠ Hstar.Observation.Completion.embed b
-/
#guard_msgs in
#check @Hstar.Observation.Completion.zeroFiber_nondefinable
/--
info: 'Hstar.Observation.Completion.zeroFiber_nondefinable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Hstar.Observation.Completion.zeroFiber_nondefinable
end
