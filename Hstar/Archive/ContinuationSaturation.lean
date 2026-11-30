module

public import Hstar.ContinuationCoverage
import Hstar.AdjointPairs
import Hstar.Pair.Approximation

/-!
# A finite common-section saturation with nested interactions

Every old generated pair supplies a continuation extractor. Close their
aggregate under arity changes and nonlinear nesting, keeping the continuation
section fixed throughout. This covers the explicitly stated construction
family; arbitrary admissible continuation retractions remain an open case.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- λq r s. r (q s). -/
def continuationQuery : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.var (some none)) (.app (.var (some (some none))) (.var none))))))

def continuationSeed : Term := .comp .generatedPairs .continuationQuery

def continuationSaturationStep : Term := .join .continuationNext .continuationNest

def continuationSaturated : Term :=
  .app (.app .closure .continuationSaturationStep) .continuationSeed

end Term

namespace Observation.Behavior

open scoped Algebra

def continuationSeed : Behavior :=
  Algebra.comp generatedPairs (Algebra.denote .continuationQuery)

def continuationSaturationStep : Behavior := continuationNext ⊔ continuationNest

def continuationSaturated : Behavior := app (closure continuationSaturationStep) continuationSeed

theorem continuationQuery_apply (q r t : Behavior) :
    app (app (app (Algebra.denote .continuationQuery) q) r) t = app r (app q t) := by
  change Algebra.denote .continuationQuery ⬝ q ⬝ r ⬝ t = _
  simp only [Term.continuationQuery, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem continuationSeed_le_iff (q z : Behavior) :
    app continuationSeed q ≤ z ↔
      ∀ p, GeneratedPair p → app p.1 (app q p.2) ≤ z := by
  rw [continuationSeed, comp_apply, generatedPairs_apply_le_iff_generated]
  simp only [continuationQuery_apply]

theorem GeneratedPair.continuationQuery_le {p : PairData} (hp : GeneratedPair p) (q : Behavior) :
    app p.1 (app q p.2) ≤ app continuationSeed q :=
  (continuationSeed_le_iff q _).mp le_rfl p hp

theorem continuationSeed_admissible : Algebra.Admissible continuationSeed continuation := by
  apply (Algebra.admissible_iff _ _).mpr
  intro f
  apply (continuationSeed_le_iff _ _).mpr
  intro p hp
  change app p.1 (app (app continuation f) p.2) ≤ f
  rw [continuation_apply]
  exact (Algebra.admissible_iff _ _).mp hp.admissible f

theorem continuationArity_zero_le_seed : continuationArity 0 ≤ continuationSeed := by
  have hi : GeneratedPair ((Algebra.denote .identity : Behavior), Algebra.denote .identity) := by
    apply GeneratedPair.seed
    simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    exact Or.inl trivial
  apply Algebra.le_of_app_le
  intro q
  have h := hi.continuationQuery_le q
  rw [identity_apply] at h
  exact (evalAt_apply _ _).le.trans h

/-- The discarded-argument extractor needs no new pair seed. -/
theorem continuationDiscard_le_seed : continuationDiscard ≤ continuationSeed := by
  have hk : (Algebra.denote .k : Behavior) ≤ pull := by
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.denote .k) x ≤ app pull x
    rw [pull_apply]
    exact le_sup_left
  apply Algebra.le_of_app_le
  intro q
  change app continuationDiscard q ≤ app continuationSeed q
  rw [continuationDiscard_apply]
  have h := push_pull_generated.continuationQuery_le q
  have h' : app push (app q (Algebra.denote .k)) ≤ app push (app q pull) :=
    app_mono le_rfl (app_mono le_rfl hk)
  rw [push_apply] at h'
  exact h'.trans h

theorem continuationSaturationStep_admissible {r : Behavior}
    (h : Algebra.Admissible r continuation) :
    Algebra.Admissible (app continuationSaturationStep r) continuation := by
  rw [continuationSaturationStep, sup_app, Algebra.admissible_sup_left]
  exact ⟨continuationNext_admissible h, continuationNest_admissible h⟩

theorem continuationSaturated_admissible :
    Algebra.Admissible continuationSaturated continuation :=
  closure_admissible_retraction continuationSaturationStep continuationSeed continuation
    continuationSeed_admissible (fun _ h => continuationSaturationStep_admissible h)

theorem continuationSeed_le_saturated : continuationSeed ≤ continuationSaturated :=
  le_closure _ _

theorem continuationNext_saturated_le :
    app continuationNext continuationSaturated ≤ continuationSaturated := by
  have h := map_closure_le continuationSaturationStep continuationSeed
  rw [continuationSaturationStep, sup_app] at h
  exact le_sup_left.trans h

theorem continuationNest_saturated_le :
    app continuationNest continuationSaturated ≤ continuationSaturated := by
  have h := map_closure_le continuationSaturationStep continuationSeed
  rw [continuationSaturationStep, sup_app] at h
  exact le_sup_right.trans h

theorem continuationAll_le_saturated : continuationAll ≤ continuationSaturated :=
  closure_le continuationNext
    (continuationArity_zero_le_seed.trans continuationSeed_le_saturated)
    continuationNext_saturated_le

theorem continuationSaturated_not_le_all : ¬ continuationSaturated ≤ continuationAll := by
  intro h
  exact continuationDiscard_not_le_all
    (continuationDiscard_le_seed.trans (continuationSeed_le_saturated.trans h))

theorem continuationSaturated_exact :
    Algebra.comp continuationSaturated continuation = Algebra.denote .identity := by
  apply continuationSaturated_admissible.antisymm
  have h := Algebra.comp_mono continuationAll_le_saturated
    (le_rfl : continuation ≤ continuation)
  rw [continuationAll_exact] at h
  exact h

/-- The stated fragment includes shared joins and genuine repeated queries. -/
inductive ContinuationBuilt : Behavior → Prop where
  | query {p : PairData} : GeneratedPair p →
      ContinuationBuilt (Algebra.comp p.1 (evalAt p.2))
  | arity (n : Nat) : ContinuationBuilt (continuationArity n)
  | next {r : Behavior} : ContinuationBuilt r → ContinuationBuilt (app continuationNext r)
  | nest {r : Behavior} : ContinuationBuilt r → ContinuationBuilt (app continuationNest r)
  | join {r t : Behavior} : ContinuationBuilt r → ContinuationBuilt t → ContinuationBuilt (r ⊔ t)

theorem ContinuationBuilt.le_saturated {r : Behavior} (h : ContinuationBuilt r) :
    r ≤ continuationSaturated := by
  induction h with
  | query hp =>
    apply le_trans ?_ continuationSeed_le_saturated
    apply Algebra.le_of_app_le
    intro q
    change app (Algebra.comp _ _) q ≤ app continuationSeed q
    rw [comp_apply, evalAt_apply]
    exact hp.continuationQuery_le q
  | arity n => exact (continuationArity_le_all n).trans continuationAll_le_saturated
  | next _ ih => exact (app_mono le_rfl ih).trans continuationNext_saturated_le
  | nest _ ih => exact (app_mono le_rfl ih).trans continuationNest_saturated_le
  | join _ _ ih ih' => exact sup_le ih ih'

theorem ContinuationBuilt.admissible {r : Behavior} (h : ContinuationBuilt r) :
    Algebra.Admissible r continuation :=
  Algebra.admissible_mono continuationSaturated_admissible h.le_saturated le_rfl

theorem ContinuationBuilt.pair_le_saturated {r : Behavior} (h : ContinuationBuilt r) :
    Algebra.pair r continuation ≤ Algebra.pair continuationSaturated continuation :=
  pair_mono h.le_saturated le_rfl

theorem denote_continuationSeed :
    (Algebra.denote .continuationSeed : Behavior) = continuationSeed := by
  change Algebra.comp (Algebra.denote .generatedPairs) (Algebra.denote .continuationQuery) = _
  rw [denote_generatedPairs]
  rfl

theorem denote_continuationSaturationStep :
    (Algebra.denote .continuationSaturationStep : Behavior) = continuationSaturationStep := by
  exact Algebra.j_apply _ _

theorem denote_continuationSaturated :
    (Algebra.denote .continuationSaturated : Behavior) = continuationSaturated := by
  change app (app (Algebra.denote .closure) (Algebra.denote .continuationSaturationStep))
    (Algebra.denote .continuationSeed) = _
  rw [denote_continuationSaturationStep, denote_continuationSeed]
  rfl

end Observation.Behavior
end Hstar
