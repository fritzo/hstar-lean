module

public import Hstar.Diffusion.PCFGQuotient

/-!
# Quantitative conductance through a shared applicative context

A pair of selector representatives contains the context only once.
The exact witness flow gives a conductance bound and an inverse context
weight factor relative to independent redraw of the two raw representatives.
-/

@[expose] public section

namespace Hstar.Term

/-- A one-hole applicative context over the raw substitution, constant,
and join combinators. -/
inductive AppContext
  | hole
  | left : AppContext → Term → AppContext
  | right : Term → AppContext → AppContext

namespace AppContext

def fill : AppContext → Term → Term
  | .hole, x => x
  | .left c r, x => .app (c.fill x) r
  | .right l c, x => .app l (c.fill x)

/-- Applications contributed by the context, including its side terms. -/
def appCount : AppContext → ℕ
  | .hole => 0
  | .left c r => c.appCount + r.appCount + 1
  | .right l c => l.appCount + c.appCount + 1

theorem fill_appCount (c : AppContext) (x : Term) : (c.fill x).appCount = c.appCount + x.appCount := by
  induction c <;> simp only [fill, appCount, Term.appCount, *] <;> omega

theorem singleLeafEdit (c : AppContext) {x y : Term} (h : x.SingleLeafEdit y) :
    (c.fill x).SingleLeafEdit (c.fill y) := by
  induction c with
  | hole => exact h
  | left _ r ih => exact ih.left r
  | right l _ ih => exact ih.right l

theorem reduces (c : AppContext) {x y : Term} (h : Reduces x y) : Reduces (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact h
  | left _ r ih => exact ih.app_left r
  | right l _ ih => exact ih.app_right l

end AppContext
end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

/-- Production weight contributed by the context outside the hole. -/
noncomputable def contextWeight : Term.AppContext → ℝ
  | .hole => 1
  | .left c r => G.app * (contextWeight c * G.weight r)
  | .right l c => G.app * (G.weight l * contextWeight c)

theorem contextWeight_pos (c : Term.AppContext) : 0 < G.contextWeight c := by
  induction c with
  | hole => exact zero_lt_one
  | left _ r ih => exact mul_pos G.app_pos (mul_pos ih (G.weight_pos r))
  | right l _ ih => exact mul_pos G.app_pos (mul_pos (G.weight_pos l) ih)

theorem weight_fill (c : Term.AppContext) (x : Term) :
    G.weight (c.fill x) = G.contextWeight c * G.weight x := by
  induction c <;> simp only [Term.AppContext.fill, contextWeight, weight, *, one_mul] <;> ring

/-- Leaf count of either selector witness in the context. The proposal
probability is the reciprocal of twice this count. -/
def contextBridgeLeaves (c : Term.AppContext) (x y : Term) : ℕ :=
  c.appCount + x.appCount + y.appCount + 6

/-- The common selector-production factor, taking the smaller of the two
endpoint weights used by Metropolis. -/
noncomputable def selectorFlowFactor : ℝ :=
  min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector)

theorem selectorFlowFactor_pos : 0 < G.selectorFlowFactor :=
  lt_min (mul_pos (sq_pos_of_pos G.app_pos) (G.weight_pos _))
    (mul_pos (sq_pos_of_pos G.app_pos) (G.weight_pos _))

theorem infinite_sharedContext_witness_flow (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Term.AppContext) (x y : Term) :
    G.infiniteLeafFlow (c.fill (wrap Term.firstSelector x y)) (c.fill (wrap Term.secondSelector x y)) =
      G.selectorFlowFactor * G.contextWeight c * G.weight x * G.weight y /
        (2 * G.totalWeight * (contextBridgeLeaves c x y : ℝ)) := by
  have edit : (c.fill (wrap Term.firstSelector x y)).SingleLeafEdit (c.fill (wrap Term.secondSelector x y)) :=
    c.singleLeafEdit ((Term.selector_leafEdit.left x).left y)
  have count : (c.fill (wrap Term.firstSelector x y)).leafChoices = 2 * contextBridgeLeaves c x y := by
    simp only [Term.leafChoices, Term.AppContext.fill_appCount, contextBridgeLeaves]
    have h := wrapped_leafChoices x y
    unfold Term.leafChoices at h
    omega
  have pos : 0 < (contextBridgeLeaves c x y : ℝ) := by
    exact_mod_cast (show 0 < contextBridgeLeaves c x y by unfold contextBridgeLeaves; omega)
  have hw : 0 ≤ G.contextWeight c * (G.weight x * G.weight y) := mul_nonneg (G.contextWeight_pos c).le (mul_nonneg (G.weight_pos x).le (G.weight_pos y).le)
  have rearrange (s₀ : Term) : G.contextWeight c * (G.selectorFactor s₀ * (G.weight x * G.weight y)) =
      G.selectorFactor s₀ * (G.contextWeight c * (G.weight x * G.weight y)) := by ring
  simp only [infiniteLeafFlow, infiniteMass, leafProposal, id_eq, ite_eq_left (Term.mem_leafNeighbors.mpr edit),
    count, Nat.cast_mul, Nat.cast_ofNat, G.weight_fill, G.weight_wrap, rearrange,
    min_div_div_right (G.totalWeight_pos critical).le, ← min_mul_of_nonneg _ _ hw, selectorFlowFactor]
  field_simp [pos.ne', (G.totalWeight_pos critical).ne']

/-- One shared-context selector edit gives this quantitative lower bound
on the complete countable quotient flow. -/
theorem infinite_sharedContext_flow_ge (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Term.AppContext) (x y : Term) :
    G.selectorFlowFactor * G.contextWeight c * G.weight x * G.weight y /
        (2 * G.totalWeight * (contextBridgeLeaves c x y : ℝ)) ≤
      G.infiniteQuotientFlow (Algebra.denote : Term → Observation.Behavior)
        (Algebra.denote (c.fill x)) (Algebra.denote (c.fill y)) := by
  rw [← G.infinite_sharedContext_witness_flow critical c x y]
  apply G.infiniteLeafFlow_le_infiniteQuotientFlow _ _ _ critical
  · exact Algebra.reduces_sound (c.reduces (Term.firstSelector_apply x y))
  · exact Algebra.reduces_sound (c.reduces (Term.secondSelector_apply x y))

/-- Relative to independent redraw of these two contextual representatives, the
witness lower bound has an inverse context-weight factor. -/
theorem infinite_sharedContext_redraw_bound (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Term.AppContext) (x y : Term) :
    (G.selectorFlowFactor * G.totalWeight / (2 * (contextBridgeLeaves c x y : ℝ) * G.contextWeight c)) *
        (G.infiniteMass (c.fill x) * G.infiniteMass (c.fill y)) ≤
      G.infiniteQuotientFlow (Algebra.denote : Term → Observation.Behavior)
        (Algebra.denote (c.fill x)) (Algebra.denote (c.fill y)) := by
  convert G.infinite_sharedContext_flow_ge critical c x y using 1
  simp only [infiniteMass, G.weight_fill]
  have h : 0 < (contextBridgeLeaves c x y : ℝ) := by
    exact_mod_cast (show 0 < contextBridgeLeaves c x y by unfold contextBridgeLeaves; omega)
  field_simp [h.ne', (G.contextWeight_pos c).ne', (G.totalWeight_pos critical).ne']

/-- Lower bounds on the conditional probabilities of extracting the two
chosen representatives turn the witness comparison into one against
independent redraw of the full semantic classes. -/
theorem infinite_sharedContext_class_redraw_bound (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Term.AppContext) (x y : Term) {left right : ℝ} (hright : 0 ≤ right)
    (leftMass : left * (G.infinitePrior (Algebra.denote : Term → Observation.Behavior)
        (Algebra.denote (c.fill x))).toReal ≤ G.infiniteMass (c.fill x))
    (rightMass : right * (G.infinitePrior (Algebra.denote : Term → Observation.Behavior)
        (Algebra.denote (c.fill y))).toReal ≤ G.infiniteMass (c.fill y)) :
    (G.selectorFlowFactor * G.totalWeight / (2 * (contextBridgeLeaves c x y : ℝ) * G.contextWeight c)) *
        (left * right * ((G.infinitePrior (Algebra.denote : Term → Observation.Behavior)
          (Algebra.denote (c.fill x))).toReal * (G.infinitePrior (Algebra.denote : Term → Observation.Behavior)
          (Algebra.denote (c.fill y))).toReal)) ≤
      G.infiniteQuotientFlow (Algebra.denote : Term → Observation.Behavior)
        (Algebra.denote (c.fill x)) (Algebra.denote (c.fill y)) := by
  let a := (G.infinitePrior (Algebra.denote : Term → Observation.Behavior) (Algebra.denote (c.fill x))).toReal
  let b := (G.infinitePrior (Algebra.denote : Term → Observation.Behavior) (Algebra.denote (c.fill y))).toReal
  have comp := mul_le_mul leftMass rightMass (mul_nonneg hright ENNReal.toReal_nonneg)
    (div_nonneg (G.weight_pos _).le (G.totalWeight_pos critical).le)
  have rearrange : left * right * (a * b) = (left * a) * (right * b) := by ring
  change _ * (left * right * (a * b)) ≤ _
  rw [rearrange]
  exact (mul_le_mul_of_nonneg_left comp
    (div_nonneg (mul_nonneg G.selectorFlowFactor_pos.le (G.totalWeight_pos critical).le)
      (mul_nonneg (by positivity) (G.contextWeight_pos c).le))).trans
    (G.infinite_sharedContext_redraw_bound critical c x y)

end Hstar.Diffusion.GrammarWeights
