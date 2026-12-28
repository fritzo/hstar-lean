module

public import Hstar.Oracle.PrincipalTypes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ChurchInduction
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder

/-! # Universal bounds from one-step actions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Principal

local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "C" => embed (Algebra.denote Term.c)

/-- A handler is allowed at bound x precisely when its step preserves x. -/
def Action (domain : Completion → Completion) (step : Completion) : Prop :=
  ∀ f x, f ≤ domain x ↔ app (app step f) x ≤ x

theorem fold {domain : Completion → Completion} {step : Completion}
    (h : Action domain step) :
    all (fun x => arr (domain x) x) = comp Y step := by
  apply identify
  intro p
  unfold Action at h
  simp only [all_iff, maps_iff, h]
  constructor
  · intro hp
    apply le_of_app_le
    intro f
    rw [comp_apply, ← Church.V_bot]
    exact hp _ f (map_closure_le _ _)
  intro hp x f hf
  exact (app_mono hp le_rfl).trans ((comp_apply _ _ _).le.trans (Y_le hf))

theorem iterate {domain : Completion → Completion} {step : Completion}
    (h : Action domain step) :
    all (fun x => arr (domain x) (arr x x)) = comp V step := by
  apply identify
  intro p
  unfold Action at h
  simp only [all_iff, maps_iff, h]
  constructor
  · intro hp
    apply le_of_app_le
    intro f
    rw [comp_apply]
    apply le_of_app_le
    intro z
    exact hp _ f (map_closure_le _ _) _ (le_closure _ _)
  intro hp x f hf z hz
  have he := app_mono hp (le_refl f)
  rw [comp_apply] at he
  exact (app_mono he le_rfl).trans (closure_le hz hf)

/-- Apply the handler to a covariantly computed input. -/
theorem action_arg (g : Completion) :
    Action (fun x => arr (app g x) x) (app (app C (embed (Algebra.denote .b))) g) := by
  intro f x
  rw [arr_iff, tran_apply]
  change _ ↔ app (comp f g) x ≤ x
  rw [comp_apply]

/-- A parameter independent of the recursion variable can be curried. -/
theorem action_param {domain : Completion → Completion} {step : Completion}
    (h : Action domain step) (a : Completion) :
    Action (fun x => arr a (domain x)) (comp step (app (app C I) a)) := by
  intro f x
  rw [arr_iff, comp_apply, tran_apply, identity_apply, h]

theorem action_endo : Action (fun x => arr x x) I := by
  intro f x
  rw [identity_apply, arr_iff]

theorem lists (a : Completion) :
    all (fun x => arr (arr a (arr x x)) (arr x x)) = comp V (app (app C I) a) := by
  apply iterate
  intro f x
  rw [arr_iff, arr_iff, tran_apply, identity_apply]

theorem action_tree : Action (fun x => arr x (arr x x)) (embed (Algebra.denote .w)) := by
  intro f x
  rw [copy_apply, arr_iff, arr_iff]

theorem trees : all (fun x => arr (arr x (arr x x)) (arr x x)) =
    comp V (embed (Algebra.denote .w)) := iterate action_tree

end Hstar.Observation.Completion.Principal
