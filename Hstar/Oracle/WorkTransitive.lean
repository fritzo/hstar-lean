module

public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure

/-! # Two closures of programs that preserve all fixed points
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Saturate
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app

def left (f : Completion) := (V ▹ f) ◆ f
def right (f : Completion) := f ◆ (V ▹ f)

variable {f g : Completion}

theorem lower (f : Completion) : f ≤ left f := by
  apply le_of_app_le
  intro x
  rw [left,comp_apply]
  exact le_closure _ _

theorem middle (f : Completion) : left f ≤ right f := closure_commute le_rfl

theorem upper (f : Completion) : right f ≤ V ▹ f := by
  apply le_of_app_le
  intro x
  rw [right,comp_apply]
  exact map_closure_le _ _

theorem between (a : f ≤ g) (b : g ≤ right f) :
    (∀ x, g ▹ x ≤ x ↔ f ▹ x ≤ x) ∧ (∀ x, g ▹ x = x ↔ f ▹ x = x) := by
  have h (x) (t : f ▹ x ≤ x) : g ▹ x = f ▹ x := by
    have j := app_mono b (le_refl x)
    rw [right,comp_apply,closure_fixed t] at j
    exact le_antisymm j (app_mono a le_rfl)
  exact ⟨fun x => ⟨fun t => (app_mono a le_rfl).trans t,fun t => (h x t).le.trans t⟩,
    fun x => ⟨fun t => (h x ((app_mono a le_rfl).trans t.le)).symm.trans t,
      fun t => (h x t.le).trans t⟩⟩

theorem same (a : f ≤ g) (b : g ≤ right f) :
    V ▹ g = V ▹ f ∧ Y ▹ g = Y ▹ f ∧ (UniqueFix g ↔ UniqueFix f) := by
  obtain ⟨h,k⟩ := between a b
  refine ⟨le_antisymm ?_ (app_mono le_rfl a),
    le_antisymm (Y_le ((h _).mpr (UniqueFix.unfold f).ge)) (app_mono le_rfl a),?_⟩
  · exact le_of_app_le fun x => closure_le (le_closure f x) ((h _).mpr (map_closure_le _ _))
  simp only [UniqueFix.iff_fixed,k]

theorem left_iff : left f = f ↔ f ◆ f ≤ f := by
  constructor
  · intro i
    apply le_of_app_le
    intro x
    have t := map_closure_le f (f ▹ x)
    rw [← comp_apply (V ▹ f),show (V ▹ f) ◆ f = f from i] at t
    rwa [comp_apply]
  intro i
  apply ext_app
  intro x
  rw [left,comp_apply]
  exact closure_fixed ((comp_apply ..).ge.trans (app_mono i le_rfl))

theorem right_iff : right f = f ↔ f ◆ (I ⊔ f) ≤ f := by
  constructor
  · intro i
    have t : I ⊔ f ≤ V ▹ f := sup_le
      (le_of_app_le fun x => (identity_apply x).le.trans (le_closure f x))
      ((lower f).trans ((middle f).trans (upper f)))
    exact (comp_mono le_rfl t).trans_eq i
  intro i
  apply le_antisymm _ ((lower f).trans (middle f))
  apply le_of_app_le
  intro x
  have k := app_mono i (le_refl x)
  rw [comp_apply,sup_app,identity_apply] at k
  rw [right,comp_apply]
  exact (app_mono le_rfl (closure_le le_sup_left (k.trans le_sup_right))).trans k

theorem right_idem (f : Completion) : right (right f) = right f := by
  have e := (same ((lower f).trans (middle f)) le_rfl).1
  apply ext_app
  intro x
  rw [right,e,comp_apply,right,comp_apply,comp_apply,closure_fixed (map_closure_le _ _)]

theorem left_idem (f : Completion) : left (left f) = left f := by
  have e := (same (lower f) (middle f)).1
  apply ext_app
  intro x
  rw [left,e,comp_apply,left,comp_apply,closure_fixed (map_closure_le _ _)]

end Saturate

end Hstar.Observation.Completion.Reflection.Work
