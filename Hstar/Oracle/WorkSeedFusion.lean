module

public import Hstar.Oracle.WorkSupportMask
import Hstar.Oracle.WorkFusion
import Hstar.Oracle.CombinedInduction
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Unconditional laws for recursion with a seed and an observation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace SeedFusion
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "J" => Completion.embed (Algebra.denote Term.j)
local notation "S" => Completion.embed (Algebra.denote Term.s)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app

theorem seed (f x : Completion) : V ▹ f ▹ x = Y ▹ (J ▹ x ◆ f) := by
  apply le_antisymm
  · have h := (UniqueFix.unfold (J ▹ x ◆ f)).ge
    rw [comp_apply,j_apply,sup_le_iff] at h
    exact closure_le h.1 h.2
  apply Y_le
  rw [comp_apply,j_apply]
  exact sup_le (le_closure ..) (map_closure_le ..)

theorem rotate (r g x : Completion) :
    r ▹ (V ▹ (g ◆ r) ▹ x) = Y ▹ (r ◆ J ▹ x ◆ g) := by
  rw [seed]
  symm
  apply Fusion.equality
  apply ext_app
  intro z
  simp only [comp_apply]

theorem observe (r g x : Completion) :
    V ▹ (r ◆ g) ▹ (r ▹ x) ≤ r ▹ (V ▹ (g ◆ r) ▹ x) := by
  apply closure_le (app_mono le_rfl (le_closure ..))
  rw [comp_apply,← comp_apply g r]
  exact app_mono le_rfl (map_closure_le ..)

theorem split (f g x : Completion) :
    V ▹ (f ⊔ g) ▹ x = Y ▹ (V ▹ f ◆ J ▹ x ◆ g) := by
  rw [seed,← Y_sup]
  congr 1
  apply ext_app
  intro z
  simp only [comp_apply,j_apply,sup_app]
  exact sup_left_comm ..

theorem warm (f g x y : Completion) :
    V ▹ (f ⊔ g) ▹ (x ⊔ y) = V ▹ (f ⊔ g) ▹ (V ▹ f ▹ x ⊔ V ▹ g ▹ y) := by
  refine le_antisymm (app_mono le_rfl (sup_le_sup (le_closure ..) (le_closure ..))) ?_
  have h := map_closure_le (f ⊔ g) (x ⊔ y)
  have k := le_closure (f ⊔ g) (x ⊔ y)
  rw [sup_app,sup_le_iff] at h
  rw [sup_le_iff] at k
  exact closure_le (sup_le (closure_le k.1 h.1) (closure_le k.2 h.2)) (map_closure_le ..)

open Support (mask detect)

theorem reindex (p g h : Completion) :
    mask (p ◆ h) ▹ (g ◆ h) = (mask p ▹ g) ◆ h := by
  apply ext_app
  intro z
  simp only [mask,detect,j_apply,sup_app,comp_apply]

theorem masked (p f x : Completion) :
    mask p ▹ (V ▹ (S ▹ f) ▹ x) = V ▹ (S ▹ f) ▹ (mask p ▹ x) := by
  have ext (z : Completion) : z ≤ mask p ▹ z := by rw [mask,j_apply]; exact le_sup_right
  apply le_antisymm
  · have h := le_closure (S ▹ f) (mask p ▹ x)
    simp only [mask,j_apply] at h ⊢
    exact sup_le (le_sup_left.trans h) (app_mono le_rfl le_sup_right)
  refine closure_le (app_mono le_rfl (le_closure ..)) ?_
  refine le_trans (ext _) ?_
  rw [show ∀ z, mask p ▹ (S ▹ f ▹ (mask p ▹ z)) = mask p ▹ (S ▹ f ▹ z) from
    (Samples.masked p).subst f]
  exact app_mono le_rfl (map_closure_le ..)

end SeedFusion

end Hstar.Observation.Completion.Reflection.Work
