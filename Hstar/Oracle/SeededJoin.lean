module

public import Hstar.Oracle.UniqueSeed
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.UniqueProjection

/-! # Eliminating a recursive variable and propagating uniqueness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Seeded
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {f g : Completion}

theorem constant (a : Completion) : Seeded (app K a) := by
  intro x y hx hy
  rw [k_apply] at hx hy
  exact hx.trans (sup_le le_rfl hy)

theorem add (s : Seeded f) (a : Completion) : Seeded (app K a ⊔ f) := by
  intro x y hx hy
  rw [sup_app,k_apply] at hx hy
  rw [← sup_assoc, sup_eq_left.mpr (le_sup_left.trans hy)] at hx
  exact s hx (le_sup_right.trans hy)

theorem iff_eliminate : Seeded f ↔
    ∀ g, UniqueFix (comp (app V f) g) → UniqueFix (f ⊔ g) := by
  refine ⟨fun s _ => s.eliminate.mpr,fun h => iff_unique.mpr fun a => ?_⟩
  rw [sup_comm]
  apply h
  have e : comp (app V f) (app K a) = app K (app (app V f) a) := by
    apply ext_app
    intro x
    rw [comp_apply,k_apply,k_apply]
  rw [e]
  exact UniqueFix.constant _

/-- Rotation across a join-preserving readout. -/
theorem rotate (s : Seeded (comp f g)) (h : ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y) :
    Seeded (comp g f) := by
  intro x y hx hy
  rw [comp_apply] at hx hy
  have a := app_mono (le_refl f) hx
  rw [h] at a
  have b : app f x ≤ app f y :=
    s (by rw [comp_apply]; exact a) (by rw [comp_apply]; exact app_mono le_rfl hy)
  exact hx.trans (sup_le le_rfl ((app_mono le_rfl b).trans hy))

theorem join (s : Seeded f) (t : Seeded g)
    (d : ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y)
    (e : comp f g ≤ comp g (app V (f ⊔ g))) : Seeded (f ⊔ g) := by
  intro x y hx hy
  let z := app (app V (f ⊔ g)) (x ⊔ y)
  have k : app (f ⊔ g) z ≤ z := map_closure_le _ _
  have yz : y ≤ z := le_sup_right.trans (le_closure _ _)
  have xz : x ≤ z := le_sup_left.trans (le_closure _ _)
  have a : app f (app g z) ≤ app g z := by
    have b := app_mono e (le_refl z)
    rwa [comp_apply,comp_apply,closure_fixed k] at b
  rw [sup_app,sup_le_iff] at hy k
  have c : app f (y ⊔ app g z) ≤ y ⊔ app g z := by
    rw [d]
    exact sup_le_sup hy.1 a
  have b : x ≤ y ⊔ app g z := by
    rw [sup_app,sup_comm (app f x),←sup_assoc] at hx
    exact s (hx.trans (sup_le_sup (sup_le_sup le_rfl (app_mono le_rfl xz)) le_rfl)) c
  have j : z ≤ y ⊔ app g z := closure_le (sup_le b le_sup_left) (by
    rw [sup_app]
    exact sup_le c ((app_mono le_rfl (sup_le yz k.2)).trans le_sup_right))
  exact xz.trans (t j hy.2)

end Hstar.Observation.Completion.Seeded
