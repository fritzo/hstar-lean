module

public import Hstar.Oracle.WorkTransitiveTerms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure

/-! # Absorption, unfolding and sliding for closures of recursion bodies
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Saturate
open DataTerms (value value_app value_comp)
local notation "v(" x ")" => value x
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app

theorem unfold (f : Completion) : V ▹ f = I ⊔ right f := by
  apply ext_app
  intro x
  rw [sup_app,identity_apply,right,comp_apply]
  have h := map_closure_le f x
  have k := le_closure f x
  exact le_antisymm (closure_le le_sup_left
    ((app_mono le_rfl (sup_le k h)).trans le_sup_right)) (sup_le k h)

theorem greatest {f g : Completion} (h : ∀ x, f ▹ x ≤ x → g ▹ x = f ▹ x) :
    g ≤ right f := by
  apply le_of_app_le
  intro x
  rw [right,comp_apply,← h _ (map_closure_le f x)]
  exact app_mono le_rfl (le_closure _ _)

theorem interval {f g : Completion} (a : f ≤ g) :
    g ≤ right f ↔ ∀ x, f ▹ x ≤ x → g ▹ x = f ▹ x := by
  refine ⟨fun b x k => ?_,greatest⟩
  have t := app_mono b (le_refl x)
  rw [right,comp_apply,closure_fixed k] at t
  exact le_antisymm t (app_mono a le_rfl)

theorem star (f : Completion) : V ▹ (V ▹ f) = V ▹ f :=
  closure_of_extensive (le_closure f) (fun _ => (closure_fixed (map_closure_le _ _)).le)

theorem absorb :
    v(r) ◆ v(l) = v(r) ∧ v(l) ◆ v(r) = v(r) ∧
    V ◆ v(r) = V ∧ v(r) ◆ V = V ∧ V ◆ v(l) = V ∧ v(l) ◆ V = V := by
  obtain ⟨a,b,h,k⟩ := operators
  have t := closure_of_extensive (fun f => (lower f).trans ((middle f).trans (upper f)))
    (fun f => (star f).le)
  exact ⟨absorb_left b a h,absorb_right b a h,absorb_left t b k,absorb_right t b k,
    absorb_left t a (h.trans k),absorb_right t a (h.trans k)⟩

theorem least : Y ◆ v(l) = Y ∧ Y ◆ v(r) = Y := by
  constructor
  · apply ext_app
    intro f
    rw [comp_apply,l_apply]
    exact (same (lower f) (middle f)).2.1
  apply ext_app
  intro f
  rw [comp_apply,r_apply]
  exact (same ((lower f).trans (middle f)) le_rfl).2.1

theorem slide {f g h : Completion} (i : f ◆ h ≤ h ◆ g) :
    left f ◆ h ≤ h ◆ left g ∧ right f ◆ h ≤ h ◆ right g := by
  have e : (V ▹ f) ◆ h ≤ h ◆ (V ▹ g) := by
    apply le_of_app_le
    intro x
    have j := app_mono i (le_refl (V ▹ g ▹ x))
    rw [comp_apply,comp_apply] at j ⊢
    exact closure_le (app_mono le_rfl (le_closure _ _))
      (j.trans (app_mono le_rfl (map_closure_le _ _)))
  have step {a b c d : Completion} (p : a ◆ h ≤ h ◆ b) (q : c ◆ h ≤ h ◆ d) :
      (a ◆ c) ◆ h ≤ h ◆ b ◆ d := by
    apply le_of_app_le
    intro x
    have m := app_mono p (le_refl (d ▹ x))
    have n := app_mono q (le_refl x)
    simp only [comp_apply] at m n ⊢
    exact (app_mono le_rfl n).trans m
  exact ⟨step e i,step i e⟩

theorem rotate (f g : Completion) :
    left (f ◆ g) ◆ f ≤ f ◆ left (g ◆ f) ∧ right (f ◆ g) ◆ f ≤ f ◆ right (g ◆ f) := by
  apply slide
  apply le_of_app_le
  intro x
  simp only [comp_apply,le_refl]

end Saturate

end Hstar.Observation.Completion.Reflection.Work
