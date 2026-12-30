module

public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Unique fixed points on completed programs

The test compares any postfixed point with any prefixed point.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

def UniqueFix (f : Completion) :=
  ∀ ⦃x y⦄, x ≤ app f x → app f y ≤ y → x ≤ y

namespace UniqueFix
variable {f g h x y : Completion}

theorem unfold (f : Completion) : app Y f = app f (app Y f) := by
  approximate_completion
  simp only [Behavior.leastFixedPoint_apply]
  exact Behavior.fixed_unfold _

theorem upper (u : UniqueFix f) (hx : x ≤ app f x) : x ≤ app Y f :=
  u hx (unfold f).ge

theorem solve (u : UniqueFix f) (hx : app f x = x) : x = app Y f :=
  le_antisymm (u.upper hx.ge) (Y_le hx.le)

theorem iff_upper : UniqueFix f ↔ ∀ x, x ≤ app f x → x ≤ app Y f :=
  ⟨fun u _ h => u.upper h,fun b _ _ h k => (b _ h).trans (Y_le k)⟩

theorem extend (hx : x ≤ app f x) : app f (app (app V f) x) = app (app V f) x := by
  have b := map_closure_le f x
  exact le_antisymm b (closure_le (hx.trans (app_mono le_rfl (le_closure f x)))
    (app_mono le_rfl b))

theorem iff_fixed : UniqueFix f ↔ ∃! x, app f x = x := by
  constructor
  · exact fun u => ⟨_,(unfold f).symm,fun _ b => u.solve b⟩
  rintro ⟨z,_,e⟩
  apply iff_upper.mpr
  intro x hx
  exact (le_closure f x).trans_eq ((e _ (extend hx)).trans (e _ (unfold f).symm).symm)

theorem not_iff : ¬ UniqueFix f ↔ ∃ x, x ≤ app f x ∧ ¬ x ≤ app Y f := by
  rw [iff_upper,not_forall]
  exact exists_congr fun _ => Classical.not_imp

theorem fusion_le (u : UniqueFix g) (b : comp h f ≤ comp g h) :
    app h (app Y f) ≤ app Y g := by
  have e := app_mono b (le_refl (app Y f))
  rw [comp_apply,comp_apply,← unfold] at e
  exact u.upper e

theorem fusion (u : UniqueFix g) (b : comp h f = comp g h) :
    app h (app Y f) = app Y g := by
  apply u.solve
  rw [← comp_apply,← b,comp_apply,← unfold]

theorem commutes (u : UniqueFix f) (b : comp g f = comp f g) :
    app g (app Y f) = app Y f := u.fusion b

theorem coincide (u : UniqueFix f) (v : UniqueFix g) (b : comp g f = comp f g) :
    app Y f = app Y g := v.solve (u.commutes b)

theorem iff_commutes : UniqueFix f ↔
    ∀ g, comp g f = comp f g → app g (app Y f) = app Y f := by
  refine ⟨fun u _ e => u.commutes e,fun h => iff_fixed.mpr ⟨_,(unfold f).symm,?_⟩⟩
  intro x e
  have b : comp (app K x) f = comp f (app K x) := by
    apply ext_app
    intro z
    rw [comp_apply,comp_apply,k_apply,k_apply,e]
  simpa only [k_apply] using h _ b

theorem rotate (u : UniqueFix (comp f g)) : UniqueFix (comp g f) := by
  intro x y hx hy
  rw [comp_apply] at hx hy
  have b : app f x ≤ app f y :=
    u (by rw [comp_apply]; exact app_mono le_rfl hx)
      (by rw [comp_apply]; exact app_mono le_rfl hy)
  exact hx.trans ((app_mono le_rfl b).trans hy)

theorem square : UniqueFix (comp f f) ↔ UniqueFix f := by
  constructor
  · intro u x y hx hy
    exact u (by rw [comp_apply]; exact hx.trans (app_mono le_rfl hx))
      (by rw [comp_apply]; exact (app_mono le_rfl hy).trans hy)
  intro u
  apply iff_fixed.mpr
  refine ⟨app Y f,by dsimp only; rw [comp_apply,← unfold,← unfold],?_⟩
  intro x hx
  rw [comp_apply] at hx
  have b : x ⊔ app f x ≤ app f (x ⊔ app f x) :=
    sup_le (hx.ge.trans (app_mono le_rfl le_sup_right)) (app_mono le_rfl le_sup_left)
  have k : app Y f ≤ x := by
    have i : app f (x ⊓ app f x) ≤ x ⊓ app f x :=
      le_inf ((app_mono le_rfl inf_le_right).trans hx.le) (app_mono le_rfl inf_le_left)
    exact (Y_le i).trans inf_le_left
  exact le_antisymm (le_sup_left.trans (u.upper b)) k

end UniqueFix
end Hstar.Observation.Completion
