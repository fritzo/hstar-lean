module

import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.UniqueFix

/-! # Uniqueness after adjoining an arbitrary seed
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- Any postfixed point with an external seed lies below every
invariant upper bound of the seed. -/
def Seeded (f : Completion) :=
  ∀ ⦃x y⦄, x ≤ y ⊔ app f x → app f y ≤ y → x ≤ y

namespace Seeded
variable {f g : Completion}

theorem iff_unique : Seeded f ↔ ∀ a, UniqueFix (app K a ⊔ f) := by
  constructor
  · intro s a x y hx hy
    rw [sup_app,k_apply] at hx hy
    exact s (hx.trans (sup_le_sup (le_sup_left.trans hy) le_rfl)) (le_sup_right.trans hy)
  intro h x y hx hy
  exact h y (by rw [sup_app,k_apply]; exact hx)
    (by rw [sup_app,k_apply]; exact sup_le le_rfl hy)

theorem unique (s : Seeded f) : UniqueFix f :=
  fun _ _ hx hy => s (hx.trans le_sup_right) hy

theorem bound (s : Seeded f) {x a : Completion} (hx : x ≤ a ⊔ app f x) :
    x ≤ app (app V f) a :=
  s (hx.trans (sup_le_sup (le_closure _ _) le_rfl)) (map_closure_le _ _)

theorem step (f x : Completion) :
    app (app V f) x ≤ x ⊔ app f (app (app V f) x) :=
  closure_le le_sup_left
    ((app_mono le_rfl (sup_le (le_closure _ _) (map_closure_le _ _))).trans le_sup_right)

end Seeded

variable {f g : Completion}

theorem UniqueFix.nest (u : UniqueFix (f ⊔ g)) :
    UniqueFix (comp (app V f) g) := by
  intro x y hx hy
  rw [comp_apply] at hx hy
  have e : app (app V f) (app g x) ≤ app (f ⊔ g) (app (app V f) (app g x)) := by
    rw [sup_app,sup_comm]
    exact (Seeded.step _ _).trans (sup_le_sup (app_mono le_rfl hx) le_rfl)
  have k := u e (y := app (app V f) (app g y)) (by
    rw [sup_app]
    exact sup_le (map_closure_le _ _)
      ((app_mono le_rfl hy).trans (le_closure _ _)))
  exact hx.trans (k.trans hy)

namespace Seeded

theorem eliminate (s : Seeded f) : UniqueFix (f ⊔ g) ↔ UniqueFix (comp (app V f) g) := by
  refine ⟨UniqueFix.nest,?_⟩
  intro u x y hx hy
  rw [sup_app,sup_comm] at hx
  rw [sup_app,sup_le_iff] at hy
  exact u (by rw [comp_apply]; exact s.bound hx)
    (by rw [comp_apply]; exact closure_le hy.2 hy.1)

theorem quasi (s : Seeded f) (u : UniqueFix g)
    (e : comp f g ≤ comp g (app V (f ⊔ g))) : UniqueFix (f ⊔ g) := by
  intro x y hx hy
  let z := app (app V (f ⊔ g)) x
  have k : app (f ⊔ g) z ≤ z := map_closure_le _ _
  have a : app f (app g z) ≤ app g z := by
    have b := app_mono e (le_refl z)
    rwa [comp_apply,comp_apply,closure_fixed k] at b
  have b : x ≤ app g z := by
    rw [sup_app,sup_comm] at hx
    exact s (hx.trans (sup_le_sup (app_mono le_rfl (le_closure _ _)) le_rfl)) a
  rw [sup_app,sup_le_iff] at k hy
  have c : z ≤ app g z := closure_le b (by
    rw [sup_app]
    exact sup_le a (app_mono le_rfl k.2))
  exact (le_closure _ _).trans (u c hy.2)

theorem commute (s : Seeded f) (u : UniqueFix g) (e : comp f g ≤ comp g f) :
    UniqueFix (f ⊔ g) := by
  apply s.quasi u
  apply e.trans
  apply comp_mono le_rfl
  apply le_of_app_le
  intro x
  have k := map_closure_le (f ⊔ g) x
  rw [sup_app] at k
  exact (app_mono le_rfl (le_closure _ _)).trans (le_sup_left.trans k)

end Seeded

namespace UniqueFix

theorem product_bound (u : UniqueFix f) (h : comp g f ≤ comp f g)
    {x : Completion} (hx : x ≤ app (comp f g) x) : x ≤ app Y f := by
  rw [comp_apply] at hx
  let z := app (app V g) x
  have e : app g (app f z) ≤ app f z := by
    have t := app_mono h (le_refl z)
    rw [comp_apply,comp_apply] at t
    exact t.trans (app_mono le_rfl (map_closure_le _ _))
  have k : z ≤ app f z := closure_le (hx.trans
    (app_mono le_rfl ((app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)))) e
  exact (le_closure _ _).trans (u.upper k)

theorem compose (u : UniqueFix f) (h : comp g f = comp f g) : UniqueFix (comp f g) := by
  apply iff_upper.mpr
  intro x hx
  apply (u.product_bound h.le hx).trans
  let z := app Y (comp f g)
  have e : z = app f (app g z) := (unfold _).trans (comp_apply _ _ _)
  have k : z ≤ app g z := by
    apply Y_le
    rw [comp_apply,← comp_apply f g,← h,comp_apply,← e]
  exact Y_le ((app_mono le_rfl k).trans e.ge)

end UniqueFix
end Hstar.Observation.Completion
