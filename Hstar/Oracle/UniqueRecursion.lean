module

public import Hstar.Oracle.UniqueSeed
public import Hstar.Oracle.EnumeratedProjection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Uniqueness of recursion with arbitrary program values
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {α : Type} {A : DataPrograms α} {f : Completion} {R : α → α → Prop}

/-- The output at i depends monotonically only on the inputs along outgoing edges. -/
def Depends (A : DataPrograms α) (R : α → α → Prop) (f : Completion) :=
  ∀ x y i, (∀ j, R i j → app x (A.point j) ≤ app y (A.point j)) →
    app (app f x) (A.point i) ≤ app (app f y) (A.point i)

theorem Depends.compare (d : A.Depends R f) (w : WellFounded (fun j i => R i j))
    {x y : Completion}
    (hx : app A.restrict x ≤ app A.restrict (y ⊔ app f x))
    (hy : app A.restrict (app f y) ≤ app A.restrict y) :
    app A.restrict x ≤ app A.restrict y := by
  rw [restrict_order] at hx hy ⊢
  intro i
  apply w.induction i
  intro j ih
  have e := hx j
  rw [sup_app] at e
  exact e.trans (sup_le le_rfl ((d x y j ih).trans (hy j)))

theorem Depends.seeded (d : A.Depends R f) (w : WellFounded (fun j i => R i j)) :
    Seeded (comp A.restrict f) := by
  intro x y hx hy
  rw [comp_apply] at hx hy
  have a : app A.restrict x ≤ app A.restrict y := by
    apply d.compare w
    · rw [restrict_order]
      intro i
      have q := app_mono hx (le_refl (A.point i))
      rwa [sup_app,restrict_at,←sup_app] at q
    rw [restrict_order]
    intro i
    simpa only [restrict_at] using app_mono hy (le_refl (A.point i))
  exact hx.trans (sup_le le_rfl (((A.restrict_order _ _).mpr
    (fun i => d _ _ i fun j _ => (A.restrict_order _ _).mp a j)).trans hy))

theorem Depends.solve (d : A.Depends R f) (w : WellFounded (fun j i => R i j))
    {x : Completion} (hx : app A.restrict (app f x) = app A.restrict x) :
    app A.restrict x = app A.restrict (app Y f) := by
  have h : app A.restrict (app f (app Y f)) = app A.restrict (app Y f) := by
    rw [← UniqueFix.unfold]
  exact le_antisymm
    (d.compare w (hx.ge.trans (app_mono le_rfl le_sup_right)) h.le)
    (d.compare w (h.ge.trans (app_mono le_rfl le_sup_right)) hx.le)

theorem Depends.drop (d : A.Depends R f) (w : WellFounded (fun j i => R i j)) :
    app Y (comp A.restrict f) = app A.restrict (app Y f) := by
  symm
  apply (d.seeded w).unique.solve
  rw [comp_apply]
  conv_rhs => rw [UniqueFix.unfold]
  apply le_antisymm
  · rw [restrict_order]
    exact fun i => d _ _ i (fun j _ => (A.restrict_at _ _).le)
  rw [restrict_order]
  exact fun i => d _ _ i (fun j _ => (A.restrict_at _ _).ge)

end Hstar.Observation.Completion.DataPrograms
