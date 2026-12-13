module

public import Hstar.A.CompletedPairs
public import Hstar.TypeClosure
public import Hstar.TypeIntersection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Mathlib.Order.CompleteLattice.Basic

/-! # Least closures on arbitrary completed arguments -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "M" => embed (Algebra.denote Term.closureFixedPoint)

theorem le_closure (a x : Completion) : x ≤ app (app V a) x := by
  approximate_completion
  exact Behavior.le_closure _ _

theorem map_closure_le (a x : Completion) : app a (app (app V a) x) ≤ app (app V a) x := by
  approximate_completion
  exact Behavior.map_closure_le _ _

theorem closure_le {a x y : Completion} (hx : x ≤ y) (hy : app a y ≤ y) :
    app (app V a) x ≤ y := by
  rw [app_app_embed]
  refine iSup_le fun f => iSup_le fun b => ?_
  change embed (Behavior.app (Behavior.closure _) _) ≤ y
  rw [Behavior.closure_apply, embed_fixed_le_iff]
  intro n
  induction n with
  | zero => exact embed_bot_le _
  | succ _ ih =>
    rw [Behavior.unfold, Behavior.closureBody_apply, embed_sup]
    exact sup_le (b.property.trans hx) ((embed_app_le f.property ih).trans hy)

theorem closure_fixed {a x : Completion} (h : app a x ≤ x) : app (app V a) x = x :=
  le_antisymm (closure_le le_rfl h) (le_closure a x)

theorem extensive {a : Completion} (h : app V a = a) (x : Completion) : x ≤ app a x :=
  (le_closure a x).trans (app_mono h.le le_rfl)

theorem idempotent {a : Completion} (h : app V a = a) (x : Completion) :
    app a (app a x) = app a x := by
  have he := map_closure_le a x
  rw [h] at he
  exact le_antisymm he (extensive h _)

theorem closure_of_extensive {a : Completion} (he : ∀ x, x ≤ app a x)
    (hi : ∀ x, app a (app a x) ≤ app a x) : app V a = a := by
  apply ext_app
  intro x
  exact le_antisymm (closure_le (he x) (hi x))
    ((app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _))

theorem closure_of_comp {x : Completion} (h : I ≤ x) (hc : comp x x = x) : x = app V x := by
  symm
  apply closure_of_extensive
  · intro a
    exact (identity_apply _).ge.trans (app_mono h le_rfl)
  · intro a
    rw [← comp_apply, hc]

theorem intersection_apply (a b : Completion) : app (app P a) b = app V (a ⊔ b) := by
  approximate_completion
  exact Behavior.intersection_apply _ _

theorem intersection_strict {a b : Completion} (ha : app a BOT = BOT) (hb : app b BOT = BOT) :
    app (app (app P a) b) BOT = BOT := by
  rw [intersection_apply]
  apply closure_fixed
  rw [sup_app, ha, hb, sup_idem]

theorem absorb_left {a b : Completion} (ha : app V a = a) (hb : app V b = b) (h : b ≤ a) :
    comp a b = a := by
  apply ext_app
  intro x
  rw [comp_apply]
  exact le_antisymm ((app_mono le_rfl (app_mono h le_rfl)).trans_eq (idempotent ha _))
    (app_mono le_rfl (extensive hb _))

theorem absorb_right {a b : Completion} (ha : app V a = a) (hb : app V b = b) (h : b ≤ a) :
    comp b a = a := by
  apply ext_app
  intro x
  rw [comp_apply]
  exact le_antisymm ((app_mono h le_rfl).trans_eq (idempotent ha _)) (extensive hb _)

theorem comp_intersection {a b : Completion} (ha : app V a = a) (hb : app V b = b)
    (h : comp b a ≤ comp a b) : comp a b = app (app P a) b := by
  rw [intersection_apply]
  apply ext_app
  intro x
  rw [comp_apply]
  have hm := map_closure_le (a ⊔ b) x
  rw [sup_app] at hm
  obtain ⟨hl, hr⟩ := sup_le_iff.mp hm
  refine le_antisymm ((app_mono le_rfl ((app_mono le_rfl (le_closure _ _)).trans hr)).trans hl)
    (closure_le ((extensive hb _).trans (extensive ha _)) ?_)
  rw [sup_app, idempotent ha]
  have hh := app_mono h (le_refl (app b x))
  rw [comp_apply, comp_apply, idempotent hb] at hh
  exact sup_le le_rfl hh

theorem closure_commute {f a : Completion} (h : comp f a ≤ comp a f) :
    comp (app V f) a ≤ comp a (app V f) := by
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply]
  have hh := app_mono h (le_refl (app (app V f) x))
  rw [comp_apply, comp_apply] at hh
  exact closure_le (app_mono le_rfl (le_closure _ _))
    (hh.trans (app_mono le_rfl (map_closure_le _ _)))

theorem mu_eq (f : Completion) : app M f = app Y (comp V f) := by
  approximate_completion
  rw [TypeConstruction.closureFixedPoint_apply, Behavior.leastFixedPoint_apply]
  rfl

theorem mu_le {f t : Completion} (ht : app V t = t) (h : app f t ≤ t) : app M f ≤ t := by
  rw [mu_eq]
  apply Y_le
  rw [comp_apply]
  exact (app_mono le_rfl h).trans_eq ht

theorem mu_unfold (f : Completion) : app M f = app V (app f (app M f)) := by
  approximate_completion
  simp only [TypeConstruction.closureFixedPoint_apply]
  exact TypeConstruction.closedFixedPoint_unfold _

theorem mu_closed (f : Completion) : app V (app M f) = app M f := by
  approximate_completion
  rw [TypeConstruction.closureFixedPoint_apply]
  exact TypeConstruction.isClosure_closedFixedPoint _

end Hstar.Observation.Completion
