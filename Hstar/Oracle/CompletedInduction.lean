module

public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Mathlib.Order.CompleteLattice.Basic

/-! # Finite approximations to applications of completed fixed points -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)

def iter (f : Completion) : Nat → Completion
  | 0 => BOT
  | n + 1 => app f (iter f n)

theorem iter_le (f : Completion) (n : Nat) : iter f n ≤ app Y f := by
  have he : app Y f = app f (app Y f) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  induction n with
  | zero => exact embed_bot_le _
  | succ _ ih => exact (app_mono le_rfl ih).trans_eq he.symm

theorem app_Y_le {a f z : Completion} (h : ∀ n, app a (iter f n) ≤ z) :
    app a (app Y f) ≤ z := by
  rw [app_right, ← iSup_embed_below a, app_iSup_embed _ _ (below_directed _) (by
    intro i j
    obtain ⟨k, hi, hj⟩ := below_directed f i j
    exact ⟨k, Behavior.app_mono le_rfl hi, Behavior.app_mono le_rfl hj⟩)]
  refine iSup_le fun t => iSup_le fun b => ?_
  rw [Behavior.leastFixedPoint_apply]
  have hm : Monotone (Behavior.unfold b.val) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact _root_.bot_le
    | succ _ ih => exact Behavior.app_mono le_rfl ih
  have hd : Directed (· ≤ ·) (Behavior.unfold b.val) :=
    fun i j => ⟨max i j, hm (le_max_left ..), hm (le_max_right ..)⟩
  refine (embed_app_le_iSup hd t.val (embed_fixed _).le).trans (iSup_le fun n => ?_)
  refine (embed_app_le t.property ?_).trans (h n)
  induction n with
  | zero => exact le_rfl
  | succ _ ih => exact embed_app_le b.property ih

theorem fixed_closed {t f : Completion} (ht : app V t = t) (hb : app t BOT = BOT)
    (hs : comp t (comp f t) ≤ comp f t) : app t (app Y f) = app Y f := by
  refine le_antisymm (app_Y_le fun n => ?_) (extensive ht _)
  refine le_trans ?_ (iter_le f n)
  suffices h : app t (iter f n) = iter f n from h.le
  induction n with
  | zero => exact hb
  | succ n ih =>
    have h := app_mono hs (le_refl (iter f n))
    simp only [comp_apply, ih] at h
    exact le_antisymm h (extensive ht _)

theorem closure_commute_left {a f : Completion}
    (ha : ∀ x y, app a (x ⊔ y) = app a x ⊔ app a y) (h : comp a f ≤ comp f a) :
    comp a (app V f) ≤ comp (app V f) a := by
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply]
  let step := comp (app (embed (Algebra.denote .j)) x) f
  have he : app (app V f) x = app Y step := by
    unfold step
    approximate_completion
    rw [Behavior.leastFixedPoint_apply]
    exact Behavior.closure_apply _ _
  have hs (y) : app step y = x ⊔ app f y := by
    unfold step
    rw [comp_apply]
    approximate_completion
    exact Behavior.j_apply _ _
  rw [he]
  apply app_Y_le
  intro n
  induction n with
  | zero => exact (app_mono le_rfl (embed_bot_le _)).trans (le_closure _ _)
  | succ n ih =>
    rw [iter, hs, ha]
    have hh := app_mono h (le_refl (iter step n))
    rw [comp_apply, comp_apply] at hh
    exact sup_le (le_closure _ _) (hh.trans ((app_mono le_rfl ih).trans (map_closure_le _ _)))

end Hstar.Observation.Completion
