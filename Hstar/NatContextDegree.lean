module

import Hstar.SelectionData
public import Hstar.ObservationBound
public import Hstar.TestableNat
import Hstar.NatDegree
import Hstar.ProductDegree

/-! # Observation bounds for Scott naturals -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

theorem natType_inr_join (u v : Behavior) :
    app natType (inr u ⊔ inr v) = inr (app natType (u ⊔ v)) := by
  have hc := natType_isClosure
  apply le_antisymm
  · refine close_le_of_fixed ((natType_fixed_iff _).mpr (.inr (.inr (.inr
      ⟨_, rfl, hc.idempotent _⟩)))) ?_
    exact sup_le (app_mono le_rfl (le_sup_left.trans (hc.extensive _)))
      (app_mono le_rfl (le_sup_right.trans (hc.extensive _)))
  have hl := hc.extensive (inr u ⊔ inr v)
  have he := app_mono (app_mono (le_sup_left.trans hl) (le_refl (⊥ : Behavior))) (le_refl TOP)
  rw [inr_apply, top_apply] at he
  rcases (natType_fixed_iff _).mp (hc.idempotent (inr u ⊔ inr v)) with e | e | e | ⟨w, e, hw⟩
  · exact _root_.le_top.trans_eq e.symm
  · simp [e, bot_apply] at he
  · simp [e, k_apply] at he
  rw [e] at hl ⊢
  exact app_mono le_rfl (close_le_of_fixed hw (sup_le
    (SelectionBound.inr_reflect _ _ (le_sup_left.trans hl))
    (SelectionBound.inr_reflect _ _ (le_sup_right.trans hl))))

theorem natType_mixed (u : Behavior) : app natType (K ⊔ inr u) = TOP := by
  have hx := natType_isClosure.idempotent (K ⊔ inr u)
  have hm := ((refine_fixed_iff closure_maybeCast).mp (show
      app (maybeType natType) (app natType (K ⊔ inr u)) = _ from
    by rw [← natType_unfold]; exact hx)).1
  have hl : K ⊔ inr ⊥ ≤ K ⊔ inr u := sup_le_sup le_rfl (app_mono le_rfl _root_.bot_le)
  exact le_antisymm _root_.le_top (maybeCast_mixed.ge.trans
    (close_le_of_fixed hm (hl.trans (natType_isClosure.extensive _))))

private theorem nat_interp_left (n : Nat) (x y : Behavior)
    (hx : app natType x = x) (hy : app natType y = y)
    (ht : app (unfold natTestStep n) x ≠ ⊥) : Interpolates natType x y := by
  induction n generalizing x y with
  | zero => exact (ht (bot_apply _)).elim
  | succ n ih =>
    by_cases h : x ≤ y
    · exact .of_le hy h
    by_cases e : y ≤ x
    · exact (Interpolates.of_le hx e).symm
    rcases (natType_fixed_iff _).mp hx with rfl | rfl | rfl | ⟨u, rfl, hu⟩
    · exact (e _root_.le_top).elim
    · exact (h _root_.bot_le).elim
    · rcases (natType_fixed_iff _).mp hy with rfl | rfl | rfl | ⟨v, rfl, _⟩
      · exact (h _root_.le_top).elim
      · exact (e _root_.bot_le).elim
      · exact (e le_rfl).elim
      · exact .of_top (natType_mixed _)
    rcases (natType_fixed_iff _).mp hy with rfl | rfl | rfl | ⟨v, rfl, hv⟩
    · exact (h _root_.le_top).elim
    · exact (e _root_.bot_le).elim
    · exact (Interpolates.of_top (natType_mixed _)).symm
    change app (app natTestStep (unfold natTestStep n)) (inr u) ≠ ⊥ at ht
    rw [natTestStep_apply, inr_apply] at ht
    obtain ⟨d, hd, he⟩ := ih u v hu hv fun h' =>
      ht ((congrArg (app rawSemi) h').trans ((rawSemi_fixed_iff _).mpr (.inl rfl)))
    refine ⟨Algebra.comp SUC d, ?_, ?_⟩
    · rw [Behavior.comp_apply, hd, natType_inr_join]
      rfl
    rw [Behavior.comp_apply]
    exact he.imp (fun h' => app_mono le_rfl h') (fun h' => app_mono le_rfl h')

theorem ContextDegree.nat : ContextDegree 1 natType := by
  apply of_two natType_isClosure natType_finite
  intro x y hx hy
  by_cases h : ∃ n, app (unfold natTestStep n) x ≠ ⊥
  · obtain ⟨n, hn⟩ := h
    exact nat_interp_left n x y hx hy hn
  by_cases e : ∃ n, app (unfold natTestStep n) y ≠ ⊥
  · obtain ⟨n, hn⟩ := e
    exact (nat_interp_left n y x hy hx hn).symm
  push Not at h e
  have tx : app natTest x = ⊥ :=
    le_bot_iff.mp ((fixed_app_le_iff_unfold _ _ _).mpr fun n => (h n).le)
  have ty : app natTest y = ⊥ :=
    le_bot_iff.mp ((fixed_app_le_iff_unfold _ _ _).mpr fun n => (e n).le)
  rcases nat_bot_cases hx tx with rfl | ⟨m, rfl⟩ <;>
    rcases nat_bot_cases hy ty with rfl | ⟨n, rfl⟩
  · exact .of_le hy le_rfl
  · exact (Interpolates.of_le hx (unfold_le_fixed _ _)).symm
  · exact .of_le hy (unfold_le_fixed _ _)
  have hu : Monotone (unfold SUC) := by
    apply monotone_nat_of_le_succ
    intro r
    induction r with
    | zero => exact _root_.bot_le
    | succ r ih =>
      change app SUC (unfold SUC r) ≤ app SUC (unfold SUC (r + 1))
      exact app_mono le_rfl ih
  rcases le_total m n with hmn | hmn
  · exact .of_le hy (hu hmn)
  · exact (Interpolates.of_le hx (hu hmn)).symm

end Hstar.TypeConstruction
