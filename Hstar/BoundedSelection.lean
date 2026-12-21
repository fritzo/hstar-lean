module

public import Hstar.BoundedShape
public import Hstar.SelectionSharp
import Hstar.CastEmbedding
import Hstar.NatSelection
import Hstar.SelectionData
import Hstar.FiniteSelection

/-! # Sharp finite selection and the obstruction for infinite families -/

@[expose] public section

namespace Hstar.TypeConstruction.BoundedShape

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)

theorem nat_separated : SeparatedFamily 2 natType := by
  apply SeparatedFamily.two (natType_numeral 0) (natType_numeral 1)
  · intro h
    have he := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
    simp [numeral, k_apply, inr_apply, bot_apply] at he
  · intro h
    have he := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
    simp [numeral, k_apply, inr_apply, top_apply] at he

def FirstOrder : BoundedShape → Prop
  | .finite a => a.FirstOrder
  | .nat => True
  | .prod a b | .sum a b => a.FirstOrder ∧ b.FirstOrder
  | .maybe a => a.FirstOrder
  | .arrow _ _ => False

theorem separated (s : BoundedShape) (h : s.FirstOrder) :
    2 ≤ s.width ∧ SeparatedFamily s.width s.cast := by
  induction s with
  | finite a => exact a.separated h
  | nat => exact ⟨le_rfl, nat_separated⟩
  | arrow => exact False.elim h
  | maybe a ih =>
    obtain ⟨ha, sa⟩ := ih h
    rw [width, max_eq_right ha]
    exact ⟨ha, sa.maybe a.sound.1⟩
  | prod a b ia ib =>
    obtain ⟨ha, sa⟩ := ia h.1
    obtain ⟨hb, sb⟩ := ib h.2
    rw [width, max_eq_right (by omega : 1 ≤ a.width + b.width)]
    exact ⟨by omega, sa.prod sb a.sound.1 b.sound.1⟩
  | sum a b ia ib =>
    obtain ⟨ha, sa⟩ := ia h.1
    obtain ⟨hb, sb⟩ := ib h.2
    rw [width, max_eq_right (ha.trans (le_max_left _ _)), cast]
    exact ⟨ha.trans (le_max_left _ _), sa.sum sb a.sound.1 b.sound.1⟩

theorem finite_iff (s : BoundedShape) (h : s.FirstOrder) (k : Nat) :
    FiniteSelection k s.cast ↔ s.width ≤ k :=
  ⟨(s.separated h).2.finite_lower s.sound.1, s.sound.2.mono⟩

def containsNat : BoundedShape → Bool
  | .nat => true
  | .finite _ => false
  | .prod a b | .sum a b => a.containsNat || b.containsNat
  | .maybe a => a.containsNat
  | .arrow _ b => b.containsNat

theorem selection_of_no_nat (s : BoundedShape) (h : s.containsNat = false) :
    SelectionBound s.width s.cast := by
  induction s with
  | nat => contradiction
  | finite a => exact a.sound.selection
  | prod a b ia ib =>
    simp only [containsNat, Bool.or_eq_false_iff] at h
    exact SelectionBound.prod (ia h.1) (ib h.2) a.sound.1 b.sound.1
  | sum a b ia ib =>
    simp only [containsNat, Bool.or_eq_false_iff] at h
    exact SelectionBound.sum (ia h.1) (ib h.2) a.sound.1 b.sound.1
  | maybe a ia => exact SelectionBound.maybe (ia h) a.sound.1
  | arrow a b ib =>
    obtain ⟨xs, hx, hx'⟩ := a.sound.range
    exact SelectionBound.mono (SelectionBound.arrow (ib h) a.sound.closed b.sound.1 xs hx')
      (Nat.mul_le_mul_right _ hx)

theorem no_nat_of_selection (s : BoundedShape) {k : Nat} (h : SelectionBound k s.cast) :
    s.containsNat = false := by
  induction s with
  | nat => exact (natType_no_selection k h).elim
  | finite => rfl
  | prod a b ia ib =>
    rw [containsNat, Bool.or_eq_false_iff]
    exact ⟨ia ((CastEmbedding.prod_left a.sound.1 b.sound.1).pull h),
      ib ((CastEmbedding.prod_right a.sound.1 b.sound.1).pull h)⟩
  | sum a b ia ib =>
    rw [containsNat, Bool.or_eq_false_iff]
    exact ⟨ia ((CastEmbedding.sum_left a.sound.1 b.sound.1).pull h),
      ib ((CastEmbedding.sum_right a.sound.1 b.sound.1).pull h)⟩
  | maybe a ia => exact ia ((CastEmbedding.maybe a.sound.1).pull h)
  | arrow a b ib => exact ib ((CastEmbedding.arrow a.cast b.cast).pull h)

theorem selection_iff (s : BoundedShape) :
    (∃ k, SelectionBound k s.cast) ↔ s.containsNat = false :=
  ⟨fun ⟨_, h⟩ => s.no_nat_of_selection h, fun h => ⟨s.width, s.selection_of_no_nat h⟩⟩

end Hstar.TypeConstruction.BoundedShape
