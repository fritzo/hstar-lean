module

public import Hstar.FiniteShape
import Hstar.CastEmbedding
public import Hstar.SeparatedFamily

/-! # Optimal selection bounds for all arrow-free shapes -/

@[expose] public section

namespace Hstar.TypeConstruction.FiniteShape

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

def FirstOrder : FiniteShape → Prop
  | .bool => True
  | .prod a b | .sum a b => a.FirstOrder ∧ b.FirstOrder
  | .maybe a => a.FirstOrder
  | .arrow _ _ => False

theorem separated (s : FiniteShape) (h : s.FirstOrder) :
    2 ≤ s.width ∧ SeparatedFamily s.width s.cast := by
  induction s with
  | bool => exact ⟨le_rfl, SeparatedFamily.bool⟩
  | arrow => exact False.elim h
  | maybe a ih =>
    obtain ⟨ha, sa⟩ := ih h
    rw [width, max_eq_right ha]
    exact ⟨ha, sa.maybe a.sound.closed⟩
  | prod a b ia ib =>
    obtain ⟨ha, sa⟩ := ia h.1
    obtain ⟨hb, sb⟩ := ib h.2
    rw [width, max_eq_right (by omega : 1 ≤ a.width + b.width)]
    exact ⟨by omega, sa.prod sb a.sound.closed b.sound.closed⟩
  | sum a b ia ib =>
    obtain ⟨ha, sa⟩ := ia h.1
    obtain ⟨hb, sb⟩ := ib h.2
    rw [width, max_eq_right (ha.trans (le_max_left _ _)), cast]
    exact ⟨ha.trans (le_max_left _ _), sa.sum sb a.sound.closed b.sound.closed⟩

theorem selection_iff (s : FiniteShape) (h : s.FirstOrder) (k : Nat) :
    SelectionBound k s.cast ↔ s.width ≤ k :=
  ⟨(s.separated h).2.lower, s.sound.selection.mono⟩

end Hstar.TypeConstruction.FiniteShape
