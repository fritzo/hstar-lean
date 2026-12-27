module

public import Hstar.Trellis.Padding
public import Hstar.AffineData.Extensive
import Mathlib.Data.Fintype.Option
import Hstar.Trellis.Realization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-! # Each additional finite table strictly increases expressive power. -/

@[expose] public section

namespace Hstar.Trellis

open ApplicationDegree

def repeatGrow : Nat → Stage
  | 0 => grow.stage
  | n + 1 => grow.stage.comp (repeatGrow n)

theorem uses_repeatGrow (n : Nat) : Uses (n + 1) (repeatGrow n) := by
  induction n with
  | zero => exact .table grow
  | succ n ih => rw [repeatGrow, Nat.add_comm (n + 1) 1]; exact (Uses.table grow).comp ih

theorem length_repeatGrow (n : Nat) (xs : Word) :
    (xs.length + 1) ^ (2 ^ (n + 1)) ≤ ((repeatGrow n).run xs).length + 1 := by
  have h (ys : Word) : (ys.length + 1) ^ 2 ≤ (grow.stage.run ys).length + 1 := by
    change _ ≤ (grow.run ys).length + 1
    rw [grow_run, List.length_append, List.length_replicate]
    nlinarith
  induction n with
  | zero => exact h xs
  | succ n ih =>
    rw [pow_succ 2 (n + 1), pow_mul]
    exact (Nat.pow_le_pow_left ih 2).trans (h _)

/-- Even allowing different intermediate words, n tables cannot implement
the function computed by n+1 copies of the growth table. -/
theorem hierarchy (n : Nat) {k : Nat} {s : Stage} (hs : Uses k s) (hk : k ≤ n) :
    s.run ≠ (repeatGrow n).run := by
  intro eq
  obtain ⟨c, hc⟩ := hs.bound
  let xs := List.replicate c true
  have upper := (Nat.le_add_left _ _).trans (hc xs)
  rw [eq] at upper
  have h := (length_repeatGrow n xs).trans upper
  simp only [xs, List.length_replicate] at h
  have lt : 2 ^ k < (2 : Nat) ^ (n + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hk)
  have hl : c * (c + 1) ^ (2 ^ k) < (c + 1) ^ (2 ^ k + 1) := by
    rw [pow_succ, Nat.mul_comm c]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
  exact (not_lt_of_ge h) (hl.trans_le (Nat.pow_le_pow_right (by omega) lt))

/-- Reversal escapes the obstruction for extensive operations, although
all the finite lookups in its implementation are affine. -/
theorem reverse_separation :
    ∃ t : Term, (∀ xs : Word, Observation.Behavior.app (Algebra.denote t)
      (TestingLogic.Testable.bool.encodeList xs) = TestingLogic.Testable.bool.encodeList xs.reverse) ∧
      ¬ AffineData.HasAffineLower (Algebra.denote t) := by
  obtain ⟨s, hs, he⟩ := generates_reverse
  obtain ⟨t, ht⟩ := hs.realizes
  unfold Stage.Realizes at ht
  rw [he] at ht
  refine ⟨t, ht, fun h => h.no_sort (fun d => ?_) (fun d => ?_)⟩ <;>
    rw [ht, List.reverse_append, List.reverse_replicate] <;> rfl

end Hstar.Trellis
