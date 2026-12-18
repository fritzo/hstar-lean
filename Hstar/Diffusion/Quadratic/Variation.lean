module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Hstar.Diffusion.Quadratic.Resolved

/-!
# Quantitative convergence through equal binary and nullary weight
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

/-- Sum of absolute differences, twice total variation distance for two probabilities. -/
def discrepancy (n : ℕ) := ∑' x, |(evolve G M n).mass x - lowerMass G M x|

theorem discrepancy_bounds (n : ℕ) :
    1 - retention G ≤ discrepancy G M n ∧
    discrepancy G M n ≤ 1 + retention G - 2 * resolved G M n := by
  classical
  obtain ⟨s, hs⟩ := cut_sum G M n (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hs
  let f := fun x => if x ∈ s then cut G M n (atom x) else 0
  have hf : HasSum f (resolved G M n) := by
    have he : resolved G M n = ∑ x ∈ s, f x :=
      hs.trans (Finset.sum_congr rfl fun x hx => by simp [f, hx])
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [f, hx]
  have hu := evolve_total G M n
  have hv := lowerMass_hasSum G M
  have hh := (hu.add hv).sub (hf.add hf)
  have hle : ∀ x, |(evolve G M n).mass x - lowerMass G M x| ≤
      (evolve G M n).mass x + lowerMass G M x - (f x + f x) := by
    intro x
    have ha : f x ≤ cut G M n (atom x) := by
      unfold f
      split
      · exact le_rfl
      · exact cut_nonneg G M n (atom_nonneg x)
    rw [abs_le]
    constructor <;> linarith [ha.trans (cut_atom_le G M n x), ha.trans (cut_le_lowerMass G M n x)]
  have hsum := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hh.summable
  constructor
  · exact hasSum_le (fun _ => le_abs_self _) (hu.sub hv) hsum.hasSum
  · rw [two_mul]
    exact hasSum_le hle hsum.hasSum hh

theorem discrepancy_tendsto :
    Tendsto (discrepancy G M) atTop (𝓝 (1 - retention G)) := by
  have ht : Tendsto (fun n => 1 + retention G - 2 * resolved G M n) atTop
      (𝓝 (1 + retention G - 2 * retention G)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (resolved_tendsto G M))
  rw [show 1 + retention G - 2 * retention G = 1 - retention G by ring] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (discrepancy_bounds G M n).1) (fun n => (discrepancy_bounds G M n).2)

theorem discrepancy_le (hp : 2 * G.p ≤ 1) (n : ℕ) :
    discrepancy G M n ≤ 4 / (n + 2 : ℝ) := by
  have hr : ((n : ℝ) + 2) * (1 - resolved G M n) ≤ 2 := by
    induction n with
    | zero => simp [resolved, cut]
    | succ k ih =>
      have hb := resolved_bounds G M k
      let t := resolved G M k
      have ht : 0 ≤ t ∧ t ≤ 1 := hb
      have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hs : 1 - resolved G M (k + 1) ≤ (1 - t) * ((1 + t) / 2) := by
        rw [resolved_succ]
        change 1 - (1 - G.p + G.p * t ^ 2) ≤ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 - t ^ 2 by nlinarith)]
      rw [Nat.cast_succ]
      apply le_trans (mul_le_mul_of_nonneg_left hs (by linarith))
      change ((k : ℝ) + 2) * (1 - t) ≤ 2 at ih
      nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + t by linarith)]
  have hh := (discrepancy_bounds G M n).2
  simp only [retention, hp, ↓reduceIte] at hh
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) + 2)]
  linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n : ℝ) + 2)]

end Hstar.Diffusion.Quadratic
