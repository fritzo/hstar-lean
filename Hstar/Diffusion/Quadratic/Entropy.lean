module

public import Hstar.Diffusion.Quadratic.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hstar.Diffusion.Quadratic.Quotient

/-!
# Shannon entropy decreases under quotient maps
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X Y : Type}

/-- Expected surprisal in natural units. The logarithm at zero contributes zero. -/
def entropy (u : Law X) : ℝ := u.expect fun x => -Real.log (u.mass x)

theorem Law.mass_le_map (u : Law X) (q : X → Y) (x : X) :
    u.mass x ≤ (u.map q).mass (q x) := by
  unfold mass
  rw [Law.expect_map]
  apply Law.mono
  intro y
  by_cases h : y = x
  · simp [h]
  · simp only [h, ↓reduceIte]
    split <;> simp

theorem entropy_map_le (u : Law X) (q : X → Y) : entropy (u.map q) ≤ entropy u := by
  unfold entropy
  rw [Law.expect_map]
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (by rfl), hs s (by rfl)]
  apply Finset.sum_le_sum
  intro x _
  rcases (u.mass_nonneg x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log h (u.mass_le_map q x))) h.le

theorem entropy_evolve_le (G : Grammar A B) {M : Algebra A B X} {N : Algebra A B Y}
    (q : Hom M N) (n : ℕ) : entropy (evolve G N n) ≤ entropy (evolve G M n) := by
  rw [← map_evolve G q]
  exact entropy_map_le _ _

end Hstar.Diffusion.Quadratic
