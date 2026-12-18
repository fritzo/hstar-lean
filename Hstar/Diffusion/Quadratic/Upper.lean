module

public import Hstar.Diffusion.Quadratic.Entropy
import Hstar.Diffusion.Quadratic.Mass

/-!
# Uniform entropy bound below equal binary and nullary weight
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

variable (G : Grammar A B) (M : Algebra A B X)

/-- Entropy of the production choice, including the function label. -/
def productionEntropy : ℝ :=
  (1 - G.p) * (-Real.log (1 - G.p) + entropy G.generators) +
  G.p * (-Real.log G.p + entropy G.operations)

theorem entropy_step_le (u : Law X) (hp : 0 < G.p) (hl : G.p < 1) :
    entropy (step G M u) ≤ productionEntropy G + 2 * G.p * entropy u := by
  unfold entropy
  rw [expect_step]
  have ha := sub_pos.mpr hl
  calc
    _ ≤ (1 - G.p) * G.generators.expect (fun a =>
        -Real.log (1 - G.p) + -Real.log (G.generators.mass a)) +
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (-Real.log G.p + -Real.log (G.operations.mass b)) +
          (-Real.log (u.mass x) + -Real.log (u.mass y))) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ ha.le
        apply Law.mono_pos
        intro a h
        have hh := Real.log_le_log (mul_pos ha h) (mass_gen_le G M u a)
        rw [Real.log_mul ha.ne' h.ne'] at hh
        linarith
      · apply mul_le_mul_of_nonneg_left _ hp.le
        apply Law.mono_pos
        intro b hb
        apply Law.mono_pos
        intro x hx
        apply Law.mono_pos
        intro y hy
        have hh := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hx hy)))
          (mass_op_le G M u b x y)
        rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
          Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne'] at hh
        linarith
    _ = _ := by
      simp only [Law.expect_add, Law.expect_const, productionEntropy, entropy]
      ring

/-- This is a uniform bound over finite times. -/
def BoundedEntropy : Prop := ∃ C : ℝ, ∀ n, entropy (evolve G M n) ≤ C

theorem boundedEntropy_of_lt (hp : 0 < G.p) (hl : 2 * G.p < 1) :
    BoundedEntropy G M := by
  let C := max (entropy (reset G M)) (productionEntropy G / (1 - 2 * G.p))
  have hC : productionEntropy G ≤ C * (1 - 2 * G.p) :=
    (div_le_iff₀ (by linarith : 0 < 1 - 2 * G.p)).mp (le_max_right _ _)
  refine ⟨C, fun n => ?_⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [evolve]
    apply (entropy_step_le G M _ hp (by linarith)).trans
    linarith [mul_le_mul_of_nonneg_left ih hp.le]

end Hstar.Diffusion.Quadratic
