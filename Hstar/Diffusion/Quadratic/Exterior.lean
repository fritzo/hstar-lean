module

public import Hstar.Diffusion.Quadratic.Entropy
import Hstar.Diffusion.Quadratic.Mass

/-!
# Entropy retained where a binary output determines its two inputs
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

variable {M : Algebra A B X}

/-- On crossing into this region, the parent stays there and uniquely
determines its binary function and arguments. -/
structure Exterior (M : Algebra A B X) where
  outside : X → Prop
  closed : ∀ b x y, outside x ∨ outside y → outside (M.op b x y)
  disjoint : ∀ b x y, outside x ∨ outside y → ∀ a, M.gen a ≠ M.op b x y
  decode : ∀ b x y, outside x ∨ outside y → ∀ c z w,
    M.op c z w = M.op b x y → c = b ∧ z = x ∧ w = y

namespace Exterior

variable (E : Exterior M) (G : Grammar A B) (u : Law X)

theorem mass_op (b : B) (x y : X) (h : E.outside x ∨ E.outside y) :
    (step G M u).mass (M.op b x y) =
      G.p * (G.operations.mass b * (u.mass x * u.mass y)) := by
  classical
  have iff' : ∀ c z w, M.op c z w = M.op b x y ↔ c = b ∧ z = x ∧ w = y :=
    fun c z w => ⟨E.decode b x y h c z w, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  unfold Law.mass
  rw [expect_step]
  simp only [E.disjoint b x y h, ↓reduceIte, Law.expect_const, mul_zero, zero_add, iff']
  exact congrArg (G.p * ·) (convolve_single G u b x y)

open Classical in
def score (x : X) : ℝ := if E.outside x then -Real.log (u.mass x) else 0

def contribution : ℝ := u.expect (E.score u)

private theorem nonneg (x : X) : 0 ≤ -Real.log (u.mass x) :=
  neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x))

theorem score_nonneg (x : X) : 0 ≤ E.score u x := by
  unfold score
  split
  · exact nonneg u x
  · exact le_rfl

theorem score_le (x : X) : E.score u x ≤ -Real.log (u.mass x) := by
  unfold score
  split
  · exact le_rfl
  · exact nonneg u x

theorem contribution_le : E.contribution u ≤ entropy u := u.mono (E.score_le u)

open Classical in
private theorem score_op (hp : 0 < G.p) (a : X) (ha : E.outside a)
    (b : B) (hb : 0 < G.operations.mass b) (x y : X) (hx : 0 < u.mass x) (hy : 0 < u.mass y) :
    (E.score u x + E.score u y) + (if x = a then -Real.log G.p else 0) ≤
      E.score (step G M u) (M.op b x y) := by
  by_cases h : E.outside x ∨ E.outside y
  · have he : E.score (step G M u) (M.op b x y) =
        -Real.log ((step G M u).mass (M.op b x y)) := by
      simp [score, E.closed b x y h]
    rw [he, E.mass_op G u b x y h,
      Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
      Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
    have hlog := Real.log_nonpos hp.le G.valid.2
    split <;> linarith [E.score_le u x, E.score_le u y, nonneg G.operations b]
  · have hxa : x ≠ a := by rintro rfl; exact h (Or.inl ha)
    simpa [score, (not_or.mp h).1, (not_or.mp h).2, hxa] using
      E.score_nonneg (step G M u) (M.op b x y)

/-- A single exterior atom pays for a positive increment at each step. -/
theorem contribution_step (hp : 0 < G.p) (a : X) (ha : E.outside a) :
    G.p * (E.contribution u + E.contribution u + u.mass a * -Real.log G.p) ≤
      E.contribution (step G M u) := by
  classical
  unfold contribution
  rw [expect_step]
  have h0 : 0 ≤ G.generators.expect (fun c => E.score (step G M u) (M.gen c)) := by
    rw [← G.generators.expect_const 0]
    exact G.generators.mono fun c => E.score_nonneg _ _
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) h0)
    (mul_le_mul_of_nonneg_left ?_ hp.le)
  calc
    _ = G.operations.expect (fun _ => u.expect fun x => u.expect fun y =>
        (E.score u x + E.score u y) + (if x = a then -Real.log G.p else 0)) := by
      simp only [Law.expect_const, Law.expect_add, Law.expect_single]
    _ ≤ _ := G.operations.mono_pos fun b hb => u.mono_pos fun x hx =>
      u.mono_pos fun y hy => E.score_op G u hp a ha b hb x y hx hy

end Exterior

end Hstar.Diffusion.Quadratic
