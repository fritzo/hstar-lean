module

public import Hstar.Markov.NonBacktracking
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Data.Sym.Sym2.Init

/-!
# Regular non-backtracking eigenmodes

Write q for the degree minus one and a for the unnormalized adjacency eigenvalue.
-/

@[expose] public section

namespace Hstar.ReversibleChain

/-- A root of the normalized edge equation lies on the critical circle
exactly for adjacency eigenvalues in the Ramanujan interval. -/
theorem criticalCircle_iff {q a : ℝ} (hq : 0 < q) {z : ℂ}
    (h : q * z ^ 2 + 1 = a * z) :
    ‖z‖ = 1 / Real.sqrt q ↔ |a| ≤ 2 * Real.sqrt q := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul,
    sub_zero, add_zero] at hr hi
  have hs := Real.sq_sqrt hq.le
  have hp := Real.sqrt_pos_of_pos hq
  rw [eq_div_iff hp.ne', ← sq_eq_sq₀ (by positivity) (by norm_num),
    mul_pow, hs, Complex.sq_norm, Complex.normSq_apply, one_pow,
    ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, hs]
  have hm : (2 * q * z.re - a) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hm with hx | hy
  · have ha := sub_eq_zero.mp hx
    rw [← ha] at hr ⊢
    constructor
    · intro _
      nlinarith [sq_nonneg (q * z.im),
        congrArg (fun t => q * t) hr]
    · intro _
      linarith
  · rw [hy] at hr ⊢
    have hd : (2 * q * z.re - a) ^ 2 = a ^ 2 - 4 * q := by
      linear_combination 4 * q * hr
    constructor
    · intro he
      have hx : (2 * q * z.re - a) * z.re = 0 := by linarith
      rcases mul_eq_zero.mp hx with hx | hx
      · rw [hx] at hd
        linarith
      · rw [hx] at he
        norm_num at he
    · intro he
      have hx : 2 * q * z.re - a = 0 := by nlinarith
      nlinarith [congrArg (fun t => t * z.re) hx]

/-- For a positive real root on the slow branch the gap ratio is exactly
d z / ((d - 1) z - 1), tending to d / (d - 2) at one. -/
theorem regularGap {d l z : ℝ} (hz : z < 1) (hb : 1 < (d - 1) * z)
    (hpos : 0 < z) (h : (d - 1) * z ^ 2 + 1 = d * l * z) :
    1 - l < 1 - |z| ∧
      (1 - z) = d * z / ((d - 1) * z - 1) * (1 - l) := by
  rw [abs_of_pos hpos]
  constructor
  · have hd : 0 < d * z := by linarith
    apply sub_lt_sub_left
    apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith
  · rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr hb).ne']
    linarith

/-- Lift a real vertex eigenfunction through either nonexceptional quadratic
root to a complex eigenfunction of the actual stochastic edge kernel. -/
theorem regularEigenmode {α : Type*} [Fintype α] (C : ReversibleChain α)
    {d : ℕ} (hd : 2 ≤ d)
    (hu : ∀ v w, C.kernel v w = 0 ∨ C.kernel v w = (d : ℝ)⁻¹)
    {f : α → ℝ} (hf : f ≠ 0) {l : ℝ}
    (he : ∀ v, ∑ w, C.kernel v w * f w = l * f v)
    {z : ℂ} (hz : (d - 1 : ℂ) * z ^ 2 + 1 = d * l * z)
    (hn : ((d - 1 : ℂ) * z) ^ 2 ≠ 1) :
    ∃ g : C.PositiveEdge → ℂ, g ≠ 0 ∧
      ∀ e, ∑ j, (C.nonBacktrackingKernel.step e j : ℂ) * g j = z * g e := by
  classical
  let b := (d - 1 : ℂ) * z
  have hp : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  refine ⟨fun e => b * f e.val.2 - f e.val.1, ?_, fun e => ?_⟩
  · intro h
    apply hf
    funext v
    obtain ⟨e, rfl⟩ := C.edgeSource_surjective v
    have h₁ : b * f e.val.2 - f e.val.1 = 0 := congrFun h e
    have h₂ : b * f e.val.1 - f e.val.2 = 0 := congrFun h (C.reverseEdge e)
    have h₃ : (b ^ 2 - 1) * f e.val.1 = 0 := by linear_combination h₁ + b * h₂
    exact_mod_cast (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hn)
  have hrow (j : C.PositiveEdge) :
      (d - 1 : ℝ) * C.nonBacktrackingKernel.step e j =
        d * C.outgoing e.val.2 j - if C.reverseEdge e = j then 1 else 0 := by
    rw [C.nonBacktrackingKernel_eq_hashimoto_div hd e j (hu _),
      mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
    have hj : C.kernel j.val.1 j.val.2 ≠ 0 :=
      (div_pos j.property (C.mass_pos _)).ne'
    have hh : C.reverseEdge e = j ↔ e.val.2 = j.val.1 ∧ e.val.1 = j.val.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff]
      rfl
    have dd : (d : ℝ) ≠ 0 := by linarith
    by_cases h : e.val.2 = j.val.1 <;> by_cases k : e.val.1 = j.val.2 <;>
      simp [hashimoto, outgoing, hh, h, k, (hu _ _).resolve_left hj, dd]
  have ht : (d - 1 : ℝ) * (∑ j, C.nonBacktrackingKernel.step e j * f j.val.2) =
      d * (l * f e.val.2) - f e.val.1 := by
    rw [← he, ← C.outgoing_sum]
    simp only [Finset.mul_sum, ← mul_assoc, hrow, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (C.reverseEdge e)]
    · simp [reverseEdge]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hs : ∑ j, C.nonBacktrackingKernel.step e j * f j.val.1 = f e.val.2 := by
    conv_rhs => rw [← one_mul (f _), ← C.nonBacktrackingKernel.row_sum e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : e.val.2 = j.val.1
    · rw [h]
    · rw [C.nonBacktrackingKernel_step_of_not_conn h, zero_mul, zero_mul]
  have ht' := congrArg Complex.ofReal ht
  have hs' := congrArg Complex.ofReal hs
  push_cast at ht' hs'
  simp only [mul_sub, mul_left_comm _ b, Finset.sum_sub_distrib, ← Finset.mul_sum, hs']
  unfold b
  linear_combination z * ht' - (f e.val.2 : ℂ) * hz

end Hstar.ReversibleChain
