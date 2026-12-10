module

public import Hstar.ForMathlib.MarkovProduct
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Hstar.ForMathlib.MarkovComparison

/-!
# Entropy tensorization for random-coordinate chains

The entropy of a product law splits into conditional entropy and the
entropy of the conditional mean. Convexity of entropy bounds the latter
by the expected entropy in the other coordinate.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α) (D : ReversibleChain β)

/-- Entropy of a nonnegative density, with the convention that zero times
its logarithm is zero. -/
noncomputable def densityEntropy (f : α → ℝ) : ℝ :=
  C.mean (fun x => f x * Real.log (f x)) - C.mean f * Real.log (C.mean f)

theorem entropy_eq_densityEntropy (f : α → ℝ) :
    C.entropy f = C.densityEntropy (fun x => f x ^ 2) := rfl

theorem densityEntropy_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ C.densityEntropy f := by
  apply sub_nonneg.mpr
  have j := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := C.mass) (p := f)
    (fun x _ => (C.mass_pos x).le) C.mass_sum (fun x _ => hf x)
  simpa only [mean, smul_eq_mul] using j

theorem entropy_nonneg (f : α → ℝ) : 0 ≤ C.entropy f :=
  C.densityEntropy_nonneg (fun x => sq_nonneg (f x))

private theorem mean_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ C.mean f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (hf x)

private theorem eq_zero_of_mean_zero {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hz : C.mean f = 0) (x : α) :
    f x = 0 := by
  have bound : C.mass x * f x ≤ C.mean f := Finset.single_le_sum
    (fun i _ => mul_nonneg (C.mass_pos i).le (hf i)) (Finset.mem_univ x)
  rw [hz] at bound
  by_contra ne
  exact (not_lt_of_ge bound) (mul_pos (C.mass_pos x) ((hf x).lt_of_ne' ne))

private noncomputable def entropyTerm (m x : ℝ) : ℝ := m * ((x / m) * Real.log (x / m))

private theorem densityEntropy_eq_scaled {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    C.densityEntropy f = C.mean (fun x => entropyTerm (C.mean f) (f x)) := by
  by_cases hm : C.mean f = 0
  · have zero : ∀ x, f x = 0 := C.eq_zero_of_mean_zero hf hm
    simp only [densityEntropy, entropyTerm, hm, zero, zero_mul, sub_zero]
  · have expand (x : α) : entropyTerm (C.mean f) (f x) =
        f x * Real.log (f x) - Real.log (C.mean f) * f x := by
      by_cases hx : f x = 0
      · simp [entropyTerm, hx]
      · unfold entropyTerm
        rw [Real.log_div hx hm, ← mul_assoc, mul_div_cancel₀ _ hm]
        ring
    simp only [expand, densityEntropy, mean_sub, mean_scale]
    ring

theorem densityEntropy_eq_mean_normalized {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    C.densityEntropy f = C.mean (fun x => C.mean f * ((f x / C.mean f) * Real.log (f x / C.mean f))) :=
  C.densityEntropy_eq_scaled hf

/-- Entropy of a mixture is at most the mixture of the entropies. -/
theorem densityEntropy_mean_le (h : α × β → ℝ) (nonneg : ∀ p, 0 ≤ h p) :
    C.densityEntropy (fun x => D.mean (fun y => h (x, y))) ≤
      D.mean (fun y => C.densityEntropy (fun x => h (x, y))) := by
  let avg (x : α) := D.mean (fun y => h (x, y))
  let row (y : β) := C.mean (fun x => h (x, y))
  let m := C.mean avg
  have avg_nonneg (x : α) : 0 ≤ avg x := D.mean_nonneg fun y => nonneg (x, y)
  have row_nonneg (y : β) : 0 ≤ row y := C.mean_nonneg fun x => nonneg (x, y)
  have swap : D.mean row = m := by
    simp only [row, m, avg, mean, Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  have nonnegm := C.mean_nonneg avg_nonneg
  by_cases zero : m = 0
  · change C.densityEntropy avg ≤ _
    rw [C.densityEntropy_eq_scaled avg_nonneg]
    have lhs : C.mean (fun x => entropyTerm m (avg x)) = 0 := by
      simp [zero, entropyTerm, mean]
    change C.mean (fun x => entropyTerm m (avg x)) ≤ _
    rw [lhs]
    exact D.mean_nonneg fun y => C.densityEntropy_nonneg fun x => nonneg (x, y)
  · have pos : 0 < m := nonnegm.lt_of_ne' zero
    let w (y : β) := D.mass y * row y / m
    have total : ∑ y, w y = 1 := by
      simp only [w, ← Finset.sum_div]
      change D.mean row / m = _
      rw [swap, div_self pos.ne']
    have collapse (x : α) : (∑ y, w y * (h (x, y) / row y)) = avg x / m := by
      rw [show avg x / m = ∑ y, D.mass y * h (x, y) / m by simp [avg, mean, Finset.sum_div]]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : row y = 0
      · have hxy := C.eq_zero_of_mean_zero (fun z => nonneg (z, y)) hy x
        simp [w, hxy]
      · dsimp [w]
        field_simp [hy, pos.ne']
    have point (x : α) : entropyTerm m (avg x) ≤
        D.mean (fun y => entropyTerm (row y) (h (x, y))) := by
      have j := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w)
        (p := fun y => h (x, y) / row y)
        (fun y _ => div_nonneg (mul_nonneg (D.mass_pos y).le (row_nonneg y)) pos.le) total
        (fun y _ => div_nonneg (nonneg (x, y)) (row_nonneg y))
      simp only [smul_eq_mul, collapse x] at j
      have bound := mul_le_mul_of_nonneg_left j pos.le
      change entropyTerm m (avg x) ≤ _ at bound
      refine bound.trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        unfold w entropyTerm
        field_simp [pos.ne']
    change C.densityEntropy avg ≤ _
    rw [C.densityEntropy_eq_scaled avg_nonneg]
    calc
      _ ≤ C.mean (fun x => D.mean (fun y => entropyTerm (row y) (h (x, y)))) := C.mean_mono point
      _ = D.mean (fun y => C.mean (fun x => entropyTerm (row y) (h (x, y)))) := by
        simp only [mean, Finset.mul_sum, mul_left_comm]
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [C.densityEntropy_eq_scaled (fun x => nonneg (x, _))]
        rfl

variable {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)

theorem coordinateProduct_entropy_le (f : α × β → ℝ) :
    (C.coordinateProduct D t ht ht₁).entropy f ≤
      D.mean (fun y => C.entropy (fun x => f (x, y))) +
      C.mean (fun x => D.entropy (fun y => f (x, y))) := by
  let h (p : α × β) := f p ^ 2
  have split : (C.coordinateProduct D t ht ht₁).densityEntropy h =
      C.densityEntropy (fun x => D.mean (fun y => h (x, y))) +
      C.mean (fun x => D.densityEntropy (fun y => h (x, y))) := by
    simp only [densityEntropy, C.coordinateProduct_mean D ht ht₁, mean_sub]
    ring
  change (C.coordinateProduct D t ht ht₁).densityEntropy h ≤ _
  rw [split]
  exact add_le_add (C.densityEntropy_mean_le D h (fun x => sq_nonneg (f x))) le_rfl

theorem le_coordinateProduct_logSobolevConst {a b r : ℝ} (hr : 0 ≤ r)
    (ha : (a : EReal) ≤ C.logSobolevConst) (hb : (b : EReal) ≤ D.logSobolevConst)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (left : r ≤ t * a) (right : r ≤ (1 - t) * b) :
    (r : EReal) ≤ (C.coordinateProduct D t ht ht₁).logSobolevConst := by
  refine (le_logSobolevConst_iff _ hr).2 fun f => ?_
  rw [C.coordinateProduct_dirichlet D ht ht₁]
  calc
    _ ≤ r * (D.mean (fun y => C.entropy (fun x => f (x, y))) +
        C.mean (fun x => D.entropy (fun y => f (x, y)))) :=
      mul_le_mul_of_nonneg_left (C.coordinateProduct_entropy_le D ht ht₁ f) hr
    _ ≤ _ := by
      rw [mul_add, ← mean_scale, ← mean_scale, ← mean_scale, ← mean_scale]
      refine add_le_add (mean_mono D fun y => ?_) (mean_mono C fun x => ?_)
      · calc
          _ ≤ (t * a) * C.entropy (fun x => f (x, y)) :=
            mul_le_mul_of_nonneg_right left (C.entropy_nonneg _)
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((C.le_logSobolevConst_iff ha₀).mp ha _) ht
      · calc
          _ ≤ ((1 - t) * b) * D.entropy (fun y => f (x, y)) :=
            mul_le_mul_of_nonneg_right right (D.entropy_nonneg _)
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((D.le_logSobolevConst_iff hb₀).mp hb _) (sub_nonneg.mpr ht₁)

theorem le_uniformProduct_logSobolevConst {σ : ℕ → Type*} [∀ i, Fintype (σ i)]
    (chains : ∀ i, ReversibleChain (σ i)) {a : ℝ} (ha : 0 ≤ a)
    (lower : ∀ i, (a : EReal) ≤ (chains i).logSobolevConst) (n : ℕ) :
    ((a / (n + 1 : ℝ) : ℝ) : EReal) ≤ (uniformProduct chains n).logSobolevConst := by
  induction n with
  | zero => simpa only [uniformProduct, Nat.cast_zero, zero_add, div_one] using lower 0
  | succ n ih =>
    have left : a / (n + 2 : ℝ) = (1 / (n + 2 : ℝ)) * a := by ring
    have right : a / (n + 2 : ℝ) = (1 - 1 / (n + 2 : ℝ)) * (a / (n + 1 : ℝ)) := by
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hn' : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hn, hn']
      ring
    simpa only [uniformProduct, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
      (chains (n + 1)).le_coordinateProduct_logSobolevConst (uniformProduct chains n)
        (coordinateWeight_nonneg n) (coordinateWeight_le_one n) (by positivity)
        (lower (n + 1)) ih ha (by positivity) left.le right.le

end Hstar.ReversibleChain
