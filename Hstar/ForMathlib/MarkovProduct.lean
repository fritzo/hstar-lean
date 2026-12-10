module

import Mathlib.Algebra.BigOperators.Field
public import Hstar.ForMathlib.MarkovConstants
import Hstar.ForMathlib.MarkovComparison

/-!
# Random-coordinate product chains

At each step update the first or second coordinate with fixed probabilities.
The stationary law is the product law, and the Dirichlet form is the
weighted average of the two conditional Dirichlet forms.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α) (D : ReversibleChain β)

/-- Update the first coordinate with probability `t` and the second with
probability `1 - t`, retaining the other coordinate. -/
noncomputable def coordinateProduct (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) : ReversibleChain (α × β) where
  mass x := C.mass x.1 * D.mass x.2
  flow x y := by
    classical
    exact t * (if x.2 = y.2 then C.flow x.1 y.1 * D.mass x.2 else 0) +
      (1 - t) * (if x.1 = y.1 then C.mass x.1 * D.flow x.2 y.2 else 0)
  mass_pos x := mul_pos (C.mass_pos _) (D.mass_pos _)
  mass_sum := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, D.mass_sum, mul_one, C.mass_sum]
  flow_nonneg x y := by
    classical
    apply add_nonneg (mul_nonneg ht _) (mul_nonneg (sub_nonneg.mpr ht₁) _)
    · split
      · exact mul_nonneg (C.flow_nonneg _ _) (D.mass_pos _).le
      · exact le_rfl
    · split
      · exact mul_nonneg (C.mass_pos _).le (D.flow_nonneg _ _)
      · exact le_rfl
  flow_symm x y := by
    classical
    by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2 <;>
      simp [hx, hy, eq_comm, C.flow_symm y.1 x.1, D.flow_symm y.2 x.2]
  flow_sum x := by
    classical
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have left : (∑ a, C.flow x.1 a * D.mass x.2) = C.mass x.1 * D.mass x.2 := by
      rw [← Finset.sum_mul, C.flow_sum]
    have right : (∑ a, ∑ b, if x.1 = a then C.mass x.1 * D.flow x.2 b else 0) =
        C.mass x.1 * D.mass x.2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, D.flow_sum]
    rw [left, right]
    ring

variable {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)

theorem coordinateProduct_mean (f : α × β → ℝ) : (C.coordinateProduct D t ht ht₁).mean f =
    C.mean (fun x => D.mean (fun y => f (x, y))) := by
  simp only [mean, coordinateProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem coordinateProduct_mean_swap (f : α × β → ℝ) : (C.coordinateProduct D t ht ht₁).mean f =
    D.mean (fun y => C.mean (fun x => f (x, y))) := by
  rw [C.coordinateProduct_mean D ht ht₁]
  simp only [mean, Finset.mul_sum, mul_left_comm]
  exact Finset.sum_comm

theorem coordinateProduct_dirichlet (f : α × β → ℝ) :
    (C.coordinateProduct D t ht ht₁).dirichlet f f =
      t * D.mean (fun y => C.dirichlet (fun x => f (x, y)) (fun x => f (x, y))) +
      (1 - t) * C.mean (fun x => D.dirichlet (fun y => f (x, y)) (fun y => f (x, y))) := by
  classical
  let diff (x y : α × β) := (f x - f y) * (f x - f y)
  change (∑ x, ∑ y, ((C.coordinateProduct D t ht ht₁).flow x y) * diff x y) / 2 = _
  have expand (x y : α × β) : (C.coordinateProduct D t ht ht₁).flow x y * diff x y =
      t * (if x.2 = y.2 then C.flow x.1 y.1 * D.mass x.2 * diff x y else 0) +
      (1 - t) * (if x.1 = y.1 then C.mass x.1 * D.flow x.2 y.2 * diff x y else 0) := by
    simp only [coordinateProduct, add_mul, mul_assoc, ite_mul, zero_mul]
  have left : (∑ x : α × β, ∑ y : α × β,
      if x.2 = y.2 then C.flow x.1 y.1 * D.mass x.2 * diff x y else 0) =
      ∑ b, D.mass b * ∑ a, ∑ a', C.flow a a' * diff (a, b) (a', b) := by
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_left_comm, mul_assoc]
  have right : (∑ x : α × β, ∑ y : α × β,
      if x.1 = y.1 then C.mass x.1 * D.flow x.2 y.2 * diff x y else 0) =
      ∑ a, C.mass a * ∑ b, ∑ b', D.flow b b' * diff (a, b) (a, b') := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, left, right]
  simp only [mean, dirichlet, ← mul_div_assoc, ← Finset.sum_div, ← add_div, diff]

theorem mean_sub {σ : Type*} [Fintype σ] (P : ReversibleChain σ) (f g : σ → ℝ) :
    P.mean (fun x => f x - g x) = P.mean f - P.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mono {σ : Type*} [Fintype σ] (P : ReversibleChain σ) {f g : σ → ℝ}
    (h : ∀ x, f x ≤ g x) : P.mean f ≤ P.mean g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.mass_pos x).le

theorem mean_scale {σ : Type*} [Fintype σ] (P : ReversibleChain σ) (a : ℝ) (f : σ → ℝ) :
    P.mean (fun x => a * f x) = a * P.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem variance_eq_moment {σ : Type*} [Fintype σ] (P : ReversibleChain σ) (f : σ → ℝ) :
    P.variance f = P.mean (fun x => f x ^ 2) - (P.mean f) ^ 2 := by
  let m := P.mean f
  change (∑ x, P.mass x * (f x - m) ^ 2) = _
  have expand (x : σ) : P.mass x * (f x - m) ^ 2 =
      P.mass x * f x ^ 2 - (2 * m) * (P.mass x * f x) + P.mass x * m ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, P.mass_sum, one_mul]
  change P.mean (fun x => f x ^ 2) - (2 * m) * m + m ^ 2 = _
  dsimp [m]
  ring

theorem sq_mean_le_mean_sq {σ : Type*} [Fintype σ] (P : ReversibleChain σ) (f : σ → ℝ) :
    (P.mean f) ^ 2 ≤ P.mean (fun x => f x ^ 2) := by
  have nonneg : 0 ≤ P.variance f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.mass_pos x).le (sq_nonneg _)
  rw [variance_eq_moment] at nonneg
  exact sub_nonneg.mp nonneg

/-- Variance under a product law is bounded by the sum of the expected
variances along the two coordinate fibers. -/
theorem coordinateProduct_variance_le (f : α × β → ℝ) :
    (C.coordinateProduct D t ht ht₁).variance f ≤
      D.mean (fun y => C.variance (fun x => f (x, y))) +
      C.mean (fun x => D.variance (fun y => f (x, y))) := by
  let middle (x : α) := D.mean (fun y => f (x, y))
  have total : (C.coordinateProduct D t ht ht₁).variance f =
      C.mean (fun x => D.variance (fun y => f (x, y))) + C.variance middle := by
    simp_rw [variance_eq_moment, C.coordinateProduct_mean D ht ht₁, mean_sub]
    change C.mean (fun x => D.mean (fun y => f (x, y) ^ 2)) - (C.mean middle) ^ 2 = _
    ring
  have swap : C.mean middle = D.mean (fun y => C.mean (fun x => f (x, y))) :=
    (C.coordinateProduct_mean D ht ht₁ f).symm.trans (C.coordinateProduct_mean_swap D ht ht₁ f)
  have fixed (x : α) : middle x - C.mean middle =
      D.mean (fun y => f (x, y) - C.mean (fun z => f (z, y))) := by
    rw [mean_sub, ← swap]
  have middle_le : C.variance middle ≤ D.mean (fun y => C.variance (fun x => f (x, y))) := by
    unfold variance
    rw [← C.coordinateProduct_mean_swap D ht ht₁
      (fun p => (f p - C.mean (fun z => f (z, p.2))) ^ 2), C.coordinateProduct_mean D ht ht₁]
    exact mean_mono C fun x => by rw [fixed]; exact sq_mean_le_mean_sq D _
  rw [total, add_comm]
  exact add_le_add middle_le le_rfl

/-- Tensorize a common energy-to-variance lower bound after scaling by
the coordinate selection probabilities. -/
theorem le_coordinateProduct_spectralGap {a b r : ℝ} (hr : 0 ≤ r)
    (ha : (a : EReal) ≤ C.spectralGap) (hb : (b : EReal) ≤ D.spectralGap)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (left : r ≤ t * a) (right : r ≤ (1 - t) * b) :
    (r : EReal) ≤ (C.coordinateProduct D t ht ht₁).spectralGap := by
  refine (le_spectralGap_iff _ hr).2 fun f => ?_
  rw [C.coordinateProduct_dirichlet D ht ht₁]
  calc
    _ ≤ r * (D.mean (fun y => C.variance (fun x => f (x, y))) +
        C.mean (fun x => D.variance (fun y => f (x, y)))) :=
      mul_le_mul_of_nonneg_left (C.coordinateProduct_variance_le D ht ht₁ f) hr
    _ ≤ _ := by
      rw [mul_add, ← mean_scale, ← mean_scale, ← mean_scale, ← mean_scale]
      refine add_le_add (mean_mono D fun y => ?_) (mean_mono C fun x => ?_)
      · calc
          _ ≤ (t * a) * C.variance (fun x => f (x, y)) := mul_le_mul_of_nonneg_right left
            (Finset.sum_nonneg fun i _ => mul_nonneg (C.mass_pos i).le (sq_nonneg _))
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((C.le_spectralGap_iff ha₀).mp ha _) ht
      · calc
          _ ≤ ((1 - t) * b) * D.variance (fun y => f (x, y)) := mul_le_mul_of_nonneg_right right
            (Finset.sum_nonneg fun i _ => mul_nonneg (D.mass_pos i).le (sq_nonneg _))
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((D.le_spectralGap_iff hb₀).mp hb _) (sub_nonneg.mpr ht₁)

end Hstar.ReversibleChain

namespace Hstar.ReversibleChain

universe u

/-- The first `n + 1` coordinate types, represented by nested pairs. -/
@[reducible] def ProductState (σ : ℕ → Type u) : ℕ → Type u
  | 0 => σ 0
  | n + 1 => σ (n + 1) × ProductState σ n

@[reducible] instance productStateFintype {σ : ℕ → Type u} [∀ i, Fintype (σ i)] :
    (n : ℕ) → Fintype (ProductState σ n)
  | 0 => inferInstanceAs (Fintype (σ 0))
  | n + 1 =>
    letI : Fintype (ProductState σ n) := productStateFintype n
    inferInstanceAs (Fintype (σ (n + 1) × ProductState σ n))

theorem coordinateWeight_nonneg (n : ℕ) : 0 ≤ (1 : ℝ) / (n + 2) := by positivity

theorem coordinateWeight_le_one (n : ℕ) : (1 : ℝ) / (n + 2) ≤ 1 := by
  rw [div_le_iff₀ (by positivity), one_mul]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Uniformly select one of the first `n + 1` coordinate chains and take a step. -/
noncomputable def uniformProduct {σ : ℕ → Type u} [∀ i, Fintype (σ i)]
    (chains : ∀ i, ReversibleChain (σ i)) : (n : ℕ) → ReversibleChain (ProductState σ n)
  | 0 => chains 0
  | n + 1 => (chains (n + 1)).coordinateProduct (uniformProduct chains n) (1 / (n + 2 : ℝ))
      (by exact coordinateWeight_nonneg n) (by exact coordinateWeight_le_one n)

theorem le_uniformProduct_spectralGap {σ : ℕ → Type u} [∀ i, Fintype (σ i)]
    (chains : ∀ i, ReversibleChain (σ i)) {a : ℝ} (ha : 0 ≤ a)
    (lower : ∀ i, (a : EReal) ≤ (chains i).spectralGap) (n : ℕ) :
    ((a / (n + 1 : ℝ) : ℝ) : EReal) ≤ (uniformProduct chains n).spectralGap := by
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
      (chains (n + 1)).le_coordinateProduct_spectralGap (uniformProduct chains n)
        (coordinateWeight_nonneg n) (coordinateWeight_le_one n) (by positivity)
        (lower (n + 1)) ih ha (by positivity) left.le right.le

end Hstar.ReversibleChain
