module

public import Hstar.ForMathlib.MarkovSearch

/-!
# Finite-horizon hitting from stationary mass and witnessed paths

An initial atom can hit a rare set only at a rate controlled by its target
mass relative to the mass of the start. Conversely, uniform access in a
fixed block gives geometric survival at block boundaries.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] [DecidableEq α] (C : ReversibleChain α)

/-- Probability of reaching the target by the given number of steps. -/
noncomputable def hitBy (A : Finset α) (n : ℕ) (x : α) : ℝ := 1 - C.survival A n x

theorem survival_le_one (A : Finset α) (n : ℕ) (x : α) : C.survival A n x ≤ 1 := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ A <;> simp [survival, hx]
  | succ n ih =>
    by_cases hx : x ∈ A
    · simp [survival, hx]
    · rw [survival, ite_eq_right hx, ← C.kernel_sum x]
      calc
        _ ≤ ∑ y ∈ Aᶜ, C.kernel x y :=
          Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (C.kernel_nonneg x y) (ih y)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => C.kernel_nonneg x y)

theorem hitBy_nonneg (A : Finset α) (n : ℕ) (x : α) : 0 ≤ C.hitBy A n x :=
  sub_nonneg.mpr (C.survival_le_one A n x)

theorem hitBy_eq_one (A : Finset α) {x : α} (hx : x ∈ A) (n : ℕ) : C.hitBy A n x = 1 := by
  simp [hitBy, C.survival_eq_zero A hx]

theorem hitBy_succ_of_not_mem (A : Finset α) {x : α} (hx : x ∉ A) (n : ℕ) :
    C.hitBy A (n + 1) x = ∑ y, C.kernel x y * C.hitBy A n y := by
  simp only [hitBy, survival, ite_eq_right hx, mul_sub, mul_one, Finset.sum_sub_distrib, C.kernel_sum]
  congr 1
  have zero : ∑ y ∈ A, C.kernel x y * C.survival A n y = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [C.survival_eq_zero A hy, mul_zero]
  rw [← Finset.sum_add_sum_compl A (fun y => C.kernel x y * C.survival A n y), zero, zero_add]

/-- A stationary union bound, converted to a point start. This works even
when some initial states never reach the target. -/
theorem hitBy_le_of_stationary_mass (A : Finset α) (n : ℕ) (x : α) :
    C.hitBy A n x ≤ ((n + 1 : ℝ) * ∑ y ∈ A, C.mass y) / C.mass x := by
  have stepMean (f : α → ℝ) :
      C.mean (fun x => ∑ y, C.kernel x y * f y) = C.mean f := by
    simp only [mean, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, C.stationary]
  have split (m : ℕ) (z : α) :
      C.hitBy A (m + 1) z ≤ (if z ∈ A then 1 else 0) + ∑ y, C.kernel z y * C.hitBy A m y := by
    by_cases hz : z ∈ A
    · rw [C.hitBy_eq_one A hz, ite_eq_left hz]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ =>
        mul_nonneg (C.kernel_nonneg z y) (C.hitBy_nonneg A m y))
    · rw [C.hitBy_succ_of_not_mem A hz, ite_eq_right hz, zero_add]
  have bound (m : ℕ) : C.mean (C.hitBy A m) ≤ (m + 1 : ℝ) * ∑ y ∈ A, C.mass y := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, mean, hitBy, survival]
      have point (x : α) : C.mass x * (1 - if x ∈ A then 0 else 1) =
          if x ∈ A then C.mass x else 0 := by
        by_cases hx : x ∈ A <;> simp [hx]
      simp only [point, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, le_refl]
    | succ m ih =>
      calc
        _ ≤ C.mean (fun z => (if z ∈ A then 1 else 0) + ∑ y, C.kernel z y * C.hitBy A m y) := by
          exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (split m z) (C.mass_pos z).le
        _ = (∑ y ∈ A, C.mass y) + C.mean (C.hitBy A m) := by
          have splitMean (f g : α → ℝ) : C.mean (fun x => f x + g x) = C.mean f + C.mean g := by
            simp only [mean, mul_add, Finset.sum_add_distrib]
          rw [splitMean, stepMean]
          simp only [mean, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ ≤ _ := by
          rw [Nat.cast_succ]
          linarith only [ih]
  apply (le_div_iff₀ (C.mass_pos x)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun y => C.mass y * C.hitBy A n y)
    (fun y _ => mul_nonneg (C.mass_pos y).le (C.hitBy_nonneg A n y)) (Finset.mem_univ x)).trans (bound n)

/-- Hitting only depends on target membership within the start's invariant
set. -/
theorem hitBy_eq_of_invariant (A B : Finset α) (S : Set α)
    (closed : ∀ x ∈ S, ∀ y ∉ S, C.kernel x y = 0) (agree : ∀ x ∈ S, x ∈ A ↔ x ∈ B)
    (n : ℕ) {x : α} (hx : x ∈ S) : C.hitBy A n x = C.hitBy B n x := by
  classical
  induction n generalizing x with
  | zero => simp only [hitBy, survival, agree x hx]
  | succ n ih =>
    by_cases ha : x ∈ A
    · rw [C.hitBy_eq_one A ha, C.hitBy_eq_one B ((agree x hx).mp ha)]
    · rw [C.hitBy_succ_of_not_mem A ha, C.hitBy_succ_of_not_mem B (ha ∘ (agree x hx).mpr)]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · rw [ih hy]
      · simp only [closed x hx y hy, zero_mul]

/-- A two-edge witness gives a product lower bound on hitting by time two,
even when the intermediate state already qualifies as a hit. -/
theorem mul_kernel_le_hitBy_two (A : Finset α) (x z : α) {y : α} (hy : y ∈ A) :
    C.kernel x z * C.kernel z y ≤ C.hitBy A 2 x := by
  have leOne (s t : α) : C.kernel s t ≤ 1 := by
    rw [← C.kernel_sum s]
    exact Finset.single_le_sum (fun u _ => C.kernel_nonneg s u) (Finset.mem_univ t)
  by_cases hx : x ∈ A
  · rw [C.hitBy_eq_one A hx]
    exact (mul_le_of_le_one_right (C.kernel_nonneg x z) (leOne z y)).trans (leOne x z)
  · rw [show (2 : ℕ) = 1 + 1 by decide, C.hitBy_succ_of_not_mem A hx]
    refine le_trans (b := C.kernel x z * C.hitBy A 1 z)
      (mul_le_mul_of_nonneg_left ?_ (C.kernel_nonneg x z)) ?_
    · by_cases hz : z ∈ A
      · rw [C.hitBy_eq_one A hz]
        exact leOne z y
      · rw [show (1 : ℕ) = 0 + 1 by decide, C.hitBy_succ_of_not_mem A hz]
        have single := Finset.single_le_sum (f := fun w => C.kernel z w * C.hitBy A 0 w)
          (fun w _ => mul_nonneg (C.kernel_nonneg z w) (C.hitBy_nonneg A 0 w)) (Finset.mem_univ y)
        simpa only [C.hitBy_eq_one A hy, mul_one] using single
    · exact Finset.single_le_sum
        (fun w _ => mul_nonneg (C.kernel_nonneg x w) (C.hitBy_nonneg A 1 w)) (Finset.mem_univ z)

/-- A uniform success probability in one block gives a geometric bound for
any number of blocks. -/
theorem survival_mul_le_geometric (A : Finset α) (m : ℕ) {δ : ℝ} (hδ : δ ≤ 1)
    (block : ∀ x, δ ≤ C.hitBy A m x) (k : ℕ) (x : α) :
    C.survival A (m * k) x ≤ (1 - δ) ^ k := by
  have combine (a b : ℕ) {r : ℝ} (hr : 0 ≤ r) (bound : ∀ z, C.survival A a z ≤ r) (x : α) :
      C.survival A (a + b) x ≤ r * C.survival A b x := by
    induction b generalizing x with
    | zero =>
      by_cases hx : x ∈ A
      · simp [C.survival_eq_zero A hx]
      · simpa [survival, hx, Nat.add_zero] using bound x
    | succ b ih =>
      by_cases hx : x ∈ A
      · simp [C.survival_eq_zero A hx]
      · simp only [survival, ite_eq_right hx, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (ih z) (C.kernel_nonneg x z)
  induction k generalizing x with
  | zero => simpa using C.survival_le_one A 0 x
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    refine (combine (m * k) m (pow_nonneg (sub_nonneg.mpr hδ) _) ih x).trans ?_
    exact mul_le_mul_of_nonneg_left (by have h := block x; unfold hitBy at h; linarith)
      (pow_nonneg (sub_nonneg.mpr hδ) _)

end Hstar.ReversibleChain
