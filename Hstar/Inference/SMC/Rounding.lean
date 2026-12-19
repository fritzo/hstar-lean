module

public import Hstar.Inference.SMC.Growing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Tail-sensitive systematic resampling on expanding caches
-/

@[expose] public section

namespace Hstar.Inference.SMC.Growing

variable {J : Type*} [Fintype J] [LinearOrder J] {n : ℕ} {x : J → ℝ}

private theorem cumulative (s : ℝ) (n : ℕ) (x : J → ℝ) (A : Finset J)
    (down : ∀ i ∈ A, ∀ j < i, j ∈ A) :
    ∑ j ∈ A, systematic n s x j =
      ((⌊n * (∑ j ∈ A, x j) + s⌋ : ℝ) - ⌊s⌋) / n := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A hi ih =>
    have h : a ∉ A := fun ha => (hi a ha).false
    have prev : ∀ i ∈ A, ∀ j < i, j ∈ A := by
      intro i hia j hj
      have hj' := down i (Finset.mem_insert_of_mem hia) j hj
      exact (Finset.mem_insert.mp hj').resolve_left (hj.trans (hi i hia)).ne
    have eq : left x a = ∑ i ∈ A, x i := by
      unfold left
      apply congrArg (fun t : Finset J => ∑ i ∈ t, x i)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun lt => (Finset.mem_insert.mp (down a (Finset.mem_insert_self _ _) i lt)).resolve_left
        lt.ne, hi i⟩
    rw [Finset.sum_insert h, ih prev, Finset.sum_insert h, systematic, eq, add_comm (x a)]
    ring

theorem systematic_sum (hn : 0 < n) (s : ℝ) (hx : ∑ j, x j = 1) :
    ∑ j, systematic n s x j = 1 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [cumulative s n x Finset.univ (fun _ _ j _ => Finset.mem_univ j), hx, mul_one,
    Int.floor_natCast_add]
  simp [h]

theorem systematic_nonneg (s : ℝ) (px : ∀ j, 0 ≤ x j) (n : ℕ) (j : J) :
    0 ≤ systematic n s x j := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (px j)) (Nat.cast_nonneg n)) s))

private theorem deficit (hn : 0 < n) (s : ℝ) (px : ∀ j, 0 ≤ x j) (f : J → ℝ) (hf : Test f) :
    (∑ j, x j * f j) - ∑ j, systematic n s x j * f j ≤ ∑ j, min (x j) (1 / (n : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sub_mul]
  have h : x j - systematic n s x j ≤ min (x j) (1 / (n : ℝ)) :=
    le_min (sub_le_self _ (systematic_nonneg s px n j))
      (abs_sub_le_iff.mp (systematic_error hn s x j)).2
  exact (mul_le_mul_of_nonneg_right h (hf j).1).trans
    (mul_le_of_le_one_right (le_min (px j) (by positivity)) (hf j).2)

/-- Uniform test error depends on the mass in small cells rather than
their number. The offset is unrestricted. -/
theorem systematic_tail (hn : 0 < n) (s : ℝ) (px : ∀ j, 0 ≤ x j) (hx : ∑ j, x j = 1)
    (f : J → ℝ) (hf : Test f) :
    |(∑ j, x j * f j) - ∑ j, systematic n s x j * f j| ≤ ∑ j, min (x j) (1 / (n : ℝ)) := by
  refine abs_sub_le_iff.mpr ⟨deficit hn s px f hf, ?_⟩
  have h := deficit hn s px (fun j => 1 - f j)
    (fun j => ⟨sub_nonneg.mpr (hf j).2, sub_le_self _ (hf j).1⟩)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hx, systematic_sum hn s hx] at h
  linarith

omit [LinearOrder J] in
/-- A small high-mass core suffices even when the number of cached
states is much larger than the particle count. -/
theorem core_bound [DecidableEq J] (s : Finset J) (x : J → ℝ) (n : ℕ) :
    ∑ j, min (x j) (1 / (n : ℝ)) ≤ s.card / (n : ℝ) + ∑ j ∈ sᶜ, x j := by
  rw [← Finset.sum_add_sum_compl s]
  refine add_le_add ((Finset.sum_le_sum fun i _ => min_le_right (x i) (1 / (n : ℝ))).trans_eq ?_)
    (Finset.sum_le_sum fun i _ => min_le_left _ _)
  simp [div_eq_mul_inv]

omit [LinearOrder J] in
/-- The same fractional moment as in discovery controls rounding,
independently of the order and the size of the table. -/
theorem rounding_rate (hn : 0 < n) (px : ∀ j, 0 ≤ x j)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, min (x j) (1 / (n : ℝ)) ≤ (∑ j, x j ^ (1 - b)) / (n : ℝ) ^ b := by
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have py := px j
  have iden : x j ^ (1 - b) * x j ^ b = x j := by
    rw [← Real.rpow_add_of_nonneg py (sub_nonneg.mpr hb.2) hb.1, sub_add_cancel, Real.rpow_one]
  rw [div_eq_mul_inv (x j ^ (1 - b)), ← Real.inv_rpow pn.le, ← one_div]
  rcases le_total (x j) (1 / (n : ℝ)) with h | h
  · rw [min_eq_left h]
    calc
      _ = x j ^ (1 - b) * x j ^ b := iden.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow py h hb.1) (Real.rpow_nonneg py _)
  · rw [min_eq_right h]
    calc
      _ = (1 / (n : ℝ)) ^ (1 - b) * (1 / (n : ℝ)) ^ b := by
        rw [← Real.rpow_add (by positivity : 0 < 1 / (n : ℝ)), sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h
        (sub_nonneg.mpr hb.2)) (by positivity)

/-- Per-row rounding error in test form. An exact propagation of the
rounded masses through a stochastic matrix uses a test pulled back to
the source cells. -/
theorem rounded_move {I : Type*} {q g q' : I → ℝ} (K : (I → ℝ) → I → ℝ)
    (hn : 0 < n) (s : ℝ) (px : ∀ j, 0 ≤ x j) (hx : ∑ j, x j = 1)
    (pull : (I → ℝ) → J → ℝ) (valid : ∀ f, Test f → Test (pull f))
    (before : ∀ f, Test f → bayes q g (K f) = ∑ j, x j * pull f j)
    (after : ∀ f, Test f → mass q' f = ∑ j, systematic n s x j * pull f j) :
    ∀ f, Test f → |bayes q g (K f) - mass q' f| ≤ ∑ j, min (x j) (1 / (n : ℝ)) := by
  intro f hf
  rw [before f hf, after f hf]
  exact systematic_tail hn s px hx _ (valid f hf)

omit [LinearOrder J] in
/-- Any empirical law supported on at most n points of a uniform table
with 2n states misses at least half of the target in a bounded test. -/
theorem flat_obstruction (hn : 0 < n) (size : Fintype.card J = 2 * n)
    (s : Finset J) (hs : s.card ≤ n) (y : J → ℝ) (supp : ∀ j ∉ s, y j = 0) :
    ∃ f : J → ℝ, Test f ∧
      1 / 2 ≤ (∑ j, (1 / (Fintype.card J : ℝ)) * f j) - ∑ j, y j * f j := by
  classical
  let f (j : J) : ℝ := if j ∈ s then 0 else 1
  refine ⟨f, fun j => by unfold f; split <;> simp, ?_⟩
  have z (j : J) : y j * f j = 0 := by
    by_cases hj : j ∈ s
    · simp [f, hj]
    · simp [supp j hj]
  have count : ∑ j, f j = (sᶜ.card : ℝ) := by
    rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero (s := s)
      (fun j hj => show f j = 0 from ite_eq_left hj), zero_add]
    calc
      _ = ∑ _ ∈ sᶜ, (1 : ℝ) := Finset.sum_congr rfl fun j hj =>
        ite_eq_right (Finset.mem_compl.mp hj)
      _ = _ := by simp
  simp only [z, Finset.sum_const_zero, sub_zero, ← Finset.mul_sum, count, size, Nat.cast_mul,
    Nat.cast_ofNat]
  have h : (n : ℝ) ≤ sᶜ.card := by exact_mod_cast (show n ≤ sᶜ.card by rw [Finset.card_compl, size]; omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  linarith

end Hstar.Inference.SMC.Growing
