module

public import Hstar.ForMathlib.MarkovConstants
import Hstar.ForMathlib.MarkovComparison

/-!
# Compute-normalized extraction on a two-class model

Each class has one representative per positive size. Extraction discounts
each additional unit of size by the same factor. Only the representative
of size two enables a move to the other class.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators

namespace Hstar.Diffusion

/-- The unnormalized size penalty at inverse temperature `β`. -/
noncomputable def sizeWeight (β : ℝ) (size : ℕ) : ℝ := Real.exp (-β * (size : ℝ))

/-- Normalize the size penalty on a finite set of representatives. -/
noncomputable def finiteExtractionMass {α : Type*} [Fintype α] (size : α → ℕ) (β : ℝ) (x : α) : ℝ :=
  sizeWeight β (size x) / ∑ y, sizeWeight β (size y)

/-- At the hot limit every finite representative has equal mass. -/
theorem finiteExtractionMass_zero {α : Type*} [Fintype α] (size : α → ℕ) (x : α) :
    finiteExtractionMass size 0 x = (Fintype.card α : ℝ)⁻¹ := by
  simp [finiteExtractionMass, sizeWeight, one_div]

/-- In the infinite toy fiber, level `n` has cost `n + 1` and the same
law is used in both semantic classes. -/
noncomputable def geometricExtraction (r : ℝ) (n : ℕ) : ℝ := (1 - r) * r ^ n

theorem geometricExtraction_sum {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (geometricExtraction r) 1 := by
  change HasSum (fun n : ℕ => (1 - r) * r ^ n) 1
  have pos : 1 - r ≠ 0 := by linarith
  simpa only [geometricExtraction, mul_inv_cancel₀ pos] using
    (hasSum_geometric_of_lt_one hr hr₁).mul_left (1 - r)

theorem geometricExtraction_eq_sizeWeight {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    geometricExtraction (Real.exp (-β)) n =
      sizeWeight β (n + 1) / ∑' j : ℕ, sizeWeight β (j + 1) := by
  let r := Real.exp (-β)
  have rpos : 0 < r := Real.exp_pos _
  have rlt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have wt (j : ℕ) : sizeWeight β (j + 1) = r * r ^ j := by
    rw [sizeWeight, Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_comm (-β), Real.exp_nat_mul]
    exact mul_comm _ _
  simp only [wt, tsum_mul_left, tsum_geometric_of_lt_one rpos.le rlt]
  unfold geometricExtraction
  change (1 - r) * r ^ n = _
  field_simp [rpos.ne', show 1 - r ≠ 0 by linarith]

/-- Mean cost under the normalized law. -/
noncomputable def geometricMeanSize (r : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) * geometricExtraction r n

theorem geometricMeanSize_eq {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    geometricMeanSize r = (1 - r)⁻¹ := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
  have series := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hr hr₁)
  have scaled := series.mul_left (1 - r)
  have rearrange (n : ℕ) : (n + 1 : ℝ) * geometricExtraction r n = (1 - r) * (n * r ^ n + r ^ n) := by
    unfold geometricExtraction
    ring
  simp only [geometricMeanSize, rearrange]
  rw [scaled.tsum_eq]
  field_simp [show 1 - r ≠ 0 by linarith]
  ring

/-- The semantic chain flips precisely when extraction picks its size-two
representative. Its two classes have equal stationary mass. -/
noncomputable def geometricQuotient (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) : ReversibleChain Bool := by
  let p := geometricExtraction r 1
  have hp : 0 ≤ p := by dsimp [p, geometricExtraction]; positivity
  have hp₁ : p ≤ 1 := by dsimp [p, geometricExtraction]; nlinarith [sq_nonneg r]
  exact ReversibleChain.ofKernel (fun _ => 1 / 2) (fun x y => if x = y then 1 - p else p)
    (by intro; norm_num) (by norm_num)
    (fun x y => by
      split
      · exact sub_nonneg.mpr hp₁
      · exact hp)
    (by intro x; cases x <;> simp)
    (by intro x y; simp [eq_comm])

theorem geometricQuotient_gap {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (geometricQuotient r hr hr₁).spectralGap = ((2 * geometricExtraction r 1 : ℝ) : EReal) := by
  let C := geometricQuotient r hr hr₁
  let p := geometricExtraction r 1
  have hp : 0 ≤ p := by dsimp [p, geometricExtraction]; positivity
  have energy (f : Bool → ℝ) : C.dirichlet f f = (p / 2) * (f false - f true) ^ 2 := by
    simp only [C, ReversibleChain.dirichlet, Fintype.sum_bool, geometricQuotient, ReversibleChain.ofKernel,
      ite_true, Bool.false_eq_true, ite_false, Bool.true_eq_false]
    ring
  have var (f : Bool → ℝ) : C.variance f = (f false - f true) ^ 2 / 4 := by
    simp only [C, ReversibleChain.variance, ReversibleChain.mean, Fintype.sum_bool,
      geometricQuotient, ReversibleChain.ofKernel]
    ring
  change C.spectralGap = ((2 * p : ℝ) : EReal)
  apply le_antisymm
  · let f : Bool → ℝ := fun b => if b then 1 else 0
    have pos : 0 < C.variance f := by rw [var]; norm_num [f]
    let ratio (g : {g : Bool → ℝ // 0 < C.variance g}) : EReal := ↑(C.dirichlet g.val g.val / C.variance g.val)
    have upper : C.spectralGap ≤ ratio ⟨f, pos⟩ := iInf_le ratio ⟨f, pos⟩
    have value : ratio ⟨f, pos⟩ = ((2 * p : ℝ) : EReal) := by
      change ((C.dirichlet f f / C.variance f : ℝ) : EReal) = _
      rw [var, energy]
      norm_num [f]
      congr 1
      ring
    exact upper.trans_eq value
  · apply (C.le_spectralGap_iff (mul_nonneg (by norm_num) hp)).mpr
    intro f
    rw [var, energy]
    apply le_of_eq
    ring

/-- The exact gap divided by mean cost, as a function of the per-level
discount. This formula extends continuously to both endpoints. -/
noncomputable def normalizedRate (r : ℝ) : ℝ := 2 * r * (1 - r) ^ 2

theorem geometricQuotient_rate_eq {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (geometricQuotient r hr hr₁.le).spectralGap.toReal / geometricMeanSize r = normalizedRate r := by
  rw [geometricQuotient_gap, EReal.toReal_coe, geometricMeanSize_eq hr hr₁]
  simp only [geometricExtraction, pow_one, normalizedRate, div_inv_eq_mul]
  ring

theorem normalizedRate_max_iff {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    normalizedRate r ≤ normalizedRate (1 / 3) ∧
      (normalizedRate r = normalizedRate (1 / 3) ↔ r = 1 / 3) := by
  have loss : normalizedRate (1 / 3) - normalizedRate r =
      2 * (r - 1 / 3) ^ 2 * (4 / 3 - r) := by unfold normalizedRate; ring
  have strict : 0 < 4 / 3 - r := by linarith
  constructor
  · rw [← sub_nonneg, loss]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) strict.le
  · constructor
    · intro equal
      by_contra ne
      have pos : 0 < 2 * (r - 1 / 3) ^ 2 * (4 / 3 - r) :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) strict
      rw [← loss, equal, sub_self] at pos
      exact (lt_irrefl 0) pos
    · rintro rfl
      rfl

theorem normalizedRate_exp_max_iff {β : ℝ} (hβ : 0 ≤ β) :
    normalizedRate (Real.exp (-β)) ≤ normalizedRate (Real.exp (-Real.log 3)) ∧
      (normalizedRate (Real.exp (-β)) = normalizedRate (Real.exp (-Real.log 3)) ↔ β = Real.log 3) := by
  have reference : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  obtain ⟨bound, equality⟩ := normalizedRate_max_iff (Real.exp_pos (-β)).le
    (Real.exp_le_one_iff.mpr (by linarith))
  rw [reference]
  refine ⟨bound, equality.trans ?_⟩
  rw [← reference, Real.exp_eq_exp, neg_inj]

theorem normalizedRate_exp_endpoints :
    Tendsto (fun β : ℝ => normalizedRate (Real.exp (-β))) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ => normalizedRate (Real.exp (-β))) atTop (𝓝 0) := by
  have cont : Continuous normalizedRate := by unfold normalizedRate; fun_prop
  constructor
  · have h := (cont.comp (Real.continuous_exp.comp continuous_neg)).continuousAt (x := (0 : ℝ))
    simpa [ContinuousAt, Function.comp_def, normalizedRate] using h
  · have h := (cont.continuousAt (x := (0 : ℝ))).tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    simpa [Function.comp_def, normalizedRate] using h

/-- Gap divided by expected cost when both fibers are cut off after the
first `n` levels. The same partition function divides the flip probability
and expected cost, and therefore cancels when `n` is at least two. -/
noncomputable def finiteGeometricRate (r : ℝ) (n : ℕ) : ℝ :=
  2 * r / ∑ j ∈ Finset.range n, (j + 1 : ℝ) * r ^ j

theorem finiteGeometricRate_eq_div {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    let Z := ∑ j ∈ Finset.range n, r ^ j
    finiteGeometricRate r n = (2 * (r / Z)) / ((∑ j ∈ Finset.range n, (j + 1 : ℝ) * r ^ j) / Z) := by
  intro Z
  have nonzero : Z ≠ 0 := by
    have one : (1 : ℝ) ≤ Z := by
      simpa only [pow_zero] using Finset.single_le_sum (f := fun j : ℕ => r ^ j)
        (fun j _ => pow_nonneg hr j) (Finset.mem_range.mpr (show 0 < n by omega))
    linarith
  unfold finiteGeometricRate
  rw [← mul_div_assoc, div_div_div_cancel_right₀ nonzero]

theorem tendsto_finiteGeometricRate {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Tendsto (finiteGeometricRate r) atTop (𝓝 (normalizedRate r)) := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
  have raw := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hr hr₁)
  have sum : HasSum (fun n : ℕ => (n + 1 : ℝ) * r ^ n) ((1 - r)⁻¹ ^ 2) := by
    have val : r / (1 - r) ^ 2 + (1 - r)⁻¹ = (1 - r)⁻¹ ^ 2 := by
      field_simp [show 1 - r ≠ 0 by linarith]
      ring
    rw [← val]
    simpa only [add_mul, one_mul] using raw
  have nonzero : (1 - r)⁻¹ ^ 2 ≠ 0 := by positivity
  have tend : Tendsto (finiteGeometricRate r) atTop (𝓝 (2 * r / (1 - r)⁻¹ ^ 2)) :=
    tendsto_const_nhds.div sum.tendsto_sum_nat nonzero
  simpa only [normalizedRate, div_eq_mul_inv, ← inv_pow, inv_inv] using tend

end Hstar.Diffusion
