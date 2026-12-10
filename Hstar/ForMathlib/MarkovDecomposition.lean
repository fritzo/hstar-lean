module

public import Hstar.ForMathlib.MarkovTilt
import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovProduct
import Mathlib.Algebra.BigOperators.Field

/-!
# Spectral gaps of decomposable finite chains

The variance splits into the variance of the conditional means and the
average conditional variance. The energy of the conditional means is
controlled by the crossing-edge energy and the largest exit probability.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] (C : ReversibleChain α)
variable (q : α → β) (hq : Function.Surjective q)

/-- The finite type of states that project to a given class. -/
@[instance_reducible] noncomputable def fiberFintype (q : α → β) (b : β) : Fintype {x : α // q x = b} :=
  Fintype.ofFinite _

attribute [local instance] fiberFintype

section Fibers

variable [Fintype β]

/-- Restrict to a fiber by rejecting moves out of it. -/
noncomputable def fiberChain (b : β) : ReversibleChain {x : α // q x = b} :=
  @condition α _ C {x | q x = b} (fiberFintype q b) (by exact hq b)

omit [Fintype β] in
theorem fiberChain_kernel_ne (b : β) {x y : {x : α // q x = b}} (h : x ≠ y) :
    (C.fiberChain q hq b).kernel x y = C.kernel x y :=
  @condition_kernel_ne α _ C {x | q x = b} (fiberFintype q b) (hq b) x y h

omit [Fintype β] in
private theorem sumFiber_eq_sum_subtype (b : β) (f : α → ℝ) :
    sumFiber q f b = ∑ x : {x : α // q x = b}, f x := by
  classical
  unfold sumFiber
  exact Finset.sum_subtype (Finset.univ.filter (fun x => q x = b))
    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f

theorem quotient_mass_mul_fiberChain_mass (b : β) (x : {x : α // q x = b}) :
    (C.quotient q hq).mass b * (C.fiberChain q hq b).mass x = C.mass x := by
  classical
  have normalizer : C.mean (testWeight {x | q x = b}) = (C.quotient q hq).mass b := by
    simp only [mean, testWeight, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rfl
  change (C.quotient q hq).mass b *
    ((C.mass x * testWeight {x | q x = b} x) / C.mean (testWeight {x | q x = b})) = _
  rw [normalizer]
  simp only [testWeight, Set.mem_ofPred_eq, x.property, ite_true, mul_one]
  field_simp [((C.quotient q hq).mass_pos b).ne']

theorem quotient_mass_mul_fiberChain_flow_ne (b : β) {x y : {x : α // q x = b}} (h : x ≠ y) :
    (C.quotient q hq).mass b * (C.fiberChain q hq b).flow x y = C.flow x y := by
  rw [← (C.fiberChain q hq b).mass_mul_kernel, ← mul_assoc, C.quotient_mass_mul_fiberChain_mass,
    C.fiberChain_kernel_ne q hq b h, C.mass_mul_kernel]

/-- Conditional stationary mean on each fiber. -/
noncomputable def fiberMean (f : α → ℝ) (b : β) : ℝ :=
  (C.fiberChain q hq b).mean (fun x => f x)

theorem quotient_mass_mul_fiberMean (f : α → ℝ) (b : β) :
    (C.quotient q hq).mass b * C.fiberMean q hq f b = sumFiber q (fun x => C.mass x * f x) b := by
  rw [sumFiber_eq_sum_subtype q]
  simp only [fiberMean, mean, Finset.mul_sum, ← mul_assoc, C.quotient_mass_mul_fiberChain_mass]

theorem quotient_mean_fiberMean (f : α → ℝ) : (C.quotient q hq).mean (C.fiberMean q hq f) = C.mean f := by
  simp only [mean, C.quotient_mass_mul_fiberMean, sum_sumFiber]

/-- Average conditional variance, using the quotient stationary probabilities. -/
noncomputable def withinVariance (f : α → ℝ) : ℝ :=
  (C.quotient q hq).mean (fun b => (C.fiberChain q hq b).variance (fun x => f x))

theorem withinVariance_eq_mean (f : α → ℝ) :
    C.withinVariance q hq f = C.mean (fun x => (f x - C.fiberMean q hq f (q x)) ^ 2) := by
  change (∑ b, (C.quotient q hq).mass b * ∑ x : {x : α // q x = b},
    (C.fiberChain q hq b).mass x * (f x - C.fiberMean q hq f b) ^ 2) = _
  simp only [Finset.mul_sum, ← mul_assoc, C.quotient_mass_mul_fiberChain_mass]
  unfold mean
  rw [← sum_sumFiber q]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sumFiber_eq_sum_subtype q]
  exact Finset.sum_congr rfl fun x _ => by simp only [x.property]

theorem withinVariance_nonneg (f : α → ℝ) : 0 ≤ C.withinVariance q hq f := by
  rw [C.withinVariance_eq_mean q hq]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _)

/-- Law of total variance for a finite reversible quotient. -/
theorem variance_eq_quotient_add_within (f : α → ℝ) :
    C.variance f = (C.quotient q hq).variance (C.fiberMean q hq f) + C.withinVariance q hq f := by
  have split : C.withinVariance q hq f =
      C.mean (fun x => f x ^ 2) - (C.quotient q hq).mean (fun b => (C.fiberMean q hq f b) ^ 2) := by
    simp only [withinVariance, variance_eq_moment]
    change (C.quotient q hq).mean (fun b =>
      C.fiberMean q hq (fun x => f x ^ 2) b - (C.fiberMean q hq f b) ^ 2) = _
    rw [mean_sub, C.quotient_mean_fiberMean]
  rw [split, C.variance_eq_moment f, (C.quotient q hq).variance_eq_moment, C.quotient_mean_fiberMean]
  ring

/-- Average energy of the restrictions to the fibers. -/
noncomputable def withinDirichlet (f : α → ℝ) : ℝ :=
  (C.quotient q hq).mean (fun b => (C.fiberChain q hq b).dirichlet (fun x => f x) (fun x => f x))

/-- The smallest spectral gap among the restrictions, allowing infinite gaps
for singleton fibers. -/
noncomputable def fiberGap : EReal := ⨅ b, (C.fiberChain q hq b).spectralGap

end Fibers

/-- Keep only the stationary flow between different fibers. -/
noncomputable def crossingFlow (x y : α) : ℝ := by
  classical
  exact if q x = q y then 0 else C.flow x y

theorem crossingFlow_nonneg (x y : α) : 0 ≤ C.crossingFlow q x y := by
  unfold crossingFlow
  split
  · exact le_rfl
  · exact C.flow_nonneg x y

theorem crossingFlow_symm (x y : α) : C.crossingFlow q x y = C.crossingFlow q y x := by
  classical
  by_cases eq : q x = q y
  · simp [crossingFlow, eq]
  · simp [crossingFlow, eq, Ne.symm eq, C.flow_symm x y]

/-- One-step probability of leaving the current fiber. -/
noncomputable def exitProbability (x : α) : ℝ := (∑ y, C.crossingFlow q x y) / C.mass x

theorem exitProbability_nonneg (x : α) : 0 ≤ C.exitProbability q x :=
  div_nonneg (Finset.sum_nonneg fun y _ => C.crossingFlow_nonneg q x y) (C.mass_pos x).le

theorem exitProbability_le_one (x : α) : C.exitProbability q x ≤ 1 := by
  apply (div_le_one₀ (C.mass_pos x)).mpr
  rw [← C.flow_sum x]
  exact Finset.sum_le_sum fun y _ => by
    unfold crossingFlow
    split
    · exact C.flow_nonneg x y
    · exact le_rfl

/-- Maximum one-step probability of exiting a fiber. -/
noncomputable def maxExitProbability : ℝ := ⨆ x, C.exitProbability q x

theorem exitProbability_le_max (x : α) : C.exitProbability q x ≤ C.maxExitProbability q :=
  le_ciSup ⟨1, by rintro _ ⟨y, rfl⟩; exact C.exitProbability_le_one q y⟩ x

private theorem state_nonempty (P : ReversibleChain α) : Nonempty α := by
  by_contra! empty
  have total := P.mass_sum
  simp at total

theorem maxExitProbability_nonneg : 0 ≤ C.maxExitProbability q := by
  obtain ⟨x⟩ := C.state_nonempty
  exact (C.exitProbability_nonneg q x).trans (C.exitProbability_le_max q x)

theorem maxExitProbability_le_one : C.maxExitProbability q ≤ 1 := by
  have := C.state_nonempty
  exact ciSup_le (C.exitProbability_le_one q)

/-- Energy contributed by edges with endpoints in different fibers. -/
noncomputable def crossingDirichlet (f : α → ℝ) : ℝ :=
  (∑ x, ∑ y, C.crossingFlow q x y * (f x - f y) ^ 2) / 2

theorem crossingDirichlet_nonneg (f : α → ℝ) : 0 ≤ C.crossingDirichlet q f :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.crossingFlow_nonneg q x y) (sq_nonneg _)) (by norm_num)

variable [Fintype β]

theorem withinDirichlet_eq_sum (f : α → ℝ) :
    C.withinDirichlet q hq f =
      (∑ x, sumFiber q (fun y => C.flow x y * (f x - f y) ^ 2) (q x)) / 2 := by
  let g (x y : α) := C.flow x y * (f x - f y) ^ 2
  have energy (b : β) :
      (C.quotient q hq).mass b * (C.fiberChain q hq b).dirichlet (fun x => f x) (fun x => f x) =
        sumFiber q (fun x => sumFiber q (g x) b) b / 2 := by
    simp only [dirichlet, ← sq, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [sumFiber_eq_sum_subtype q]
    apply Finset.sum_congr rfl
    intro x _
    rw [sumFiber_eq_sum_subtype q]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases eq : x = y
    · subst y
      simp [g]
    · rw [C.quotient_mass_mul_fiberChain_flow_ne q hq b eq]
  simp only [withinDirichlet, mean, energy, ← Finset.sum_div]
  congr 1
  rw [← sum_sumFiber q (fun x => sumFiber q (g x) (q x))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sumFiber_eq_sum_subtype q, g]
  exact Finset.sum_congr rfl fun x _ => by rw [x.property]

theorem dirichlet_eq_within_add_crossing (f : α → ℝ) :
    C.dirichlet f f = C.withinDirichlet q hq f + C.crossingDirichlet q f := by
  classical
  rw [C.withinDirichlet_eq_sum q hq]
  simp only [dirichlet, crossingDirichlet, sumFiber, Finset.sum_filter, ← sq, ← add_div,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases eq : q x = q y
  · simp only [crossingFlow, ite_eq_left eq, ite_eq_left eq.symm, zero_mul, add_zero]
  · simp only [crossingFlow, ite_eq_right eq, ite_eq_right (Ne.symm eq), zero_add]

private theorem crossingFlow_weighted_error_le (f : α → ℝ) {γ : ℝ}
    (exit : ∀ x, C.exitProbability q x ≤ γ) :
    (∑ x, ∑ y, C.crossingFlow q x y * (f x - C.fiberMean q hq f (q x)) ^ 2) ≤
      γ * C.withinVariance q hq f := by
  rw [C.withinVariance_eq_mean q hq]
  simp only [← Finset.sum_mul, mean, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (div_le_iff₀ (C.mass_pos x)).mp (exit x)

/-- The coarse energy is bounded by crossing energy and the cost of replacing
each endpoint of a crossing edge by its conditional mean. -/
theorem quotient_dirichlet_fiberMean_le (f : α → ℝ) {γ : ℝ} (exit : ∀ x, C.exitProbability q x ≤ γ) :
    (C.quotient q hq).dirichlet (C.fiberMean q hq f) (C.fiberMean q hq f) ≤
      3 * C.crossingDirichlet q f + 3 * γ * C.withinVariance q hq f := by
  classical
  let m := C.fiberMean q hq f
  let err (x : α) := (f x - m (q x)) ^ 2
  let d (x y : α) := (f x - f y) ^ 2
  let c := C.crossingFlow q
  have swap : (∑ x, ∑ y, c x y * err y) = ∑ x, ∑ y, c x y * err x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [show c y x = c x y from C.crossingFlow_symm q y x]
  have term (x y : α) : C.flow x y * (m (q x) - m (q y)) ^ 2 ≤
      3 * (c x y * d x y + c x y * err x + c x y * err y) := by
    by_cases eq : q x = q y
    · simp [eq, c, crossingFlow]
    · simp only [c, crossingFlow, ite_eq_right eq]
      have bound : (m (q x) - m (q y)) ^ 2 ≤ 3 * (d x y + err x + err y) := by
        dsimp [d, err]
        nlinarith only [sq_nonneg ((m (q x) - f x) - (f x - f y)),
          sq_nonneg ((f x - f y) - (f y - m (q y))), sq_nonneg ((m (q x) - f x) - (f y - m (q y)))]
      calc
        _ ≤ C.flow x y * (3 * (d x y + err x + err y)) :=
          mul_le_mul_of_nonneg_left bound (C.flow_nonneg x y)
        _ = _ := by ring
  rw [C.quotient_dirichlet]
  simp only [dirichlet, Function.comp_apply, ← sq]
  change (∑ x, ∑ y, C.flow x y * (m (q x) - m (q y)) ^ 2) / 2 ≤ _
  calc
    _ ≤ (∑ x, ∑ y, 3 * (c x y * d x y + c x y * err x + c x y * err y)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => term x y) (by norm_num)
    _ = 3 * C.crossingDirichlet q f + 3 * (∑ x, ∑ y, c x y * err x) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, swap, crossingDirichlet, c, d]
      ring
    _ ≤ _ := by
      rw [mul_assoc 3 γ]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (C.crossingFlow_weighted_error_le q hq f exit)
        (by norm_num : (0 : ℝ) ≤ 3)) _

/-- Jerrum–Son–Tetali–Vigoda's spectral-gap bound. The two positive input
constants are certified lower bounds, so the result also applies with
singleton restrictions. The exit bound can be taken to be the maximum. -/
theorem spectralGap_ge_decomposition {projection restriction γ : ℝ}
    (hp : 0 < projection) (hr : 0 < restriction) (hγ : 0 ≤ γ)
    (projection_le : (projection : EReal) ≤ (C.quotient q hq).spectralGap)
    (restriction_le : (restriction : EReal) ≤ C.fiberGap q hq)
    (exit : ∀ x, C.exitProbability q x ≤ γ) :
    ((min (projection / 3) (projection * restriction / (3 * γ + projection)) : ℝ) : EReal) ≤
      C.spectralGap := by
  let t := min (projection / 3) (projection * restriction / (3 * γ + projection))
  have hden : 0 < 3 * γ + projection := by linarith
  have ht : 0 ≤ t := le_min (by positivity) (by positivity)
  apply (C.le_spectralGap_iff ht).mpr
  intro f
  have between := ((C.quotient q hq).le_spectralGap_iff hp.le).mp projection_le (C.fiberMean q hq f)
  have edge := C.quotient_dirichlet_fiberMean_le q hq f exit
  have inside : restriction * C.withinVariance q hq f ≤ C.withinDirichlet q hq f := by
    simp only [withinVariance, withinDirichlet, mean, Finset.mul_sum, mul_left_comm restriction]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ((C.quotient q hq).mass_pos b).le
    exact ((C.fiberChain q hq b).le_spectralGap_iff hr.le).mp
      (restriction_le.trans (iInf_le (fun b => (C.fiberChain q hq b).spectralGap) b)) _
  have coefficient₁ : t * (3 * γ + projection) ≤ projection * restriction :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have coefficient₂ : t * 3 ≤ projection := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp (min_le_left _ _)
  have within := mul_le_mul_of_nonneg_right coefficient₁ (C.withinVariance_nonneg q hq f)
  have cross := mul_le_mul_of_nonneg_right coefficient₂ (C.crossingDirichlet_nonneg q f)
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [C.variance_eq_quotient_add_within q hq, C.dirichlet_eq_within_add_crossing q hq]
  nlinarith only [mul_le_mul_of_nonneg_left (between.trans edge) ht,
    mul_le_mul_of_nonneg_left inside hp.le, within, cross]

theorem spectralGap_ge_decomposition_maxExit {projection restriction : ℝ}
    (hp : 0 < projection) (hr : 0 < restriction)
    (projection_le : (projection : EReal) ≤ (C.quotient q hq).spectralGap)
    (restriction_le : (restriction : EReal) ≤ C.fiberGap q hq) :
    ((min (projection / 3) (projection * restriction / (3 * C.maxExitProbability q + projection)) : ℝ) :
      EReal) ≤ C.spectralGap :=
  C.spectralGap_ge_decomposition q hq hp hr (C.maxExitProbability_nonneg q)
    projection_le restriction_le (C.exitProbability_le_max q)

end Hstar.ReversibleChain
