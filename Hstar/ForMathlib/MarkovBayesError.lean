module

public import Hstar.ForMathlib.MarkovMLSI
public import Hstar.ForMathlib.MarkovEntropyDecay
public import Hstar.ForMathlib.MarkovDecomposition
import Hstar.ForMathlib.MarkovHitting
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Continuous-time relative entropy and posterior approximation

The semigroup of a finite reversible chain acts on densities with respect
to its stationary law. Modified logarithmic Sobolev controls the relative
entropy along this semigroup, including for initial densities with zeros.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace Hstar.ReversibleChain

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (C : ReversibleChain α)

/-- The one-step kernel acting as a bounded linear map on densities. -/
noncomputable def kernelOperator : (α → ℝ) →L[ℝ] (α → ℝ) :=
  ContinuousLinearMap.pi fun x => ∑ y, C.kernel x y • ContinuousLinearMap.proj y

theorem kernelOperator_apply (f : α → ℝ) : C.kernelOperator f = C.applyKernel f := by
  funext x
  simp [kernelOperator, applyKernel, smul_eq_mul]

/-- Continuous-time transition operator for rate-one updates, written as
the Poisson normalization times the exponential of the one-step kernel. -/
noncomputable def continuousTimeOperator (t : ℝ) : (α → ℝ) →L[ℝ] (α → ℝ) :=
  Real.exp (-t) • NormedSpace.exp (t • C.kernelOperator)

theorem continuousTimeOperator_eq_exp (t : ℝ) :
    C.continuousTimeOperator t = NormedSpace.exp (t • (C.kernelOperator - 1)) := by
  let +nondep : NormedAlgebra ℚ ((α → ℝ) →L[ℝ] (α → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have expand : t • (C.kernelOperator - 1) = (-t) • (1 : (α → ℝ) →L[ℝ] (α → ℝ)) + t • C.kernelOperator := by
    ext f x
    simp only [smul_apply, sub_apply, add_apply, one_apply_eq_self, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  have commute : Commute ((-t) • (1 : (α → ℝ) →L[ℝ] (α → ℝ))) (t • C.kernelOperator) :=
    ((Commute.one_left C.kernelOperator).smul_left (-t)).smul_right t
  have scalar : NormedSpace.exp ((-t) • (1 : (α → ℝ) →L[ℝ] (α → ℝ))) = Real.exp (-t) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
  rw [continuousTimeOperator, expand, NormedSpace.exp_add_of_commute commute, scalar, Algebra.smul_mul_assoc, one_mul]

theorem continuousTimeOperator_zero : C.continuousTimeOperator 0 = 1 := by
  simp [continuousTimeOperator]

theorem continuousTimeOperator_add (t u : ℝ) :
    C.continuousTimeOperator (t + u) = C.continuousTimeOperator t * C.continuousTimeOperator u := by
  let +nondep : NormedAlgebra ℚ ((α → ℝ) →L[ℝ] (α → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let L := C.kernelOperator - (1 : (α → ℝ) →L[ℝ] (α → ℝ))
  have comm : Commute (t • L) (u • L) := ((Commute.refl L).smul_left t).smul_right u
  simp only [C.continuousTimeOperator_eq_exp, add_smul]
  exact NormedSpace.exp_add_of_commute comm

private noncomputable def evaluation (f : α → ℝ) (x : α) : ((α → ℝ) →L[ℝ] (α → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℝ (α → ℝ) f)

private noncomputable def meanOperator : (α → ℝ) →L[ℝ] ℝ :=
  ∑ x, C.mass x • ContinuousLinearMap.proj x

private theorem meanOperator_apply (f : α → ℝ) : C.meanOperator f = C.mean f := by
  simp [meanOperator, mean, smul_eq_mul]

private theorem mean_kernelOperator_pow (f : α → ℝ) (n : ℕ) :
    C.mean ((C.kernelOperator ^ n) f) = C.mean f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, C.kernelOperator_apply, C.mean_applyKernel, ih]

private theorem kernelOperator_pow_nonneg (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : α) :
    0 ≤ (C.kernelOperator ^ n) f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, C.kernelOperator_apply]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (C.kernel_nonneg x y) (ih y)

private theorem exponential_apply_hasSum (f : α → ℝ) (t : ℝ) (x : α) :
    HasSum (fun n : ℕ => (t ^ n / (n.factorial : ℝ)) * (C.kernelOperator ^ n) f x)
      (NormedSpace.exp (t • C.kernelOperator) f x) := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • C.kernelOperator)).mapL (evaluation f x)
  simpa only [evaluation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, smul_pow, smul_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_left_comm ((Nat.factorial _ : ℝ)⁻¹), mul_assoc] using hs

theorem continuousTimeOperator_ge_initial (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t) (x : α) :
    Real.exp (-t) * f x ≤ C.continuousTimeOperator t f x := by
  have hs := C.exponential_apply_hasSum f t x
  have lower := hs.summable.sum_le_tsum {0}
    (fun n _ => mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity))
      (C.kernelOperator_pow_nonneg f hf n x))
  rw [hs.tsum_eq] at lower
  simp only [Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    one_apply_eq_self] at lower
  exact mul_le_mul_of_nonneg_left lower (Real.exp_pos _).le

theorem continuousTimeOperator_nonneg (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t) (x : α) : 0 ≤ C.continuousTimeOperator t f x :=
  (mul_nonneg (Real.exp_pos _).le (hf x)).trans (C.continuousTimeOperator_ge_initial f hf ht x)

theorem mean_continuousTimeOperator (f : α → ℝ) (t : ℝ) :
    C.mean (C.continuousTimeOperator t f) = C.mean f := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • C.kernelOperator)).mapL
    (C.meanOperator.comp (ContinuousLinearMap.apply ℝ (α → ℝ) f))
  have sum : HasSum (fun n : ℕ => (t ^ n / (n.factorial : ℝ)) * C.mean f)
      (C.mean (NormedSpace.exp (t • C.kernelOperator) f)) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_pow,
      smul_apply, map_smul, smul_eq_mul, C.meanOperator_apply,
      C.mean_kernelOperator_pow, div_eq_mul_inv, mul_left_comm ((Nat.factorial _ : ℝ)⁻¹), mul_assoc] using hs
  have target := (NormedSpace.expSeries_div_hasSum_exp t).mul_right (C.mean f)
  have eq := sum.unique target
  rw [← Real.exp_eq_exp_ℝ] at eq
  change C.mean (fun x => Real.exp (-t) * NormedSpace.exp (t • C.kernelOperator) f x) = _
  rw [C.mean_scale, eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem hasDerivAt_continuousTimeOperator (f : α → ℝ) (t : ℝ) (x : α) :
    HasDerivAt (fun u => C.continuousTimeOperator u f x)
      (C.applyKernel (C.continuousTimeOperator t f) x - C.continuousTimeOperator t f x) t := by
  let L := C.kernelOperator - (1 : (α → ℝ) →L[ℝ] (α → ℝ))
  have h := (evaluation f x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
  simpa only [evaluation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, Function.comp_def, ← C.continuousTimeOperator_eq_exp, L, mul_apply_eq_comp,
    sub_apply, one_apply_eq_self, C.kernelOperator_apply, Pi.sub_apply] using h

private theorem continuous_densityEntropy : Continuous C.densityEntropy := by
  have meanCont : Continuous C.mean := by
    rw [show C.mean = C.meanOperator from funext fun x => (C.meanOperator_apply x).symm]
    exact C.meanOperator.continuous
  exact (meanCont.comp (continuous_pi fun x => Real.continuous_mul_log.comp (continuous_apply x))).sub
    (Real.continuous_mul_log.comp meanCont)

/-- Entropy dissipates at exactly the entropy-production rate at any time
where the evolved density is everywhere positive. -/
theorem hasDerivAt_densityEntropy_continuousTimeOperator (f : α → ℝ) (t : ℝ)
    (pos : ∀ x, 0 < C.continuousTimeOperator t f x) :
    HasDerivAt (fun u => C.densityEntropy (C.continuousTimeOperator u f))
      (-C.entropyProduction (C.continuousTimeOperator t f)) t := by
  let p := C.continuousTimeOperator t f
  let d (x : α) := C.applyKernel p x - p x
  have sum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (((Real.hasDerivAt_mul_log (pos x).ne').comp t (C.hasDerivAt_continuousTimeOperator f t x)).const_mul
      (C.mass x))
  have derivative : (∑ x, C.mass x * ((Real.log (p x) + 1) * d x)) = -C.entropyProduction p := by
    have zero : C.mean d = 0 := by simp only [d, mean_sub, C.mean_applyKernel, sub_self]
    rw [entropyProduction, C.dirichlet_eq_sum, ← add_zero (-(∑ x, _)), ← zero, ← Finset.sum_neg_distrib]
    simp only [mean, ← Finset.sum_add_distrib, Function.comp_apply]
    exact Finset.sum_congr rfl fun x _ => by dsimp [d, applyKernel]; ring
  rw [derivative] at sum
  have eqFun : (fun u => C.densityEntropy (C.continuousTimeOperator u f)) = fun u =>
      (∑ x, C.mass x * (C.continuousTimeOperator u f x * Real.log (C.continuousTimeOperator u f x))) -
        C.mean f * Real.log (C.mean f) := by
    funext u
    rw [densityEntropy, C.mean_continuousTimeOperator]
    rfl
  rw [eqFun]
  simpa only [Function.comp_def, p] using sum.sub_const (C.mean f * Real.log (C.mean f))

private theorem densityEntropy_continuousTimeOperator_le_of_pos {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bound : (ρ : EReal) ≤ C.modifiedLogSobolevConst) (f : α → ℝ) (hf : ∀ x, 0 < f x)
    {t : ℝ} (ht : 0 ≤ t) :
    C.densityEntropy (C.continuousTimeOperator t f) ≤ Real.exp (-2 * ρ * t) * C.densityEntropy f := by
  let F (u : ℝ) := Real.exp (2 * ρ * u) * C.densityEntropy (C.continuousTimeOperator u f)
  have pos (u : ℝ) (hu : 0 ≤ u) (x : α) : 0 < C.continuousTimeOperator u f x :=
    (mul_pos (Real.exp_pos _) (hf x)).trans_le (C.continuousTimeOperator_ge_initial f (fun y => (hf y).le) hu x)
  have diff (u : ℝ) (hu : 0 ≤ u) : HasDerivAt F
      (Real.exp (2 * ρ * u) * (2 * ρ * C.densityEntropy (C.continuousTimeOperator u f) -
        C.entropyProduction (C.continuousTimeOperator u f))) u := by
    have h₁ := (((hasDerivAt_id u).const_mul (2 * ρ))).exp
    have h₂ := C.hasDerivAt_densityEntropy_continuousTimeOperator f u (pos u hu)
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have anti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun u hu => (diff u hu).continuousAt.continuousWithinAt
    · intro u hu
      have nonneg : 0 ≤ u := interior_subset hu
      exact (diff u nonneg).differentiableAt.differentiableWithinAt
    · intro u hu
      have nonneg : 0 ≤ u := interior_subset hu
      rw [(diff u nonneg).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((C.le_modifiedLogSobolevConst_iff hρ).mp bound _ (pos u nonneg)))
  have step := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have initial : F 0 = C.densityEntropy f := by simp [F, C.continuousTimeOperator_zero]
  rw [initial] at step
  have res := mul_le_mul_of_nonneg_left step (Real.exp_pos (-2 * ρ * t)).le
  dsimp [F] at res
  rw [← mul_assoc, ← Real.exp_add, show -2 * ρ * t + 2 * ρ * t = 0 by ring, Real.exp_zero, one_mul] at res
  exact res

/-- Modified log-Sobolev decay for every nonnegative initial density.
Adding a positive constant and passing to the limit handles zeros. -/
theorem densityEntropy_continuousTimeOperator_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bound : (ρ : EReal) ≤ C.modifiedLogSobolevConst) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t) :
    C.densityEntropy (C.continuousTimeOperator t f) ≤ Real.exp (-2 * ρ * t) * C.densityEntropy f := by
  let fε (ε : ℝ) (x : α) := f x + ε
  have cont : Continuous fε := continuous_pi fun x => continuous_const.add continuous_id
  have fzero : fε 0 = f := funext fun x => add_zero (f x)
  have left : Continuous (fun ε => C.densityEntropy (C.continuousTimeOperator t (fε ε))) :=
    C.continuous_densityEntropy.comp ((C.continuousTimeOperator t).continuous.comp cont)
  have right : Continuous (fun ε => Real.exp (-2 * ρ * t) * C.densityEntropy (fε ε)) :=
    continuous_const.mul (C.continuous_densityEntropy.comp cont)
  have leftLim := left.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  have rightLim := right.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  have boundAtZero := le_of_tendsto_of_tendsto leftLim rightLim
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε =>
      C.densityEntropy_continuousTimeOperator_le_of_pos hρ bound (fε ε) (fun x => add_pos_of_nonneg_of_pos (hf x) hε) ht)
  simpa only [fzero] using boundAtZero

/-- The point-start relative entropy depends on the mass of the starting state. -/
theorem densityEntropy_continuousTimeOperator_from_point {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bound : (ρ : EReal) ≤ C.modifiedLogSobolevConst) (start : α) {t : ℝ} (ht : 0 ≤ t) :
    C.densityEntropy (C.continuousTimeOperator t (C.pointDensity start)) ≤
      Real.exp (-2 * ρ * t) * Real.log ((C.mass start)⁻¹) := by
  rw [← C.densityEntropy_pointDensity start]
  apply C.densityEntropy_continuousTimeOperator_le hρ bound _ _ ht
  intro x
  unfold pointDensity
  split
  · exact inv_nonneg.mpr (C.mass_pos _).le
  · rfl

/-- Relative entropy bounds the squared bias of an observable bounded in absolute value. -/
theorem mean_bias_sq_le_densityEntropy (f g : α → ℝ) (hf : ∀ x, 0 ≤ f x) (norm : C.mean f = 1)
    {B : ℝ} (bounded : ∀ x, |g x| ≤ B) :
    |C.mean (fun x => f x * g x) - C.mean g| ^ 2 ≤ (2 * B) ^ 2 * C.densityEntropy f := by
  have absBound : |C.mean (fun x => f x * g x) - C.mean g| ≤ 2 * B * C.densityTotalVariation f := by
    rw [← mean_sub]
    unfold mean densityTotalVariation
    calc
      _ ≤ ∑ x, |C.mass x * (f x * g x - g x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, C.mass x * (B * |f x - 1|) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [show f x * g x - g x = (f x - 1) * g x by ring, abs_mul, abs_mul,
          abs_of_nonneg (C.mass_pos x).le, mul_comm B]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bounded x) (abs_nonneg _)) (C.mass_pos x).le
      _ = _ := by
        simp only [mul_left_comm _ B, ← Finset.mul_sum, mean]
        ring
  calc
    _ ≤ (2 * B * C.densityTotalVariation f) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) absBound 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (C.densityTotalVariation_sq_le_densityEntropy hf norm) (sq_nonneg _)

/-- Squared error for a bounded posterior observable after a continuous-time
run, with the target law given by a finite loss tilt. -/
theorem tilt_mean_bias_sq_from_point (loss : α → ℝ) {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (bound : (ρ : EReal) ≤ (C.tilt loss).modifiedLogSobolevConst)
    (start : α) (g : α → ℝ) (bounded : ∀ x, |g x| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    let P := C.tilt loss
    let f := P.continuousTimeOperator t (P.pointDensity start)
    |P.mean (fun x => f x * g x) - P.mean g| ^ 2 ≤
      (2 * B) ^ 2 * (Real.exp (-2 * ρ * t) * Real.log ((P.mass start)⁻¹)) := by
  let P := C.tilt loss
  have initial (x : α) : 0 ≤ P.pointDensity start x := by
    unfold pointDensity
    split
    · exact inv_nonneg.mpr (P.mass_pos start).le
    · rfl
  exact (P.mean_bias_sq_le_densityEntropy _ _ (P.continuousTimeOperator_nonneg _ initial ht)
    ((P.mean_continuousTimeOperator _ _).trans (P.mean_pointDensity start)) bounded).trans
    (mul_le_mul_of_nonneg_left (P.densityEntropy_continuousTimeOperator_from_point hρ bound start ht)
      (sq_nonneg _))

/-- Time certificate for an initial relative entropy and a positive accuracy.
The maximum gives time zero when the initial entropy meets the tolerance. -/
noncomputable def entropyBudgetTime (ρ ε initial : ℝ) : ℝ :=
  Real.log (max 1 (initial / ε)) / (2 * ρ)

theorem entropyBudgetTime_nonneg (ρ ε initial : ℝ) (hρ : 0 ≤ ρ) :
    0 ≤ entropyBudgetTime ρ ε initial :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem entropyBudgetTime_eq_zero_of_le (ρ : ℝ) {ε initial : ℝ}
    (hε : 0 < ε) (already : initial ≤ ε) : entropyBudgetTime ρ ε initial = 0 := by
  rw [entropyBudgetTime, max_eq_left ((div_le_one₀ hε).mpr already), Real.log_one, zero_div]

theorem densityEntropy_le_of_entropyBudgetTime {ρ ε t : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (bound : (ρ : EReal) ≤ C.modifiedLogSobolevConst) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (time : entropyBudgetTime ρ ε (C.densityEntropy f) ≤ t) :
    C.densityEntropy (C.continuousTimeOperator t f) ≤ ε := by
  have ht := (entropyBudgetTime_nonneg ρ ε _ hρ.le).trans time
  have prod := (div_le_iff₀ (show 0 < 2 * ρ by positivity)).mp time
  have log : Real.log (max 1 (C.densityEntropy f / ε)) ≤ 2 * ρ * t := by
    simpa only [mul_comm t] using prod
  have exp := Real.exp_le_exp.mpr log
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at exp
  have ineq := (div_le_iff₀ hε).mp ((le_max_right _ _).trans exp)
  have scaled := mul_le_mul_of_nonneg_left ineq (Real.exp_pos (-2 * ρ * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -2 * ρ * t + 2 * ρ * t = 0 by ring, Real.exp_zero, one_mul] at scaled
  exact (C.densityEntropy_continuousTimeOperator_le hρ.le bound f hf ht).trans scaled

theorem entropyBudgetTime_mono {ρ₁ ρ₂ ε initial₁ initial₂ : ℝ} (hρ : 0 < ρ₁)
    (rates : ρ₁ ≤ ρ₂) (hε : 0 < ε) (entropies : initial₂ ≤ initial₁) :
    entropyBudgetTime ρ₂ ε initial₂ ≤ entropyBudgetTime ρ₁ ε initial₁ := by
  unfold entropyBudgetTime
  have logNonneg : 0 ≤ Real.log (max 1 (initial₁ / ε)) := Real.log_nonneg (le_max_left _ _)
  have log_le := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 (initial₂ / ε)))
    (max_le_max le_rfl (div_le_div_of_nonneg_right entropies hε.le))
  exact (div_le_div_of_nonneg_right log_le (show 0 ≤ 2 * ρ₂ by positivity [hρ.trans_le rates])).trans
    (div_le_div_of_nonneg_left logNonneg (by positivity) (by linarith))

theorem entropyBudgetTime_lt_of_entropy_lt {ρ ε initial₁ initial₂ : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (above : ε < initial₁) (entropies : initial₂ < initial₁) :
    entropyBudgetTime ρ ε initial₂ < entropyBudgetTime ρ ε initial₁ := by
  unfold entropyBudgetTime
  have one : 1 < initial₁ / ε := (one_lt_div hε).mpr above
  rw [max_eq_right one.le]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_lt one (div_lt_div_of_pos_right entropies hε))) (by positivity)

/-- A deterministic flip has positive modified log-Sobolev constant but
preserves the entropy of a positive nonconstant density in one step. -/
theorem exists_modifiedLogSobolevConst_pos_without_step_contraction :
    ∃ (P : ReversibleChain Bool) (f : Bool → ℝ),
      1 ≤ P.modifiedLogSobolevConst ∧ (∀ x, 0 < f x) ∧ P.mean f = 1 ∧
        0 < P.densityEntropy f ∧ P.densityEntropy (P.applyKernel f) = P.densityEntropy f := by
  let K (x y : Bool) : ℝ := if x = y then 0 else 1
  let P := ReversibleChain.ofKernel (fun _ : Bool => (1 / 2 : ℝ)) K
    (by intro; norm_num) (by norm_num [Fintype.sum_bool])
    (by intro x y; cases x <;> cases y <;> norm_num [K])
    (by intro x; cases x <;> norm_num [K, Fintype.sum_bool])
    (by intro x y; cases x <;> cases y <;> rfl)
  let f (x : Bool) : ℝ := if x then 3 / 2 else 1 / 2
  have pos (x : Bool) : 0 < f x := by cases x <;> norm_num [f]
  have norm : P.mean f = 1 := by norm_num [mean, P, ofKernel, f, Fintype.sum_bool]
  refine ⟨P, f, ?_, pos, norm, ?_, ?_⟩
  · have bound := P.le_modifiedLogSobolevConst_of_flow_lower_bound (δ := 2) (by norm_num)
      (fun x y ne => by cases x <;> cases y <;> simp_all [P, K, ofKernel])
    norm_num at bound ⊢
    exact bound
  · have j := Real.strictConvexOn_mul_log.map_sum_lt (t := Finset.univ) (w := P.mass) (p := f)
      (fun x _ => P.mass_pos x) P.mass_sum (fun x _ => (pos x).le)
      ⟨false, Finset.mem_univ _, true, Finset.mem_univ _, by norm_num [f]⟩
    have mean : (P.mean f) * Real.log (P.mean f) < P.mean (fun x => f x * Real.log (f x)) := by
      simpa only [mean, smul_eq_mul] using j
    exact sub_pos.mpr mean
  · have flip (x : Bool) : P.applyKernel f x = f (!x) := by
      cases x <;> norm_num [applyKernel, P, K, ofKernel, kernel, Fintype.sum_bool, f]
    rw [show P.applyKernel f = (fun x => f (!x)) from funext flip]
    simp only [densityEntropy, mean, P, ofKernel, Fintype.sum_bool, Bool.not_false, Bool.not_true]
    norm_num [f]
    ring

section Quotients

attribute [local instance 1100] fiberFintype

omit [Fintype β] in
private theorem fiber_jensen (q : α → β) (hq : Function.Surjective q) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (b : β) :
    C.fiberMean q hq f b * Real.log (C.fiberMean q hq f b) ≤
      C.fiberMean q hq (fun x => f x * Real.log (f x)) b := by
  let D := C.fiberChain q hq b
  have j := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := D.mass) (p := fun x => f x)
    (fun x _ => (D.mass_pos x).le) D.mass_sum (fun x _ => hf x)
  simpa only [fiberMean, mean, smul_eq_mul, D] using j

/-- Pushing a density to a quotient takes conditional means relative to the
pushed stationary law and weakly decreases relative entropy. -/
theorem quotient_densityEntropy_fiberMean_le (q : α → β) (hq : Function.Surjective q)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (C.quotient q hq).densityEntropy (C.fiberMean q hq f) ≤ C.densityEntropy f := by
  rw [densityEntropy, densityEntropy, C.quotient_mean_fiberMean,
    ← C.quotient_mean_fiberMean q hq (fun x => f x * Real.log (f x))]
  exact sub_le_sub_right ((C.quotient q hq).mean_mono (C.fiber_jensen q hq f hf)) _

/-- Strict Jensen inequality in one fiber gives strict relative-entropy
improvement when the two states have different input densities. -/
theorem quotient_densityEntropy_fiberMean_lt (q : α → β) (hq : Function.Surjective q)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {x y : α} (same : q x = q y) (diff : f x ≠ f y) :
    (C.quotient q hq).densityEntropy (C.fiberMean q hq f) < C.densityEntropy f := by
  let b := q x
  let D := C.fiberChain q hq b
  let u : {z : α // q z = b} := ⟨x, rfl⟩
  let v : {z : α // q z = b} := ⟨y, same.symm⟩
  have j := Real.strictConvexOn_mul_log.map_sum_lt (t := Finset.univ) (w := D.mass) (p := fun x => f x)
    (fun x _ => D.mass_pos x) D.mass_sum (fun x _ => hf x)
    ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, diff⟩
  have strict : C.fiberMean q hq f b * Real.log (C.fiberMean q hq f b) <
      C.fiberMean q hq (fun x => f x * Real.log (f x)) b := by
    simpa only [fiberMean, mean, smul_eq_mul, D] using j
  rw [densityEntropy, densityEntropy, C.quotient_mean_fiberMean,
    ← C.quotient_mean_fiberMean q hq (fun x => f x * Real.log (f x))]
  apply sub_lt_sub_right
  unfold mean
  exact Finset.sum_lt_sum
    (fun z _ => mul_le_mul_of_nonneg_left (C.fiber_jensen q hq f hf z) ((C.quotient q hq).mass_pos z).le)
    ⟨b, Finset.mem_univ _, mul_lt_mul_of_pos_left strict ((C.quotient q hq).mass_pos b)⟩

/-- A compatible loss tilt on a factorized quotient inherits any certified
rate from the first quotient. The entropy-time certificate decreases at
the same rate after pushing the initial density forward. -/
theorem tilted_entropyBudgetTime_le_of_factorized_quotient (q : α → β) (hq : Function.Surjective q)
    (r : β → γ) (hr : Function.Surjective r) (loss : γ → ℝ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (rate : (ρ : EReal) ≤ ((C.quotient q hq).tilt (loss ∘ r)).modifiedLogSobolevConst)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let P := (C.quotient q hq).tilt (loss ∘ r)
    (ρ : EReal) ≤ ((C.quotient (r ∘ q) (hr.comp hq)).tilt loss).modifiedLogSobolevConst ∧
      entropyBudgetTime ρ ε (((C.quotient (r ∘ q) (hr.comp hq)).tilt loss).densityEntropy (P.fiberMean r hr f))
        ≤ entropyBudgetTime ρ ε (P.densityEntropy f) := by
  rw [← C.quotient_comp q hq r hr, ← (C.quotient q hq).quotient_tilt r hr loss]
  let P := (C.quotient q hq).tilt (loss ∘ r)
  exact ⟨rate.trans (P.modifiedLogSobolevConst_le_quotient r hr),
    entropyBudgetTime_mono hρ le_rfl hε (P.quotient_densityEntropy_fiberMean_le r hr f hf)⟩

theorem entropyBudgetTime_lt_of_fiber_density_ne (q : α → β) (hq : Function.Surjective q)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (f : α → ℝ) (hf : ∀ z, 0 ≤ f z)
    (above : ε < C.densityEntropy f) {x y : α} (same : q x = q y) (diff : f x ≠ f y) :
    entropyBudgetTime ρ ε ((C.quotient q hq).densityEntropy (C.fiberMean q hq f)) <
      entropyBudgetTime ρ ε (C.densityEntropy f) :=
  entropyBudgetTime_lt_of_entropy_lt hρ hε above (C.quotient_densityEntropy_fiberMean_lt q hq f hf same diff)

end Quotients
end Hstar.ReversibleChain

