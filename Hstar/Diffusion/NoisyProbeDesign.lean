module

public import Hstar.Diffusion.ProbeGroupTesting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Noisy J-pooled active probing and Bayesian experimental design

We extend exact `J`-pooled group testing (`Hstar.Diffusion.ProbeGroupTesting`)
to noisy binary observation channels `(p₀, p₁)` and finite-support Bayesian
experimental design over canonical behaviors:

1. **Exact Bayesian information gain (`expectedEntropyReduction_eq_binaryMI`)**:
   Because `J`-pooling on the probe side introduces zero nonlinear cross-talk
   (`lhsAccepts_probePool`), the expected Shannon entropy reduction (and
   equivalently the expected KL divergence from prior to posterior) of testing
   any pooled probe `probePool cs` through a noisy channel `(p₀, p₁)` depends
   only on the pooled prior acceptance mass `q = acceptMass beh π (probePool cs)`
   and equals the exact binary mutual information
     `binaryMI p₀ p₁ q = binEnt (q * p₁ + (1 - q) * p₀) - (q * binEnt p₁ + (1 - q) * binEnt p₀)`.
2. **Data processing upper bound (`binaryMI_le_binEnt`)**:
   For any channel `(p₀, p₁)` and acceptance mass `q ∈ (0, 1)`,
   `binaryMI p₀ p₁ q ≤ binEnt q`.
3. **Optimal balanced split under BSC(ε) (`bsc_optimal_split_half`)**:
   For a binary symmetric channel with error rate `ε ∈ (0, 1 / 2)`, expected
   information gain is uniquely maximized at the balanced `J`-pool split
   `q = 1 / 2`, attaining the positive channel capacity `Real.log 2 - binEnt ε`.
4. **Unbounded separation over unpooled probes under noise
   (`noisy_unpooled_ratio_tendsto_zero`)**:
   For `N` equally likely classes, a single unpooled probe (`q = 1 / N`) has
   vanishing information gain `≤ binEnt (1 / N) → 0`, whereas a balanced
   `J`-pooled probe (`q = 1 / 2`) maintains constant gain `Real.log 2 - binEnt ε > 0`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Hstar.Diffusion.NoisyProbeDesign

open Hstar.Observation
open Hstar.Observation.Behavior

/-- Binary Shannon entropy in nats: `-(p * log p + (1 - p) * log (1 - p))`. -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Shannon entropy of a finite distribution in nats. -/
noncomputable def shannonEnt {H : Type*} [Fintype H] (π : H → ℝ) : ℝ :=
  -∑ h, π h * Real.log (π h)

/-- Kullback–Leibler divergence `D_KL(p ‖ q)` on a finite support in nats. -/
noncomputable def klDiv {H : Type*} [Fintype H] (p q : H → ℝ) : ℝ :=
  ∑ h, p h * Real.log (p h / q h)

/-- Binary mutual information of a channel with false-positive probability `p₀`
and true-positive probability `p₁` evaluated on a pool of prior mass `q`. -/
noncomputable def binaryMI (p₀ p₁ q : ℝ) : ℝ :=
  binEnt (q * p₁ + (1 - q) * p₀) - (q * binEnt p₁ + (1 - q) * binEnt p₀)

theorem binEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt p := by
  unfold binEnt
  have h1 : p * Real.log p ≤ 0 := by
    rcases hp0.eq_or_lt with rfl | hp
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hp1)
  have h2 : (1 - p) * Real.log (1 - p) ≤ 0 := by
    rcases (sub_nonneg.mpr hp1).eq_or_lt with he | hp
    · rw [← he]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le (by linarith))
  linarith

theorem binEnt_le_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt p ≤ Real.log 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have ha : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hb : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have ha' : p * Real.log (1 / (2 * p)) ≤ 1 / 2 - p := by
    have hmul := mul_le_mul_of_nonneg_left ha hp0.le
    have heq : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
    linarith
  have hb' : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 1 / 2 - (1 - p) := by
    have hmul := mul_le_mul_of_nonneg_left hb h1p.le
    have heq : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
      field_simp [h1p.ne']
    linarith
  have hlog1 : Real.log (1 / (2 * p)) = -(Real.log 2 + Real.log p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']
  have hlog2 : Real.log (1 / (2 * (1 - p))) = -(Real.log 2 + Real.log (1 - p)) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p.ne']
  rw [hlog1] at ha'
  rw [hlog2] at hb'
  unfold binEnt
  linarith

theorem binEnt_lt_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 1 / 2) :
    binEnt p < Real.log 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hne1 : 1 / (2 * p) ≠ 1 := by
    intro h
    apply hne
    have : 2 * p = 1 := by
      have := (div_eq_one_iff_eq (show 2 * p ≠ 0 by positivity)).mp h
      linarith
    linarith
  have ha : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hne1
  have hb : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have ha' : p * Real.log (1 / (2 * p)) < 1 / 2 - p := by
    have hmul := mul_lt_mul_of_pos_left ha hp0
    have heq : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
    linarith
  have hb' : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 1 / 2 - (1 - p) := by
    have hmul := mul_le_mul_of_nonneg_left hb h1p.le
    have heq : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
      field_simp [h1p.ne']
    linarith
  have hlog1 : Real.log (1 / (2 * p)) = -(Real.log 2 + Real.log p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']
  have hlog2 : Real.log (1 / (2 * (1 - p))) = -(Real.log 2 + Real.log (1 - p)) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p.ne']
  rw [hlog1] at ha'
  rw [hlog2] at hb'
  unfold binEnt
  linarith

theorem binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  unfold binEnt
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  ring

theorem binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  unfold binEnt
  rw [show 1 - (1 - p) = p by ring, add_comm]

/-! ### Finite-support Bayesian experimental design for J-pooled probes -/

section Design

variable {H : Type*} [Fintype H]

/-- Prior mass of the canonical behaviors accepted by probe `c`. -/
noncomputable def acceptMass (beh : H → Behavior) (π : H → ℝ) (c : Term) : ℝ := by
  classical
  exact ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)), π h

/-- Zero cross-talk on the probe side: the acceptance mass of a `J`-pooled
probe `probePool cs` is the exact prior mass of the union of acceptance sets. -/
theorem acceptMass_probePool (beh : H → Behavior) (π : H → ℝ) (cs : List Term) :
    acceptMass beh π (probePool cs) =
      open scoped Classical in
      ∑ h ∈ Finset.univ.filter (fun h => ∃ c ∈ cs, lhsAccepts c (beh h)), π h := by
  classical
  unfold acceptMass
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lhsAccepts_probePool]

/-- Noisy binary channel likelihood for a probe outcome `y : Bool` given true
acceptance `acc : Prop`. -/
noncomputable def channelLik (p₀ p₁ : ℝ) (acc : Prop) (y : Bool) : ℝ := by
  classical
  exact if y then (if acc then p₁ else p₀) else (if acc then 1 - p₁ else 1 - p₀)

/-- Marginal probability of noisy outcome `y` under prior `π` and probe `c`. -/
noncomputable def marginalLik (beh : H → Behavior) (π : H → ℝ) (p₀ p₁ : ℝ)
    (c : Term) (y : Bool) : ℝ :=
  ∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y

/-- Bayesian posterior on canonical classes `H` after observing noisy outcome
`y` from probe `c`. -/
noncomputable def posterior (beh : H → Behavior) (π : H → ℝ) (p₀ p₁ : ℝ)
    (c : Term) (y : Bool) (h : H) : ℝ :=
  π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y / marginalLik beh π p₀ p₁ c y

theorem marginalLik_true (beh : H → Behavior) {π : H → ℝ} (hsum : ∑ h, π h = 1)
    (p₀ p₁ : ℝ) (c : Term) :
    let q := acceptMass beh π c
    marginalLik beh π p₀ p₁ c true = q * p₁ + (1 - q) * p₀ := by
  classical
  dsimp only
  unfold marginalLik acceptMass
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h => lhsAccepts c (beh h)) (fun h => π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true)
  rw [← hsplit]
  have h1 : ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)),
      π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true =
      (∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)), π h) * p₁ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp [channelLik, (Finset.mem_filter.mp hh).2]
  have h2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)),
      π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true =
      (∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h) * p₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp [channelLik, (Finset.mem_filter.mp hh).2]
  have hcomp : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h =
      1 - ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)), π h := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => lhsAccepts c (beh h)) π
    linarith
  rw [h1, h2, hcomp]

theorem marginalLik_false (beh : H → Behavior) {π : H → ℝ} (hsum : ∑ h, π h = 1)
    (p₀ p₁ : ℝ) (c : Term) :
    let q := acceptMass beh π c
    marginalLik beh π p₀ p₁ c false = 1 - (q * p₁ + (1 - q) * p₀) := by
  classical
  dsimp only
  unfold marginalLik acceptMass
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h => lhsAccepts c (beh h)) (fun h => π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false)
  rw [← hsplit]
  have h1 : ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)),
      π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false =
      (∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)), π h) * (1 - p₁) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp [channelLik, (Finset.mem_filter.mp hh).2]
  have h2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)),
      π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false =
      (∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h) * (1 - p₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp [channelLik, (Finset.mem_filter.mp hh).2]
  have hcomp : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h =
      1 - ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)), π h := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => lhsAccepts c (beh h)) π
    linarith
  rw [h1, h2, hcomp]
  ring

/-- **Exact Bayesian experimental design identity for noisy probes:**
The expected Shannon entropy reduction equals the expected KL divergence from
prior to posterior, and both equal `binaryMI p₀ p₁ (acceptMass beh π c)`. -/
theorem expectedEntropyReduction_eq_binaryMI (beh : H → Behavior) {π : H → ℝ}
    (hπ : ∀ h, 0 < π h) (hsum : ∑ h, π h = 1)
    {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀' : p₀ < 1) (hp₁ : 0 < p₁) (hp₁' : p₁ < 1)
    (c : Term) :
    let y₁ := marginalLik beh π p₀ p₁ c true
    let y₀ := marginalLik beh π p₀ p₁ c false
    let post₁ := posterior beh π p₀ p₁ c true
    let post₀ := posterior beh π p₀ p₁ c false
    shannonEnt π - (y₁ * shannonEnt post₁ + y₀ * shannonEnt post₀) =
      binaryMI p₀ p₁ (acceptMass beh π c) ∧
    y₁ * klDiv post₁ π + y₀ * klDiv post₀ π =
      binaryMI p₀ p₁ (acceptMass beh π c) := by
  classical
  intro y₁ y₀ post₁ post₀
  set q := acceptMass beh π c
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun h _ => (hπ h).le
  have hq1 : q ≤ 1 := by
    calc
      q ≤ ∑ h, π h := Finset.sum_le_univ_sum_of_nonneg (fun h => (hπ h).le)
      _ = 1 := hsum
  have hy1_eq : y₁ = q * p₁ + (1 - q) * p₀ := marginalLik_true beh hsum p₀ p₁ c
  have hy0_eq : y₀ = 1 - (q * p₁ + (1 - q) * p₀) := marginalLik_false beh hsum p₀ p₁ c
  have hy1_pos : 0 < y₁ := by
    rw [hy1_eq]
    have h1 : 0 ≤ q * p₁ := mul_nonneg hq0 hp₁.le
    have h2 : 0 ≤ (1 - q) * p₀ := mul_nonneg (sub_nonneg.mpr hq1) hp₀.le
    rcases hq0.eq_or_lt with hq0' | hq0'
    · rw [← hq0']; linarith
    · linarith [mul_pos hq0' hp₁]
  have hy0_pos : 0 < y₀ := by
    rw [hy0_eq]
    have hlt : q * p₁ + (1 - q) * p₀ < 1 := by
      rcases hq0.eq_or_lt with hq0' | hq0'
      · rw [← hq0']; linarith
      · have h1 : q * p₁ < q * 1 := mul_lt_mul_of_pos_left hp₁' hq0'
        have h2 : (1 - q) * p₀ ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left hp₀'.le (sub_nonneg.mpr hq1)
        linarith
    linarith
  have hlik_pos (y : Bool) (h : H) : 0 < channelLik p₀ p₁ (lhsAccepts c (beh h)) y := by
    cases y <;> simp only [channelLik, ↓reduceIte, Bool.false_eq_true] <;> split <;> linarith
  have hkl_y (y : Bool) (hy : 0 < marginalLik beh π p₀ p₁ c y) :
      marginalLik beh π p₀ p₁ c y * klDiv (posterior beh π p₀ p₁ c y) π =
        (∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) y)) -
        marginalLik beh π p₀ p₁ c y * Real.log (marginalLik beh π p₀ p₁ c y) := by
    unfold klDiv posterior
    rw [Finset.mul_sum]
    have hterm (h : H) :
        marginalLik beh π p₀ p₁ c y *
          (π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y / marginalLik beh π p₀ p₁ c y *
            Real.log (π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y /
              marginalLik beh π p₀ p₁ c y / π h)) =
        π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) y) -
        π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y *
          Real.log (marginalLik beh π p₀ p₁ c y) := by
      have hratio : π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y /
          marginalLik beh π p₀ p₁ c y / π h =
          channelLik p₀ p₁ (lhsAccepts c (beh h)) y / marginalLik beh π p₀ p₁ c y := by
        field_simp [(hπ h).ne', hy.ne']
      rw [hratio, Real.log_div (hlik_pos y h).ne' hy.ne', ← mul_assoc,
        mul_div_cancel₀ _ hy.ne', mul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hent_y (y : Bool) (hy : 0 < marginalLik beh π p₀ p₁ c y) :
      marginalLik beh π p₀ p₁ c y * shannonEnt (posterior beh π p₀ p₁ c y) =
        -(∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y * Real.log (π h)) -
        marginalLik beh π p₀ p₁ c y * klDiv (posterior beh π p₀ p₁ c y) π := by
    rw [hkl_y y hy]
    unfold shannonEnt posterior
    rw [mul_neg, Finset.mul_sum]
    have hterm (h : H) :
        marginalLik beh π p₀ p₁ c y *
          (π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y / marginalLik beh π p₀ p₁ c y *
            Real.log (π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y /
              marginalLik beh π p₀ p₁ c y)) =
        π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y * Real.log (π h) +
        π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) y) -
        π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) y *
          Real.log (marginalLik beh π p₀ p₁ c y) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hy.ne',
        Real.log_div (mul_pos (hπ h) (hlik_pos y h)).ne' hy.ne',
        Real.log_mul (hπ h).ne' (hlik_pos y h).ne']
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    change _ = _ - (_ - marginalLik beh π p₀ p₁ c y * Real.log (marginalLik beh π p₀ p₁ c y))
    unfold marginalLik
    ring
  -- Sum of KL terms equals binaryMI
  have hkl_sum : y₁ * klDiv post₁ π + y₀ * klDiv post₀ π = binaryMI p₀ p₁ q := by
    rw [hkl_y true hy1_pos, hkl_y false hy0_pos]
    have hsplit_t :
        ∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) true) =
        q * (p₁ * Real.log p₁) + (1 - q) * (p₀ * Real.log p₀) := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h => lhsAccepts c (beh h))
        (fun h => π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) true))
      rw [← hs]
      have h1 : ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)),
          π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true *
            Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) true) =
          q * (p₁ * Real.log p₁) := by
        unfold q acceptMass
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh => ?_
        simp only [channelLik, ↓reduceIte, (Finset.mem_filter.mp hh).2, mul_assoc]
      have h2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)),
          π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true *
            Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) true) =
          (1 - q) * (p₀ * Real.log p₀) := by
        have hcomp : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h = 1 - q := by
          have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => lhsAccepts c (beh h)) π
          change q + _ = _ at this
          linarith
        rw [← hcomp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hnot : ¬ lhsAccepts c (beh h) := (Finset.mem_filter.mp hh).2
        simp only [channelLik, ↓reduceIte, ite_eq_right hnot, mul_assoc]
      rw [h1, h2]
    have hsplit_f :
        ∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) false) =
        q * ((1 - p₁) * Real.log (1 - p₁)) + (1 - q) * ((1 - p₀) * Real.log (1 - p₀)) := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h => lhsAccepts c (beh h))
        (fun h => π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false *
          Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) false))
      rw [← hs]
      have h1 : ∑ h ∈ Finset.univ.filter (fun h => lhsAccepts c (beh h)),
          π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false *
            Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) false) =
          q * ((1 - p₁) * Real.log (1 - p₁)) := by
        unfold q acceptMass
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hacc : lhsAccepts c (beh h) := (Finset.mem_filter.mp hh).2
        simp only [channelLik, Bool.false_eq_true, ↓reduceIte, ite_eq_left hacc, mul_assoc]
      have h2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)),
          π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false *
            Real.log (channelLik p₀ p₁ (lhsAccepts c (beh h)) false) =
          (1 - q) * ((1 - p₀) * Real.log (1 - p₀)) := by
        have hcomp : ∑ h ∈ Finset.univ.filter (fun h => ¬ lhsAccepts c (beh h)), π h = 1 - q := by
          have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => lhsAccepts c (beh h)) π
          change q + _ = _ at this
          linarith
        rw [← hcomp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hnot : ¬ lhsAccepts c (beh h) := (Finset.mem_filter.mp hh).2
        simp only [channelLik, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnot, mul_assoc]
      rw [h1, h2]
    rw [hsplit_t, hsplit_f]
    change _ - y₁ * Real.log y₁ + (_ - y₀ * Real.log y₀) = _
    rw [hy1_eq, hy0_eq]
    unfold binaryMI binEnt
    ring
  refine ⟨?_, hkl_sum⟩
  rw [hent_y true hy1_pos, hent_y false hy0_pos]
  have hprior_sum :
      (∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true * Real.log (π h)) +
      (∑ h, π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false * Real.log (π h)) =
      ∑ h, π h * Real.log (π h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hlik_sum : channelLik p₀ p₁ (lhsAccepts c (beh h)) true +
        channelLik p₀ p₁ (lhsAccepts c (beh h)) false = 1 := by
      simp only [channelLik, ↓reduceIte, Bool.false_eq_true]
      split <;> ring
    calc
      π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) true * Real.log (π h) +
          π h * channelLik p₀ p₁ (lhsAccepts c (beh h)) false * Real.log (π h) =
        π h * (channelLik p₀ p₁ (lhsAccepts c (beh h)) true +
          channelLik p₀ p₁ (lhsAccepts c (beh h)) false) * Real.log (π h) := by ring
      _ = π h * Real.log (π h) := by rw [hlik_sum, mul_one]
  unfold shannonEnt
  linarith [hkl_sum, hprior_sum]

end Design

/-! ### Data processing bound, BSC optimality, and noisy separation -/

/-- Data processing inequality: the binary mutual information of any noisy
channel on a pool of prior mass `q` never exceeds the binary entropy `binEnt q`. -/
theorem binaryMI_le_binEnt {p₀ p₁ q : ℝ}
    (hp₀ : 0 < p₀) (hp₀' : p₀ < 1) (hp₁ : 0 < p₁) (hp₁' : p₁ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    binaryMI p₀ p₁ q ≤ binEnt q := by
  set y₁ := q * p₁ + (1 - q) * p₀
  set y₀ := 1 - y₁
  have hy1 : 0 < y₁ := by nlinarith
  have hy0 : 0 < y₀ := by
    have : y₁ < 1 := by nlinarith
    linarith
  have hy0_eq : y₀ = q * (1 - p₁) + (1 - q) * (1 - p₀) := by simp only [y₀, y₁]; ring
  have h1_pos : 0 ≤ q * p₁ / y₁ := div_nonneg (mul_nonneg hq0.le hp₁.le) hy1.le
  have h1_le : q * p₁ / y₁ ≤ 1 := (div_le_one hy1).mpr (by nlinarith)
  have h0_pos : 0 ≤ q * (1 - p₁) / y₀ :=
    div_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hp₁'.le)) hy0.le
  have h0_le : q * (1 - p₁) / y₀ ≤ 1 := (div_le_one hy0).mpr (by rw [hy0_eq]; nlinarith)
  have hcomp1 : 1 - q * p₁ / y₁ = (1 - q) * p₀ / y₁ := by
    field_simp [hy1.ne']; simp only [y₁]; ring
  have hcomp0 : 1 - q * (1 - p₁) / y₀ = (1 - q) * (1 - p₀) / y₀ := by
    field_simp [hy0.ne']; rw [hy0_eq]; ring
  have hident : binEnt q - binaryMI p₀ p₁ q =
      y₁ * binEnt (q * p₁ / y₁) + y₀ * binEnt (q * (1 - p₁) / y₀) := by
    unfold binaryMI binEnt
    rw [hcomp1, hcomp0]
    have hlog1 : Real.log (q * p₁ / y₁) = Real.log q + Real.log p₁ - Real.log y₁ := by
      rw [Real.log_div (mul_pos hq0 hp₁).ne' hy1.ne', Real.log_mul hq0.ne' hp₁.ne']
    have hlog2 : Real.log ((1 - q) * p₀ / y₁) = Real.log (1 - q) + Real.log p₀ - Real.log y₁ := by
      rw [Real.log_div (mul_pos (sub_pos.mpr hq1) hp₀).ne' hy1.ne',
        Real.log_mul (sub_pos.mpr hq1).ne' hp₀.ne']
    have hlog3 : Real.log (q * (1 - p₁) / y₀) =
        Real.log q + Real.log (1 - p₁) - Real.log y₀ := by
      rw [Real.log_div (mul_pos hq0 (sub_pos.mpr hp₁')).ne' hy0.ne',
        Real.log_mul hq0.ne' (sub_pos.mpr hp₁').ne']
    have hlog4 : Real.log ((1 - q) * (1 - p₀) / y₀) =
        Real.log (1 - q) + Real.log (1 - p₀) - Real.log y₀ := by
      rw [Real.log_div (mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hp₀')).ne' hy0.ne',
        Real.log_mul (sub_pos.mpr hq1).ne' (sub_pos.mpr hp₀').ne']
    rw [hlog1, hlog2, hlog3, hlog4]
    have hmul1 : y₁ * (q * p₁ / y₁) = q * p₁ := mul_div_cancel₀ _ hy1.ne'
    have hmul2 : y₁ * ((1 - q) * p₀ / y₁) = (1 - q) * p₀ := mul_div_cancel₀ _ hy1.ne'
    have hmul3 : y₀ * (q * (1 - p₁) / y₀) = q * (1 - p₁) := mul_div_cancel₀ _ hy0.ne'
    have hmul4 : y₀ * ((1 - q) * (1 - p₀) / y₀) = (1 - q) * (1 - p₀) := mul_div_cancel₀ _ hy0.ne'
    have hsum1 : q * p₁ + (1 - q) * p₀ = y₁ := rfl
    have hsum0 : q * (1 - p₁) + (1 - q) * (1 - p₀) = y₀ := hy0_eq.symm
    have hy0_def : 1 - (q * p₁ + (1 - q) * p₀) = y₀ := rfl
    rw [hy0_def]
    calc
      -(q * Real.log q + (1 - q) * Real.log (1 - q)) -
          (-(y₁ * Real.log y₁ + y₀ * Real.log y₀) -
            (q * -(p₁ * Real.log p₁ + (1 - p₁) * Real.log (1 - p₁)) +
              (1 - q) * -(p₀ * Real.log p₀ + (1 - p₀) * Real.log (1 - p₀))))
        = -(q * p₁ * (Real.log q + Real.log p₁ - Real.log y₁) +
            (1 - q) * p₀ * (Real.log (1 - q) + Real.log p₀ - Real.log y₁)) -
          (q * (1 - p₁) * (Real.log q + Real.log (1 - p₁) - Real.log y₀) +
            (1 - q) * (1 - p₀) * (Real.log (1 - q) + Real.log (1 - p₀) - Real.log y₀)) := by
        linear_combination -(Real.log y₁) * hsum1 - (Real.log y₀) * hsum0
      _ = y₁ * -(q * p₁ / y₁ * (Real.log q + Real.log p₁ - Real.log y₁) +
            (1 - q) * p₀ / y₁ * (Real.log (1 - q) + Real.log p₀ - Real.log y₁)) +
          y₀ * -(q * (1 - p₁) / y₀ * (Real.log q + Real.log (1 - p₁) - Real.log y₀) +
            (1 - q) * (1 - p₀) / y₀ * (Real.log (1 - q) + Real.log (1 - p₀) - Real.log y₀)) := by
        simp only [mul_neg, mul_add, ← mul_assoc, hmul1, hmul2, hmul3, hmul4]
        ring
  have hnn : 0 ≤ y₁ * binEnt (q * p₁ / y₁) + y₀ * binEnt (q * (1 - p₁) / y₀) :=
    add_nonneg (mul_nonneg hy1.le (binEnt_nonneg h1_pos h1_le))
      (mul_nonneg hy0.le (binEnt_nonneg h0_pos h0_le))
  linarith

/-- Binary mutual information under a binary symmetric channel `BSC(ε)`. -/
theorem binaryMI_bsc (ε q : ℝ) :
    binaryMI ε (1 - ε) q = binEnt (q * (1 - ε) + (1 - q) * ε) - binEnt ε := by
  unfold binaryMI
  rw [binEnt_symm ε]
  ring

/-- The capacity of `BSC(ε)` at the balanced split `q = 1 / 2` is strictly
positive for every `ε ∈ (0, 1 / 2)`. -/
theorem bsc_capacity_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < binaryMI ε (1 - ε) (1 / 2) := by
  rw [binaryMI_bsc, show (1 / 2 : ℝ) * (1 - ε) + (1 - 1 / 2) * ε = 1 / 2 by ring, binEnt_half]
  linarith [binEnt_lt_log_two hε0 (by linarith) (ne_of_lt hε1)]

/-- **Optimal balanced split under BSC(ε):**
For any error rate `ε ∈ (0, 1 / 2)` and any pool prior mass `q ∈ [0, 1]`,
expected information gain is bounded by the balanced split `q = 1 / 2`,
with strict inequality whenever `q ≠ 1 / 2`. -/
theorem bsc_optimal_split_half {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryMI ε (1 - ε) q ≤ binaryMI ε (1 - ε) (1 / 2) ∧
      (q ≠ 1 / 2 → binaryMI ε (1 - ε) q < binaryMI ε (1 - ε) (1 / 2)) := by
  rw [binaryMI_bsc, binaryMI_bsc,
    show (1 / 2 : ℝ) * (1 - ε) + (1 - 1 / 2) * ε = 1 / 2 by ring, binEnt_half]
  set p := q * (1 - ε) + (1 - q) * ε
  have hp0 : 0 < p := by nlinarith
  have hp1 : p < 1 := by nlinarith
  refine ⟨by linarith [binEnt_le_log_two hp0 hp1], fun hne => ?_⟩
  have hpne : p ≠ 1 / 2 := by
    intro h
    apply hne
    have : (q - 1 / 2) * (1 - 2 * ε) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · linarith
  linarith [binEnt_lt_log_two hp0 hp1 hpne]

/-- Nonnegativity of binary mutual information for any noisy channel `(p₀, p₁)`
and acceptance mass `q ∈ [0, 1]`. -/
theorem binaryMI_nonneg {p₀ p₁ q : ℝ}
    (hp₀ : 0 < p₀) (hp₀' : p₀ < 1) (hp₁ : 0 < p₁) (hp₁' : p₁ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ binaryMI p₀ p₁ q := by
  set y₁ := q * p₁ + (1 - q) * p₀
  set y₀ := 1 - y₁
  have hy1 : 0 < y₁ := by
    rcases hq0.eq_or_lt with rfl | hqp
    · simp only [y₁]; linarith
    · linarith [mul_pos hqp hp₁, mul_nonneg (sub_nonneg.mpr hq1) hp₀.le]
  have hy1_lt : y₁ < 1 := by
    rcases hq0.eq_or_lt with rfl | hqp
    · simp only [y₁]; linarith
    · have h1 : q * p₁ < q * 1 := mul_lt_mul_of_pos_left hp₁' hqp
      have h2 : (1 - q) * p₀ ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left hp₀'.le (sub_nonneg.mpr hq1)
      simp only [y₁]; linarith
  have hy0 : 0 < y₀ := by simp only [y₀]; linarith
  have binKL_nn : ∀ {a b : ℝ}, 0 < a → a < 1 → 0 < b → b < 1 →
      0 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
    intro a b ha0 ha1 hb0 hb1
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : Real.log ((1 - b) / (1 - a)) ≤ (1 - b) / (1 - a) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1))
    have h1' : a * Real.log (b / a) ≤ b - a := by
      have hm := mul_le_mul_of_nonneg_left h1 ha0.le
      have he : a * (b / a - 1) = b - a := by field_simp [ha0.ne']
      linarith
    have h2' : (1 - a) * Real.log ((1 - b) / (1 - a)) ≤ (1 - b) - (1 - a) := by
      have hm := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha1.le)
      have he : (1 - a) * ((1 - b) / (1 - a) - 1) = (1 - b) - (1 - a) := by
        field_simp [(sub_pos.mpr ha1).ne']
      linarith
    rw [Real.log_div hb0.ne' ha0.ne'] at h1'
    rw [Real.log_div (sub_pos.mpr hb1).ne' (sub_pos.mpr ha1).ne'] at h2'
    rw [Real.log_div ha0.ne' hb0.ne', Real.log_div (sub_pos.mpr ha1).ne' (sub_pos.mpr hb1).ne']
    linarith
  have hk1 := binKL_nn hp₁ hp₁' hy1 hy1_lt
  have hk0 := binKL_nn hp₀ hp₀' hy1 hy1_lt
  have hsum : 0 ≤ q * (p₁ * Real.log (p₁ / y₁) + (1 - p₁) * Real.log ((1 - p₁) / (1 - y₁))) +
      (1 - q) * (p₀ * Real.log (p₀ / y₁) + (1 - p₀) * Real.log ((1 - p₀) / (1 - y₁))) :=
    add_nonneg (mul_nonneg hq0 hk1) (mul_nonneg (sub_nonneg.mpr hq1) hk0)
  rw [Real.log_div hp₁.ne' hy1.ne', Real.log_div (sub_pos.mpr hp₁').ne' hy0.ne',
    Real.log_div hp₀.ne' hy1.ne', Real.log_div (sub_pos.mpr hp₀').ne' hy0.ne'] at hsum
  have heq : q * (p₁ * (Real.log p₁ - Real.log y₁) + (1 - p₁) * (Real.log (1 - p₁) - Real.log (1 - y₁))) +
      (1 - q) * (p₀ * (Real.log p₀ - Real.log y₁) + (1 - p₀) * (Real.log (1 - p₀) - Real.log (1 - y₁))) =
      binaryMI p₀ p₁ q := by
    unfold binaryMI binEnt
    have hy1_def : q * p₁ + (1 - q) * p₀ = y₁ := rfl
    have hy0_def : q * (1 - p₁) + (1 - q) * (1 - p₀) = 1 - y₁ := by simp only [y₁]; ring
    linear_combination -(Real.log y₁) * hy1_def - (Real.log (1 - y₁)) * hy0_def
  linarith

/-- **Unbounded noisy separation over unpooled probes:**
Under `BSC(ε)` (`0 < ε < 1 / 2`), the ratio of expected information gain of a
single unpooled atomic probe (`q = 1 / N`) to a balanced `J`-pooled probe
(`q = 1 / 2`) converges to `0` as `N → ∞`. -/
theorem noisy_unpooled_ratio_tendsto_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun N : ℕ => binaryMI ε (1 - ε) (1 / (N : ℝ)) / binaryMI ε (1 - ε) (1 / 2))
      atTop (𝓝 0) := by
  have hcap : 0 < binaryMI ε (1 - ε) (1 / 2) := bsc_capacity_pos hε0 hε1
  have hbin : Tendsto (fun N : ℕ => binEnt (1 / (N : ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hsqrt_inv : Tendsto (fun N : ℕ => 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul 2
    have hterm1_neg : Tendsto (fun N : ℕ => -((1 / (N : ℝ)) * Real.log (1 / (N : ℝ)))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hpos : 0 < (N : ℝ) := by linarith
        rw [one_div, Real.log_inv, mul_neg, neg_neg]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (Real.log_nonneg hN1)
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hpos : 0 < (N : ℝ) := by linarith
        have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hpos
        rw [one_div, Real.log_inv, mul_neg, neg_neg]
        have hlog : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
          have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos hsq
          have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
            rw [Real.log_sqrt hpos.le]; ring
          linarith
        calc
          (N : ℝ)⁻¹ * Real.log (N : ℝ) ≤ (N : ℝ)⁻¹ * (2 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hpos.le)
          _ = 2 / Real.sqrt (N : ℝ) := by
            field_simp [hpos.ne', hsq.ne']
            exact Real.sq_sqrt hpos.le
    have hterm1 : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * Real.log (1 / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hterm1_neg.neg
    have hterm2 : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * Real.log (1 - 1 / (N : ℝ)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
      have hlog : Tendsto (fun N : ℕ => Real.log (1 - 1 / (N : ℝ))) atTop (𝓝 0) := by
        simpa [Real.log_one, Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
      simpa using hsub.mul hlog
    unfold binEnt
    simpa using (hterm1.add hterm2).neg
  have hupper : Tendsto (fun N : ℕ => binEnt (1 / (N : ℝ)) / binaryMI ε (1 - ε) (1 / 2))
      atTop (𝓝 0) := by
    simpa using hbin.div_const (binaryMI ε (1 - ε) (1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hq0 : 0 ≤ 1 / (N : ℝ) := by positivity
    have hq1 : 1 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact div_nonneg (binaryMI_nonneg hε0 (by linarith) (by linarith) (by linarith) hq0 hq1) hcap.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hq0 : 0 < 1 / (N : ℝ) := by positivity
    have hq1 : 1 / (N : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact div_le_div_of_nonneg_right
      (binaryMI_le_binEnt hε0 (by linarith) (by linarith) (by linarith) hq0 hq1) hcap.le

end Hstar.Diffusion.NoisyProbeDesign
