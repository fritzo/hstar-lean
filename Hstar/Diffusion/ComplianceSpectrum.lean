module

public import Hstar.Diffusion.ComplianceJet
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectral stability of finite compliance recurrences

The complexification of the transfer operator controls stability of the
real recurrence. Gelfand's formula gives a contractive power.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology Matrix Matrix.Norms.Elementwise NNReal ENNReal

namespace Hstar.Diffusion

variable {E κ : Type*} [Fintype E] [Fintype κ]

/-- Complex matrices with one augmented coordinate, indexed by the classes. -/
abbrev ComplexJets (E κ : Type*) := E → Matrix (Option κ) (Option κ) ℂ

/-- Regard the real raw moment entries as complex numbers. -/
def complexifyJetFamily (M : E → JetMatrix κ) : ComplexJets E κ :=
  fun e => (M e).map Complex.ofReal

theorem norm_complexifyJetFamily (M : E → JetMatrix κ) : ‖complexifyJetFamily M‖ = ‖M‖ := by
  simp only [complexifyJetFamily, Pi.norm_def, Matrix.nnnorm_map_eq _ _ Complex.nnnorm_real]

private theorem exists_nnnorm_pow_lt_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (A : R) (radius : spectralRadius ℂ A < 1) : ∃ m : ℕ, 0 < m ∧ ‖A ^ m‖₊ < 1 := by
  have limit := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
  have bound := limit.eventually (gt_mem_nhds radius)
  obtain ⟨m, small, pos⟩ := (bound.and (eventually_gt_atTop (0 : ℕ))).exists
  have realPos : 0 < 1 / (m : ℝ) := by positivity
  have : (‖A ^ m‖₊ : ℝ≥0∞) < 1 := by
    simpa only [ENNReal.one_rpow] using (ENNReal.rpow_lt_rpow_iff realPos).mp
      (small.trans_eq (ENNReal.one_rpow _).symm)
  exact ⟨m, pos, by exact_mod_cast this⟩

private theorem contraction_power_of_spectralRadius {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (lift : X → Y)
    (norm_lift : ∀ x, ‖lift x‖ = ‖x‖) (f : X → X) (R : Y →L[ℂ] Y)
    (agrees : ∀ x y, lift (f x - f y) = R (lift (x - y)))
    (radius : spectralRadius ℂ R < 1) : ∃ m : ℕ, 0 < m ∧ ∃ q : ℝ≥0, ContractingWith q f^[m] := by
  obtain ⟨m, pos, hnorm⟩ := exists_nnnorm_pow_lt_one R radius
  have diff (n : ℕ) (x y : X) : lift (f^[n] x - f^[n] y) = (R ^ n) (lift (x - y)) := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', agrees, ih, pow_succ',
        mul_apply_eq_comp]
  refine ⟨m, pos, ‖R ^ m‖₊, hnorm, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  calc
    dist (f^[m] x) (f^[m] y) = ‖lift (f^[m] x - f^[m] y)‖ := by rw [norm_lift, dist_eq_norm]
    _ = ‖(R ^ m) (lift (x - y))‖ := congrArg norm (diff m x y)
    _ ≤ ‖R ^ m‖ * ‖lift (x - y)‖ := (R ^ m).le_opNorm _
    _ = _ := by rw [norm_lift, dist_eq_norm]; rfl

omit [Fintype E] in
/-- A complex linear transfer with spectral radius less than one suffices.
The compatibility equation specifies its restriction to the real
difference of two moment families. -/
theorem jetUpdate_existsUnique_of_spectralRadius [Finite E] {η : Type*} [Fintype η]
    (base : E → JetMatrix κ) (child : E → η → E) (weight : E → η → ℝ)
    (jacobian : E → η → Matrix κ κ ℝ)
    (base_psd : ∀ e, (base e).PosSemidef) (nonneg : ∀ e j, 0 ≤ weight e j)
    (R : ComplexJets E κ →L[ℂ] ComplexJets E κ)
    (agrees : ∀ M N, complexifyJetFamily (jetUpdate base child weight jacobian M -
      jetUpdate base child weight jacobian N) = R (complexifyJetFamily (M - N)))
    (radius : spectralRadius ℂ R < 1) :
    ∃ M, jetUpdate base child weight jacobian M = M ∧ (∀ e, (M e).PosSemidef) ∧
      Tendsto (fun n => (jetUpdate base child weight jacobian)^[n] 0) atTop (𝓝 M) ∧
      ∀ N, jetUpdate base child weight jacobian N = N → N = M := by
  let : Fintype E := Fintype.ofFinite E
  obtain ⟨m, positive, q, contract⟩ := contraction_power_of_spectralRadius complexifyJetFamily
    norm_complexifyJetFamily (jetUpdate base child weight jacobian) R agrees radius
  exact jetUpdate_existsUnique_of_iterate base child weight jacobian base_psd nonneg positive contract

/-- Complexify the linear part of the finite transfer recurrence. -/
noncomputable def complexJetTransfer {η : Type*} [Fintype η] (child : E → η → E)
    (weight : E → η → ℝ) (jacobian : E → η → Matrix κ κ ℝ) :
    ComplexJets E κ →L[ℂ] ComplexJets E κ :=
  LinearMap.toContinuousLinearMap {
    toFun M e := ∑ j, (weight e j : ℂ) •
      ((liftJacobian (jacobian e j)).map Complex.ofReal * M (child e j) *
        ((liftJacobian (jacobian e j))ᴴ).map Complex.ofReal)
    map_add' M N := by
      funext e
      simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    map_smul' z M := by
      funext e
      simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }

theorem complexJetTransfer_agrees {η : Type*} [Fintype η] (base : E → JetMatrix κ)
    (child : E → η → E) (weight : E → η → ℝ) (jacobian : E → η → Matrix κ κ ℝ) (M N : E → JetMatrix κ) :
    complexifyJetFamily (jetUpdate base child weight jacobian M - jetUpdate base child weight jacobian N) =
      complexJetTransfer child weight jacobian (complexifyJetFamily (M - N)) := by
  classical
  funext e
  simp only [complexifyJetFamily, Pi.sub_apply, jetUpdate, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, complexJetTransfer, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  let lift := Complex.ofRealHom.mapMatrix (m := Option κ)
  change lift (∑ j, weight e j • (_ * (M (child e j) - N (child e j)) * _)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let J := liftJacobian (jacobian e j)
  change (weight e j • (J * (M (child e j) - N (child e j)) * Jᴴ)).map Complex.ofReal = _
  rw [Matrix.map_smul' _ _ _ Complex.ofReal_mul]
  change _ • ((J * (M (child e j) - N (child e j)) * Jᴴ).map Complex.ofRealHom) = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

/-- Positive-semidefinite convergence at spectral radius below one for
the canonical complexification of the child transfer. -/
theorem jetUpdate_converges {η : Type*} [Fintype η] (base : E → JetMatrix κ)
    (child : E → η → E) (weight : E → η → ℝ) (jacobian : E → η → Matrix κ κ ℝ)
    (base_psd : ∀ e, (base e).PosSemidef) (nonneg : ∀ e j, 0 ≤ weight e j)
    (radius : spectralRadius ℂ (complexJetTransfer child weight jacobian) < 1) :
    ∃ M, jetUpdate base child weight jacobian M = M ∧ (∀ e, (M e).PosSemidef) ∧
      Tendsto (fun n => (jetUpdate base child weight jacobian)^[n] 0) atTop (𝓝 M) ∧
      ∀ N, jetUpdate base child weight jacobian N = N → N = M :=
  jetUpdate_existsUnique_of_spectralRadius base child weight jacobian base_psd nonneg _
    (complexJetTransfer_agrees base child weight jacobian) radius

end Hstar.Diffusion
