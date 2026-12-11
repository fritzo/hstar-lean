module

public import Hstar.ForMathlib.MarkovTwistPath

/-!
# Failure of average calibration and local residual control

A rare, overvalued state suppresses the chance of leaving it. Separately,
a nearly disconnected chain can have uniformly small Bellman residual
even for a potential with arbitrary contrast.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.TwistExample

/-- The state with name `false` has stationary mass `p` and each step
redraws from stationarity with probability `k`. -/
noncomputable def twoState (p k : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1) : ReversibleChain Bool := by
  let mass (x : Bool) : ℝ := if x then 1 - p else p
  let step (x y : Bool) : ℝ := (if x = y then 1 - k else 0) + k * mass y
  refine ReversibleChain.ofKernel mass step ?_ ?_ ?_ ?_ ?_
  · intro x; cases x <;> simp [mass, hp, sub_pos.mpr hp']
  · simp [mass]
  · intro x y
    have hm : 0 ≤ mass y := by cases y <;> simp [mass, hp.le, sub_nonneg.mpr hp'.le]
    exact add_nonneg (by split <;> linarith) (mul_nonneg hk hm)
  · intro x
    cases x <;> simp [step, mass] <;> ring
  · intro x y
    cases x <;> cases y <;> simp [step, mass] <;> ring

theorem twoState_kernel (p k : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (x y : Bool) :
    (twoState p k hp hp' hk hk').kernel x y =
      (if x = y then 1 - k else 0) + k * (if y then 1 - p else p) := by
  unfold twoState ReversibleChain.kernel ReversibleChain.ofKernel
  exact mul_div_cancel_left₀ _ ((twoState p k hp hp' hk hk').mass_pos x).ne'

/-- The learned value multiplies the potential at the rare state by `M`. -/
noncomputable def spike (M : ℝ) (x : Bool) : ℝ := if x then 1 else M

theorem spike_pos {M : ℝ} (hM : 0 < M) (x : Bool) : 0 < spike M x := by
  cases x <;> simp [spike, hM]

private theorem twoState_hitBy_le (D : ReversibleChain Bool) (n : ℕ) :
    D.hitBy {true} n false ≤ (n : ℝ) * D.kernel false true := by
  induction n with
  | zero => simp [ReversibleChain.hitBy, ReversibleChain.survival]
  | succ n ih =>
    have row : D.kernel false false ≤ 1 := by
      have hs := D.kernel_sum false
      rw [Fintype.sum_bool] at hs
      linarith [D.kernel_nonneg false true]
    rw [D.hitBy_succ_of_not_mem _ (by decide), Fintype.sum_bool, D.hitBy_eq_one _ (by simp), mul_one,
      Nat.cast_succ, add_mul, one_mul]
    rw [add_comm (D.kernel false true)]
    exact add_le_add_left ((mul_le_of_le_one_left (D.hitBy_nonneg _ _ _) row).trans ih) _

/-- The constant one is exactly harmonic. Its perturbation has stationary
mean squared error at most `M⁻²` and a hit probability at most `n/M`
from the overvalued state. The reference exits in one step with
probability at least one quarter. -/
theorem exists_rareState_trap {M : ℝ} (hM : 2 ≤ M) :
    ∃ (C : ReversibleChain Bool) (h : Bool → ℝ) (hp : ∀ x, 0 < h x),
      C.mean (fun x => (h x - 1) ^ 2) ≤ 1 / M ^ 2 ∧
      1 / 4 ≤ C.kernel false true ∧ ∀ n,
      (C.twist h hp).hitBy {true} n false ≤ (n : ℝ) / M := by
  have mpos : 0 < M := by linarith
  let p : ℝ := 1 / M ^ 4
  have ppos : 0 < p := by positivity
  have ple : p ≤ 1 / 2 := by
    have bound : (2 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM _
    dsimp [p]
    apply (div_le_iff₀ (by positivity : 0 < M ^ 4)).mpr
    linarith
  let C := twoState p (1 / 2) ppos (by linarith) (by norm_num) (by norm_num)
  let h := spike M
  let hp := spike_pos mpos
  refine ⟨C, h, hp, ?_, ?_, ?_⟩
  · rw [ReversibleChain.mean, Fintype.sum_bool]
    change (1 - p) * (1 - 1) ^ 2 + p * (M - 1) ^ 2 ≤ 1 / M ^ 2
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    dsimp only [p]
    have bound := pow_le_pow_left₀ (by linarith : 0 ≤ M - 1) (by linarith : M - 1 ≤ M) 2
    field_simp
    nlinarith
  · dsimp only [C]
    rw [twoState_kernel]
    norm_num
    linarith
  · intro n
    apply (twoState_hitBy_le (C.twist h hp) n).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    rw [C.twist_kernel, ReversibleChain.twistAverage, Fintype.sum_bool]
    dsimp only [C, h]
    simp only [twoState_kernel, spike, Bool.false_eq_true, ↓reduceIte,
      zero_add, mul_one]
    calc
      _ ≤ (1 / 2) / (M / 2) := by
        apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
        nlinarith [mul_nonneg ppos.le mpos.le]
      _ = M⁻¹ := by ring

/-- Even uniformly small relative Bellman residuals allow arbitrarily
large potential contrast on a connected reversible two-state chain.
The constant one is an exact harmonic reference. -/
theorem exists_small_residual_large_contrast {M δ : ℝ} (hM : 1 < M) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ (C : ReversibleChain Bool) (h : Bool → ℝ),
      (∀ x y, 0 < C.kernel x y) ∧
      (∀ x, 0 < h x) ∧ h false / h true = M ∧
      ∀ x, 1 - δ ≤ C.twistResidual h x ∧ C.twistResidual h x ≤ 1 + δ := by
  have mp : 0 < M := by linarith
  let k := δ / M
  have kp : 0 < k := div_pos hδ mp
  have kM : k * M = δ := div_mul_cancel₀ _ mp.ne'
  have kl : k ≤ δ := by
    dsimp only [k]
    apply (div_le_iff₀ mp).mpr
    nlinarith
  have klt : k < 1 := kl.trans_lt hδ'
  let C := twoState (1 / 2) k (by norm_num) (by norm_num) kp.le klt.le
  refine ⟨C, spike M, ?_, spike_pos mp, by simp [spike], ?_⟩
  · intro x y
    dsimp only [C]
    rw [twoState_kernel]
    cases x <;> cases y <;> norm_num <;> linarith
  · intro x
    have off : 0 ≤ k * M := (mul_pos kp mp).le
    cases x
    · simp only [C, ReversibleChain.twistResidual, ReversibleChain.twistAverage, Fintype.sum_bool,
        twoState_kernel, spike]
      norm_num
      constructor
      · apply sub_le_iff_le_add.mp
        apply (le_div_iff₀ mp).mpr
        nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (show (1 : ℝ) ≤ M by linarith))]
      · apply (div_le_iff₀ mp).mpr
        nlinarith
    · simp only [C, ReversibleChain.twistResidual, ReversibleChain.twistAverage, Fintype.sum_bool,
        twoState_kernel, spike]
      norm_num
      constructor <;> nlinarith

end Hstar.TwistExample
