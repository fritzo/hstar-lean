module

public import Hstar.Markov.SkewBalance
public import Hstar.Markov.StationarySums

/-!
# Variance gain over the additive reversibilization

The comparator averages stationary flows in the two time directions.
The exact gain is twice its Dirichlet energy of the difference between
the two Poisson solutions. No irreducibility assumption is needed.
-/

@[expose] public noncomputable section

namespace Hstar.SkewReversibleChain

open OracleKernel

variable {α : Type*} [Fintype α] (C : SkewReversibleChain α)

/-- Average a chain with its stationary time reversal. -/
def additive : ReversibleChain α where
  mass := C.mass
  mass_pos := C.pos
  mass_sum := C.total
  flow i j := (C.mass i * C.kernel.step i j + C.mass j * C.kernel.step j i) / 2
  flow_symm _ _ := by rw [add_comm]
  flow_nonneg _ _ := div_nonneg (add_nonneg
    (mul_nonneg (C.pos _).le (C.kernel.nonneg ..)) (mul_nonneg (C.pos _).le (C.kernel.nonneg ..))) (by norm_num)
  flow_sum i := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      C.kernel.row_sum, show ∑ j, C.mass j * C.kernel.step j i = C.mass i from congrFun C.stationary i]
    ring

private theorem energy (g : α → ℝ) :
    C.additive.dirichlet g g = moment C.mass (g - C.kernel.transition g) g := by
  have cross : (∑ i, ∑ j, C.mass i * C.additive.kernel i j * (g i * g j)) =
      ∑ i, ∑ j, C.mass i * C.kernel.step i j * (g i * g j) := by
    have h (i j) : C.mass i * C.additive.kernel i j =
        (C.mass i * C.kernel.step i j + C.mass j * C.kernel.step j i) / 2 :=
      C.additive.mass_mul_kernel i j
    simp only [h, div_mul_eq_mul_div, add_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_add_distrib]
    have e : (∑ i, ∑ j, C.mass j * C.kernel.step j i * (g i * g j)) =
        ∑ i, ∑ j, C.mass i * C.kernel.step i j * (g i * g j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (g _)]
    rw [e]
    ring
  rw [ReversibleChain.dirichlet_eq_sum]
  change moment C.mass (g - (OracleKernel.ofReversible C.additive).transition g) g = _
  simp only [moment, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    transition_apply, OracleKernel.ofReversible, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc] at cross
  congr 1
  simpa only [mul_assoc, mul_comm (g _) (g _)] using cross


private theorem orthogonal (g h : α → ℝ) (hh : C.kernel.transition h = h) :
    C.additive.dirichlet g h = 0 := by
  have he : C.additive.dirichlet h h = 0 := by
    rw [C.energy, hh, sub_self]
    simp [moment]
  let R := C.additive
  have nn (i j) := mul_nonneg (R.flow_nonneg i j) (mul_self_nonneg (h i - h j))
  have hz : ∑ i, ∑ j, R.flow i j * ((h i - h j) * (h i - h j)) = 0 :=
    (div_eq_zero_iff.mp he).resolve_right (by norm_num)
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp hz
  unfold ReversibleChain.dirichlet
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  refine Finset.sum_eq_zero fun j _ => ?_
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp
    (row i (Finset.mem_univ _)) j (Finset.mem_univ _)
  rcases mul_eq_zero.mp e with e | e
  · exact mul_eq_zero_of_left e _
  · rw [(mul_eq_zero.mp e).elim id id, mul_zero, mul_zero]

/-- A finite variance rate for the reversible average implies one for
the original chain, with an exact nonnegative correction. -/
theorem variance_gain (f : α → ℝ) {v : ℝ}
    (hv : (OracleKernel.ofReversible C.additive).HasVarianceRate C.mass f v) :
    ∃ (w : ℝ) (g x : α → ℝ),
      C.kernel.HasVarianceRate C.mass f w ∧
      g - (OracleKernel.ofReversible C.additive).transition g = f ∧
      x - C.kernel.transition x = f ∧
      w + 2 * C.additive.dirichlet (g - x) (g - x) = v ∧ w ≤ v := by
  let P := OracleKernel.ofReversible C.additive
  have hs : P.IsStationary C.mass := ofReversible_stationary C.additive
  obtain ⟨g, hg⟩ := P.poisson_of_rate C.pos hs f hv
  have eg (z) : C.additive.dirichlet g z = moment C.mass f z := by
    rw [ReversibleChain.dirichlet_eq_sum, ← hg]
    rfl
  obtain ⟨x, h, hh, hx⟩ := C.kernel.decompose C.pos C.stationary f
  have hz : h = 0 := by
    apply moment_zero C.pos
    have ho := C.orthogonal g h hh
    rw [eg, ← hx] at ho
    have he := C.kernel.harmonic_orthogonal C.pos C.stationary hh x
    simp only [moment, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib] at ho he ⊢
    linarith
  rw [hz, add_zero] at hx
  have ev := tendsto_nhds_unique hv (P.poisson_rate C.pos hs f g hg)
  refine ⟨_, g, x, C.kernel.poisson_rate C.pos C.stationary f x hx, hg, hx, ?_⟩
  have gain : 2 * moment C.mass f x - moment C.mass f f +
      2 * C.additive.dirichlet (g - x) (g - x) = v := by
    rw [ReversibleChain.dirichlet_sub_left, ReversibleChain.dirichlet_sub_right,
      ReversibleChain.dirichlet_sub_right, C.additive.dirichlet_symm x g, eg, eg,
      C.energy x, hx, ev]
    ring
  exact ⟨gain, by linarith [C.additive.dirichlet_nonneg (g - x)]⟩

end Hstar.SkewReversibleChain
