module

public import Hstar.Markov.IharaBass
import Hstar.Markov.RegularSpectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The graph Riemann hypothesis for regular support

Poles are specified algebraically as zeros of the reciprocal zeta polynomial.
-/

@[expose] public section

namespace Hstar.ReversibleChain

open Matrix
open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α] (C : ReversibleChain α)

/-- Equal positive transition weights give the required degree matrix. -/
theorem regularDegree {d : ℕ} (hd : 2 ≤ d)
    (hu : ∀ v w, C.kernel v w = 0 ∨ C.kernel v w = (d : ℝ)⁻¹) :
    C.sourceIncidence * (C.reversal * C.targetIncidence) - 1 =
      ((d : ℂ) - 1) • (1 : Matrix α α ℂ) := by
  have hp : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he (v : α) (e : C.PositiveEdge) :
      C.sourceIncidence v e = ((d : ℝ) * C.outgoing v e : ℝ) := by
    have hn : C.kernel e.val.1 e.val.2 ≠ 0 :=
      (div_pos e.property (C.mass_pos _)).ne'
    by_cases h : v = e.val.1 <;>
      simp [sourceIncidence, outgoing, h, (hu _ _).resolve_left hn, hp]
  have hs (v : α) : ∑ e, C.sourceIncidence v e = d := by
    have h : ∑ e, C.outgoing v e = 1 := by
      simpa [C.kernel_sum] using C.outgoing_sum v (fun _ => 1)
    simp_rw [he, ← Complex.ofReal_sum, ← Finset.mul_sum, h, mul_one, Complex.ofReal_natCast]
  rw [sub_smul, one_smul]
  congr 1
  ext i j : 1
  rw [mul_apply, Matrix.smul_apply, one_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, smul_eq_mul, mul_one, ← hs i]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [reversal_mul]
    by_cases hi : i = e.val.1 <;>
      simp [sourceIncidence, targetIncidence, reverseEdge, hi, eq_comm]
  · rw [ite_eq_right h, smul_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [reversal_mul]
    by_cases hi : i = e.val.1
    · have hj : e.val.1 ≠ j := hi ▸ h
      simp [targetIncidence, reverseEdge, hj]
    · simp [sourceIncidence, hi]

open Filter Topology in
/-- Small-gap limit of the exact multiplier in `regularGap`. -/
theorem regularGapRatio_limit {d : ℝ} (hd : 2 < d) :
    Tendsto (fun z : ℝ => d * z / ((d - 1) * z - 1)) (𝓝 1) (𝓝 (d / (d - 2))) := by
  have h : ContinuousAt (fun z : ℝ => d * z / ((d - 1) * z - 1)) 1 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by dsimp; linarith)
  simpa only [ContinuousAt, mul_one, show d - 1 - 1 = d - 2 by ring] using h

private theorem real_adj {a : ℂ}
    (ha : (a • (1 : Matrix α α ℂ) - C.sourceIncidence * C.targetIncidence).det = 0) :
    ∃ r : ℝ, a = r := by
  let A := C.sourceIncidence * C.targetIncidence
  have hs : Aᴴ = A := by
    ext i j : 1
    let r := Equiv.mk C.reverseEdge C.reverseEdge C.reverseEdge_reverseEdge C.reverseEdge_reverseEdge
    rw [conjTranspose_apply, show A = C.sourceIncidence * C.targetIncidence from rfl,
      mul_apply, mul_apply, ← Equiv.sum_comp r]
    simp only [star_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [sourceIncidence, targetIncidence, r, reverseEdge, eq_comm, mul_comm]
    split_ifs <;> simp
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr ha
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  have hh : star v ⬝ᵥ A *ᵥ v = star (A *ᵥ v) ⬝ᵥ v := by
    rw [star_mulVec, hs, dotProduct_mulVec]
  change a • v = A *ᵥ v at he
  rw [← he, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hh
  apply Complex.conj_eq_iff_real.mp
  exact mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.mp hv) hh.symm

private theorem pole_iff {q : ℝ}
    (hl : ∀ i, C.flow i i = 0)
    (hd : C.sourceIncidence * (C.reversal * C.targetIncidence) - 1 =
      (q : ℂ) • (1 : Matrix α α ℂ))
    {u a : ℂ} (hu : 1 - u ^ 2 ≠ 0) (he : q * u ^ 2 + 1 = a * u) :
    (1 - u • (of fun e f => (C.hashimoto e f : ℂ))).det = 0 ↔
      (a • (1 : Matrix α α ℂ) - C.sourceIncidence * C.targetIncidence).det = 0 := by
  have hn : u ≠ 0 := by intro h; simp [h] at he
  have hf := C.iharaBass hl u
  have hm : 1 - u • (C.sourceIncidence * C.targetIncidence) +
      u ^ 2 • ((q : ℂ) • (1 : Matrix α α ℂ)) =
      u • (a • (1 : Matrix α α ℂ) - C.sourceIncidence * C.targetIncidence) := by
    rw [smul_sub, smul_smul, smul_smul, mul_comm u a, ← he, add_smul, one_smul,
      mul_comm (u ^ 2)]
    abel
  rw [hd, hm, det_smul] at hf
  have ht := congrArg (fun z : ℂ => z = 0) hf
  simpa [mul_eq_zero, hu, hn] using ht

/-- On loopless support of degree q + 1, the Ramanujan bound on all
nontrivial adjacency eigenvalues is equivalent to the graph Riemann
hypothesis. Exclude the two trivial adjacency values and their pole factors. -/
theorem ramanujan_iff_graphRH {q : ℝ} (hq : 0 < q)
    (hl : ∀ i, C.flow i i = 0)
    (hd : C.sourceIncidence * (C.reversal * C.targetIncidence) - 1 =
      (q : ℂ) • (1 : Matrix α α ℂ)) :
    (∀ a : ℝ, a ≠ q + 1 → a ≠ -(q + 1) →
      ((a : ℂ) • (1 : Matrix α α ℂ) - C.sourceIncidence * C.targetIncidence).det = 0 →
        |a| ≤ 2 * Real.sqrt q) ↔
    (∀ u : ℂ, q * u ^ 2 + 1 ≠ (q + 1) * u → q * u ^ 2 + 1 ≠ -(q + 1) * u →
      (1 - u • (of fun e f => (C.hashimoto e f : ℂ))).det = 0 →
        ‖u‖ = 1 / Real.sqrt q) := by
  have aux (u : ℂ) (hp : q * u ^ 2 + 1 ≠ (q + 1) * u)
      (hm : q * u ^ 2 + 1 ≠ -(q + 1) * u) : 1 - u ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with h | h
    · exact hp (by rw [h]; ring)
    · exact hm (by rw [h]; ring)
  constructor
  · intro H u hp hm hu
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    let a := ((q : ℂ) * u ^ 2 + 1) / u
    have he : q * u ^ 2 + 1 = a * u := (div_mul_cancel₀ _ hn).symm
    have ha := (C.pole_iff hl hd (aux u hp hm) he).mp hu
    obtain ⟨r, hr⟩ := C.real_adj ha
    rw [hr] at ha he
    apply (criticalCircle_iff hq he).mpr
    apply H r _ _ ha
    · intro h
      apply hp
      rw [he, h]
      push_cast
      rfl
    · intro h
      apply hm
      rw [he, h]
      push_cast
      rfl
  · intro H a hp hm ha
    by_contra! bad
    have hd' : 0 ≤ a ^ 2 - 4 * q := by
      nlinarith [Real.sq_sqrt hq.le, Real.sqrt_pos_of_pos hq, sq_abs a]
    let x := (a + Real.sqrt (a ^ 2 - 4 * q)) / (2 * q)
    have hx : q * x ^ 2 + 1 = a * x := by
      unfold x
      field_simp
      rw [mul_comm q 4]
      nlinarith [Real.sq_sqrt hd']
    have he : (q : ℂ) * (x : ℂ) ^ 2 + 1 = a * (x : ℂ) := by exact_mod_cast hx
    have hn : (x : ℂ) ≠ 0 := by intro h; rw [h] at he; simp at he
    have hp' : (q : ℂ) * (x : ℂ) ^ 2 + 1 ≠ (q + 1) * (x : ℂ) := by
      rw [he]
      exact fun h => hp (by exact_mod_cast mul_right_cancel₀ hn h)
    have hm' : (q : ℂ) * (x : ℂ) ^ 2 + 1 ≠ -(q + 1) * (x : ℂ) := by
      rw [he]
      exact fun h => hm (by exact_mod_cast mul_right_cancel₀ hn h)
    exact bad.not_ge ((criticalCircle_iff hq he).mp
      (H x hp' hm' ((C.pole_iff hl hd (aux x hp' hm') he).mpr ha)))

end Hstar.ReversibleChain
