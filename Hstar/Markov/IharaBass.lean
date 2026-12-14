module

public import Hstar.Markov.NonBacktracking
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ihara–Bass determinant on the loopless positive support

The two incidence products count adjacent vertices and outgoing edges respectively.
-/

@[expose] public noncomputable section

namespace Hstar.ReversibleChain

open Matrix

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

open scoped Classical in
def sourceIncidence : Matrix α C.PositiveEdge ℂ :=
  of fun v e => if v = e.val.1 then 1 else 0

open scoped Classical in
def targetIncidence : Matrix C.PositiveEdge α ℂ :=
  of fun e v => if e.val.2 = v then 1 else 0

open scoped Classical in
def reversal : Matrix C.PositiveEdge C.PositiveEdge ℂ :=
  of fun e f => if C.reverseEdge e = f then 1 else 0

theorem reversal_mul {β : Type*} (X : Matrix C.PositiveEdge β ℂ) (e f) :
    (C.reversal * X) e f = X (C.reverseEdge e) f := by
  simp [mul_apply, reversal]

theorem hashimoto_factor :
    (of fun e f => (C.hashimoto e f : ℂ)) =
      C.targetIncidence * C.sourceIncidence - C.reversal := by
  classical
  ext e f : 1
  have h : C.reverseEdge e = f ↔ e.val.2 = f.val.1 ∧ e.val.1 = f.val.2 := by
    rw [Subtype.ext_iff, Prod.ext_iff]
    rfl
  simp only [hashimoto, of_apply, Matrix.sub_apply, mul_apply, targetIncidence, sourceIncidence,
    reversal, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h]
  by_cases ha : e.val.2 = f.val.1 <;> by_cases hb : e.val.1 = f.val.2 <;> simp [ha, hb]

/-- Pick one representative per reversal pair using a finite enumeration. -/
abbrev forward (e : C.PositiveEdge) : Prop :=
  Fintype.equivFin _ e < Fintype.equivFin _ (C.reverseEdge e)

private theorem weighted_reversal_det [DecidableEq α] (hl : ∀ v, C.flow v v = 0)
    (w : C.PositiveEdge → ℂ) :
    (1 + diagonal w * C.reversal).det =
      ∏ e : {e // C.forward e}, (1 - w (C.reverseEdge e) * w e) ∧
    Fintype.card C.PositiveEdge / 2 = Fintype.card {e // C.forward e} := by
  classical
  let E := {e // C.forward e}
  have hr (e : C.PositiveEdge) : C.forward (C.reverseEdge e) ↔ ¬C.forward e := by
    have hn : e ≠ C.reverseEdge e := by
      intro he
      have eq : e.val.1 = e.val.2 := congrArg C.edgeSource he
      have hp := e.property
      rw [eq, hl] at hp
      exact lt_irrefl _ hp
    unfold forward
    rw [reverseEdge_reverseEdge, not_lt, le_iff_lt_or_eq]
    simp [Ne.symm hn]
  let r : E ≃ {e // ¬C.forward e} :=
    ⟨fun e => ⟨C.reverseEdge e, fun h => (hr _).mp h e.property⟩,
      fun e => ⟨C.reverseEdge e, (hr _).mpr e.property⟩,
      fun e => Subtype.ext (C.reverseEdge_reverseEdge e),
      fun e => Subtype.ext (C.reverseEdge_reverseEdge e)⟩
  let p : E ⊕ E ≃ C.PositiveEdge :=
    (Equiv.sumCongr (Equiv.refl E) r).trans (Equiv.sumCompl C.forward)
  have hc : Fintype.card C.PositiveEdge / 2 = Fintype.card E := by
    have h := Fintype.card_congr p
    rw [Fintype.card_sum] at h
    omega
  have hn (e f : E) : C.reverseEdge e ≠ f.val := fun h =>
    (hr _).mp (h.symm ▸ f.property) e.property
  have hb : (1 + diagonal w * C.reversal).submatrix p p =
      fromBlocks (1 : Matrix E E ℂ) (diagonal fun e => w e)
        (diagonal fun e => w (C.reverseEdge e)) 1 := by
    have hi : Function.Injective C.reverseEdge := Function.LeftInverse.injective
      (show Function.LeftInverse C.reverseEdge C.reverseEdge from C.reverseEdge_reverseEdge)
    ext i j : 1
    cases i <;> cases j <;>
      simp [submatrix_apply, p, r, Equiv.sumCompl, reversal, Matrix.one_apply,
        diagonal_mul, diagonal_apply,
        hi.eq_iff, hn, Ne.symm (hn _ _), Subtype.val_inj]
  refine ⟨?_, hc⟩
  rw [← det_submatrix_equiv_self p, hb, det_fromBlocks_one₁₁, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_sub, det_diagonal]

private theorem reversal_det [DecidableEq α] (hl : ∀ v, C.flow v v = 0) (u : ℂ) :
    (1 + u • C.reversal).det = (1 - u ^ 2) ^ (Fintype.card C.PositiveEdge / 2) := by
  obtain ⟨he, hc⟩ := C.weighted_reversal_det hl (fun _ => u)
  have hd : diagonal (fun _ : C.PositiveEdge => u) * C.reversal = u • C.reversal := by
    ext i j : 1
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← hd, he, Finset.prod_const, Finset.card_univ, hc, sq]

/-- Eliminate a reversal pair with oriented edge weights w. -/
def weightedTarget (w : C.PositiveEdge → ℂ) : Matrix C.PositiveEdge α ℂ :=
  of fun e i => (w e * C.targetIncidence e i -
    w e * w (C.reverseEdge e) * C.targetIncidence (C.reverseEdge e) i) /
    (1 - w e * w (C.reverseEdge e))

/-- Weighted Ihara–Bass for row weights on the Hashimoto matrix. The weights
can include the complex parameter. No transition may immediately reverse. -/
theorem weightedIharaBass [DecidableEq α] (hl : ∀ v, C.flow v v = 0)
    (w : C.PositiveEdge → ℂ) (hn : ∀ e, 1 - w e * w (C.reverseEdge e) ≠ 0) :
    (1 - diagonal w * (of fun e f => (C.hashimoto e f : ℂ))).det =
      (∏ e : {e // C.forward e}, (1 - w (C.reverseEdge e) * w e)) *
      (1 - C.sourceIncidence * C.weightedTarget w).det := by
  have hx : (1 + diagonal w * C.reversal) * C.weightedTarget w =
      diagonal w * C.targetIncidence := by
    ext e i : 1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply, diagonal_mul,
      C.reversal_mul, diagonal_mul, weightedTarget, of_apply, of_apply, reverseEdge_reverseEdge,
      mul_comm (w (C.reverseEdge e)) (w e)]
    have h := hn e
    field_simp
    ring
  have hf : 1 - diagonal w * (C.targetIncidence * C.sourceIncidence - C.reversal) =
      (1 + diagonal w * C.reversal) * (1 - C.weightedTarget w * C.sourceIncidence) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ (C.weightedTarget w),
      hx, Matrix.mul_assoc]
    abel
  rw [hashimoto_factor, hf, det_mul, (C.weighted_reversal_det hl w).1, det_one_sub_mul_comm]

/-- Ihara–Bass with denominators cleared. The adjacency matrix is the source
times target incidence product. Inserting reversal gives the degree matrix. -/
theorem iharaBass [DecidableEq α] (hl : ∀ v, C.flow v v = 0) (u : ℂ) :
    (1 - u ^ 2) ^ Fintype.card α *
      (1 - u • (of fun e f => (C.hashimoto e f : ℂ))).det =
    (1 - u ^ 2) ^ (Fintype.card C.PositiveEdge / 2) *
      (1 - u • (C.sourceIncidence * C.targetIncidence) +
        u ^ 2 • (C.sourceIncidence * (C.reversal * C.targetIncidence) - 1)).det := by
  let S := C.sourceIncidence
  let T := C.targetIncidence
  let R := C.reversal
  let c := 1 - u ^ 2
  by_cases h : c = 0
  · obtain ⟨v⟩ : Nonempty α := by
      by_contra! he
      have := C.mass_sum
      simp at this
    obtain ⟨e, -⟩ := C.edgeSource_surjective v
    have hn : e ≠ C.reverseEdge e := by
      intro he
      have eq : e.val.1 = e.val.2 := congrArg C.edgeSource he
      have hp := e.property
      rw [eq, hl] at hp
      exact lt_irrefl _ hp
    have hc := Fintype.one_lt_card_iff.mpr ⟨e, _, hn⟩
    have hv : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
    unfold c at h
    rw [h, zero_pow hv.ne', zero_pow (show Fintype.card C.PositiveEdge / 2 ≠ 0 by omega),
      zero_mul, zero_mul]
  let X := (u / c) • (T - u • (R * T))
  have hr : R * (R * T) = T := by
    ext e v : 1
    simp [R, reversal_mul]
  have hx : (1 + u • R) * X = u • T := by
    have he : (1 + u • R) * (T - u • (R * T)) = c • T := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.mul_smul, hr, smul_sub, smul_smul]
      unfold c
      rw [sub_smul, one_smul, sq]
      abel
    unfold X
    rw [Matrix.mul_smul, he, smul_smul, div_mul_cancel₀ _ h]
  have hf : 1 - u • (T * S - R) = (1 + u • R) * (1 - X * S) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hx, Matrix.smul_mul, smul_sub]
    abel
  have hg : 1 - u • (S * T) + u ^ 2 • (S * (R * T) - 1) = c • (1 - S * X) := by
    unfold X
    rw [smul_sub c, Matrix.mul_smul, smul_smul, mul_div_cancel₀ _ h, Matrix.mul_sub,
      Matrix.mul_smul, smul_sub, smul_sub, smul_smul]
    unfold c
    rw [sub_smul, one_smul, sq]
    abel
  rw [hashimoto_factor, hf, det_mul, C.reversal_det hl, det_one_sub_mul_comm, hg, det_smul]
  exact mul_left_comm _ _ _

/-- If there is no bounce, the step equals ordinary resampling conditioned
on avoiding the reversal. The row sum forces every pointwise bound to bind. -/
theorem step_of_no_bounce (e : C.PositiveEdge)
    (hp : C.kernel e.val.2 e.val.1 < 1)
    (hb : C.nonBacktrackingKernel.step e (C.reverseEdge e) = 0)
    (j : C.PositiveEdge) :
    C.nonBacktrackingKernel.step e j =
      C.hashimoto e j * C.kernel j.val.1 j.val.2 / (1 - C.kernel e.val.2 e.val.1) := by
  classical
  have hle (k : C.PositiveEdge) : C.nonBacktrackingKernel.step e k ≤
      C.hashimoto e k * C.kernel k.val.1 k.val.2 / (1 - C.kernel e.val.2 e.val.1) := by
    by_cases h : e.val.2 = k.val.1
    · by_cases hn : e.val.1 = k.val.2
      · have he : k = C.reverseEdge e := Subtype.ext (Prod.ext h.symm hn.symm)
        rw [he, hb]
        simp [hashimoto, reverseEdge]
      rw [C.nonBacktrackingKernel_step_of_ne h hn, hashimoto, ite_eq_left ⟨h, hn⟩, one_mul, ← h]
      exact div_le_div_of_nonneg_left (C.kernel_nonneg _ _) (sub_pos.mpr hp)
        (sub_le_sub_left (min_le_left _ _) _)
    · rw [C.nonBacktrackingKernel_step_of_not_conn h]
      simp [hashimoto, h]
  have he (k : C.PositiveEdge) : C.hashimoto e k * C.kernel k.val.1 k.val.2 =
      C.outgoing e.val.2 k - if C.reverseEdge e = k then C.kernel e.val.2 e.val.1 else 0 := by
    have hh : C.reverseEdge e = k ↔ e.val.2 = k.val.1 ∧ e.val.1 = k.val.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff]
      rfl
    by_cases h : e.val.2 = k.val.1 <;> by_cases hn : e.val.1 = k.val.2 <;>
      simp [hashimoto, outgoing, hh, h, hn]
  have hs : ∑ k, C.outgoing e.val.2 k = 1 := by
    simpa [C.kernel_sum] using C.outgoing_sum e.val.2 (fun _ => 1)
  refine (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp ?_ j (Finset.mem_univ _)
  rw [C.nonBacktrackingKernel.row_sum, ← Finset.sum_div]
  simp only [he, Finset.sum_sub_distrib, hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    div_self (sub_pos.mpr hp).ne']

/-- Weights after moving the outgoing probability factor around the determinant. -/
def edgeWeight (u : ℂ) (e : C.PositiveEdge) : ℂ :=
  C.kernel e.val.1 e.val.2 * (u / (1 - (C.kernel e.val.2 e.val.1 : ℂ)))

theorem noBounce_det [DecidableEq α] (hl : ∀ v, C.flow v v = 0)
    (hp : ∀ e : C.PositiveEdge, C.kernel e.val.2 e.val.1 < 1)
    (hb : ∀ e, C.nonBacktrackingKernel.step e (C.reverseEdge e) = 0)
    (u : ℂ) (hn : ∀ e, 1 - C.edgeWeight u e * C.edgeWeight u (C.reverseEdge e) ≠ 0) :
    (1 - u • (of fun e f => (C.nonBacktrackingKernel.step e f : ℂ))).det =
      (∏ e : {e // C.forward e}, (1 - C.edgeWeight u (C.reverseEdge e) * C.edgeWeight u e)) *
      (1 - C.sourceIncidence * C.weightedTarget (C.edgeWeight u)).det := by
  let A := diagonal (fun e : C.PositiveEdge => u / (1 - (C.kernel e.val.2 e.val.1 : ℂ)))
  let D := diagonal (fun e : C.PositiveEdge => (C.kernel e.val.1 e.val.2 : ℂ))
  let B := of fun e f => (C.hashimoto e f : ℂ)
  have he : u • (of fun e f => (C.nonBacktrackingKernel.step e f : ℂ)) = A * B * D := by
    ext i j : 1
    unfold A B D
    rw [Matrix.smul_apply, smul_eq_mul, of_apply, mul_diagonal, diagonal_mul, of_apply,
      C.step_of_no_bounce i (hp i) (hb i)]
    push_cast
    ring
  have hd : D * A = diagonal (C.edgeWeight u) := diagonal_mul_diagonal _ _
  rw [he, det_one_sub_mul_comm, ← Matrix.mul_assoc, hd]
  exact C.weightedIharaBass hl _ hn

end Hstar.ReversibleChain
