module

public import Hstar.Markov.NonBacktracking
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

private def forward (e : C.PositiveEdge) : Prop :=
  Fintype.equivFin _ e < Fintype.equivFin _ (C.reverseEdge e)

private theorem reversal_det [DecidableEq α] (hl : ∀ v, C.flow v v = 0) (u : ℂ) :
    (1 + u • C.reversal).det = (1 - u ^ 2) ^ (Fintype.card C.PositiveEdge / 2) := by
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
    rw [← Fintype.card_congr p, Fintype.card_sum]
    omega
  have hn (e f : E) : C.reverseEdge e ≠ f.val := fun h =>
    (hr _).mp (h.symm ▸ f.property) e.property
  have hb : (1 + u • C.reversal).submatrix p p =
      fromBlocks (1 : Matrix E E ℂ) (u • 1) (u • 1) 1 := by
    have hi : Function.Injective C.reverseEdge := Function.LeftInverse.injective
      (show Function.LeftInverse C.reverseEdge C.reverseEdge from C.reverseEdge_reverseEdge)
    ext i j : 1
    cases i <;> cases j <;>
      simp [submatrix_apply, p, r, Equiv.sumCompl, reversal, Matrix.one_apply,
        hi.eq_iff, hn, Ne.symm (hn _ _), Subtype.val_inj]
  rw [← det_submatrix_equiv_self p, hb, det_fromBlocks_one₁₁, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, ← sq, show (1 : Matrix E E ℂ) - u ^ 2 • 1 = (1 - u ^ 2) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one, hc]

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

end Hstar.ReversibleChain
