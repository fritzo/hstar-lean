module

public import Hstar.Diffusion.PushforwardZeta
import Hstar.Diffusion.Description

/-!
# Removing unused arguments

Prune syntactically visible K redexes. The score is the weight of the resulting
representative. In a row headed by K x, the right argument contributes its
ordinary mass, with no negative power of its score.
-/

@[expose] public section

namespace Hstar.Term

/-- Drop the unused argument before descending. -/
def pruneK : Term → Term
  | .app (.app .k x) _ => pruneK x
  | .app f x => .app (pruneK f) (pruneK x)
  | t => t

theorem pruneK_denote (t : Term) :
    (Algebra.denote t.pruneK : Observation.Behavior) = Algebra.denote t := by
  induction t using pruneK.induct with
  | case1 x y ih => exact ih.trans (kWrap_denote x y).symm
  | case2 f x h ihf ihx =>
    rw [pruneK]
    · exact congrArg₂ CombinatoryAlgebra.app ihf ihx
    · exact h
  | case3 t _ h => cases t <;> first | rfl | exact (h _ _ rfl).elim

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

open Real

noncomputable section

variable (G : GrammarWeights) (s : ℝ)

/-- Integrand of the negative score moment. -/
def pruneMoment (t : Term) := G.weight t.pruneK ^ (s - 1) * G.weight t

theorem pruneMoment_pos (t : Term) : 0 < G.pruneMoment s t :=
  mul_pos (rpow_pos_of_pos (G.weight_pos _) _) (G.weight_pos _)

def pruneSum (n : ℕ) := ∑ t ∈ Term.depthTerms n, G.pruneMoment s t

def leafPower := G.s ^ s + G.k ^ s + G.j ^ s

theorem pruneSum_zero : G.pruneSum s 0 = G.leafPower s := by
  simp [pruneSum, Term.depthTerms, pruneMoment, Term.pruneK, weight, leafPower,
    ← Real.rpow_add_one G.s_pos.ne', ← Real.rpow_add_one G.k_pos.ne',
    ← Real.rpow_add_one G.j_pos.ne', add_assoc]

theorem leafPower_pos : 0 < G.leafPower s :=
  add_pos (add_pos (rpow_pos_of_pos G.s_pos _) (rpow_pos_of_pos G.k_pos _))
    (rpow_pos_of_pos G.j_pos _)

theorem leafPower_le_pruneSum (n : ℕ) : G.leafPower s ≤ G.pruneSum s n := by
  rw [← G.pruneSum_zero s]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => (G.pruneMoment_pos s t).le)
  exact fun _ ht => Term.mem_depthTerms.mpr ((Term.mem_depthTerms.mp ht).trans (Nat.zero_le n))

private theorem moment_app (f x : Term) (hf : ∀ u, f ≠ .app .k u) :
    G.pruneMoment s (.app f x) = G.app ^ s * (G.pruneMoment s f * G.pruneMoment s x) := by
  have e : (Term.app f x).pruneK = .app f.pruneK x.pruneK := by
    rw [Term.pruneK]
    exact hf
  unfold pruneMoment
  rw [e, weight, weight, mul_rpow G.app_pos.le
    (mul_nonneg (G.weight_pos _).le (G.weight_pos _).le),
    mul_rpow (G.weight_pos _).le (G.weight_pos _).le]
  conv_rhs => lhs; rw [← sub_add_cancel s 1, rpow_add_one G.app_pos.ne']
  ring

private theorem moment_k (x : Term) :
    G.pruneMoment s (.app .k x) = G.app ^ s * (G.k ^ s * G.pruneMoment s x) := by
  rw [G.moment_app s _ _ (by simp)]
  have e : G.pruneMoment s .k = G.k ^ s := by
    simp [pruneMoment, Term.pruneK, weight, ← rpow_add_one G.k_pos.ne']
  rw [e]

private theorem moment_wrap (x y : Term) :
    G.pruneMoment s (.app (.app .k x) y) =
      G.app ^ 2 * G.k * G.pruneMoment s x * G.weight y := by
  unfold pruneMoment
  rw [Term.pruneK, weight, weight, weight]
  ring

/-- Reduction in the row bound per unit of moment of the retained argument. -/
def rowSaving (v : ℝ) :=
  (G.app ^ s) ^ 2 * G.k ^ s * v - G.app ^ 2 * G.k * (2 * G.leafWeight)

private def slack (v : ℝ) (n : ℕ) (f : Term) :=
  G.app ^ s * G.pruneMoment s f * v -
    ∑ y ∈ Term.depthTerms n, G.pruneMoment s (.app f y)

variable {G s} {v : ℝ}

private theorem slack_k (h : 4 * G.app * G.leafWeight ≤ 1) (n : ℕ) (x : Term) :
    G.rowSaving s v * G.pruneMoment s x ≤ G.slack s v n (.app .k x) := by
  unfold slack rowSaving
  simp_rw [G.moment_wrap, ← Finset.mul_sum, G.moment_k]
  rw [← depthPartition]
  have hp := G.app_pos
  have hk := G.k_pos
  have hx := G.pruneMoment_pos s x
  nlinarith only [mul_le_mul_of_nonneg_left (G.depthPartition_le h n)
    (show 0 ≤ G.app ^ 2 * G.k * G.pruneMoment s x by positivity)]

private theorem slack_nonneg (h : 4 * G.app * G.leafWeight ≤ 1)
    (hd : 0 ≤ G.rowSaving s v) {n : ℕ} (hv : G.pruneSum s n ≤ v) (f : Term) :
    0 ≤ G.slack s v n f := by
  by_cases hf : ∃ x, f = .app .k x
  · obtain ⟨x, rfl⟩ := hf
    exact (mul_nonneg hd (G.pruneMoment_pos s x).le).trans (slack_k h n x)
  push Not at hf
  unfold slack
  simp_rw [G.moment_app s f _ hf, ← Finset.mul_sum, ← mul_assoc]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (rpow_pos_of_pos G.app_pos _).le (G.pruneMoment_pos s f).le))

private theorem sum_slack (G : GrammarWeights) (s v : ℝ) (n : ℕ) :
    (∑ f ∈ Term.depthTerms n, G.slack s v n f) =
      G.app ^ s * G.pruneSum s n * v - (G.pruneSum s (n + 1) - G.leafPower s) := by
  unfold slack pruneSum
  rw [Term.sum_depthTerms_succ, ← G.pruneSum_zero s]
  unfold pruneSum
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, add_sub_cancel_left]

/-- The slope c credits a fraction of the nonleaf moment to erased rows. -/
structure PruneBound (G : GrammarWeights) (s v c : ℝ) : Prop where
  base : G.leafPower s ≤ v
  nonneg : 0 ≤ c
  slope : c ≤ G.app ^ s * v
  saving : c * (G.app ^ s * v) ≤ G.rowSaving s v
  step : G.leafPower s + G.app ^ s * v * v ≤ v + c * (v - G.leafPower s)

variable {c : ℝ}

private theorem pruneSum_step (h : 4 * G.app * G.leafWeight ≤ 1)
    (b : G.PruneBound s v c) (n : ℕ) :
    G.pruneSum s n ≤ v ∧ G.pruneSum s (n + 1) - G.leafPower s ≤
      (G.app ^ s * v - c) * G.pruneSum s n + c * G.leafPower s := by
  have hd := (mul_nonneg b.nonneg (b.nonneg.trans b.slope)).trans b.saving
  induction n with
  | zero =>
    have hv : G.pruneSum s 0 ≤ v := by rw [G.pruneSum_zero]; exact b.base
    refine ⟨hv, ?_⟩
    have H := Finset.sum_nonneg (s := Term.depthTerms 0) (fun f _ => slack_nonneg h hd hv f)
    rw [G.sum_slack, G.pruneSum_zero] at H
    rw [G.pruneSum_zero]
    linarith only [H]
  | succ n ih =>
      have hv : G.pruneSum s (n + 1) ≤ v := by
        linarith only [ih.2, b.step, mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr b.slope)]
      refine ⟨hv, ?_⟩
      have hn := slack_nonneg h hd hv
      have H : G.rowSaving s v * G.pruneSum s n ≤
          ∑ f ∈ Term.depthTerms (n + 1), G.slack s v (n + 1) f := by
        rw [pruneSum, Finset.mul_sum]
        let e : Term ↪ Term := ⟨Term.app .k, fun _ _ he => (Term.app.inj he).2⟩
        refine le_trans (b := ∑ f ∈ (Term.depthTerms n).map e, G.slack s v (n + 1) f) ?_ ?_
        · rw [Finset.sum_map]
          exact Finset.sum_le_sum fun x _ => slack_k h _ x
        · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => hn f)
          intro f hf
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hf
          apply Term.mem_depthTerms.mpr
          change (Term.app .k x).depth ≤ _
          simp only [Term.depth]
          have := Term.mem_depthTerms.mp hx
          omega
      rw [G.sum_slack] at H
      have hl := G.leafPower_le_pruneSum s n
      have hu : G.pruneSum s (n + 1) - G.leafPower s ≤ G.app ^ s * v * G.pruneSum s n := by
        linarith only [ih.2, mul_le_mul_of_nonneg_left hl b.nonneg]
      linarith only [H, mul_le_mul_of_nonneg_left hu b.nonneg,
        mul_le_mul_of_nonneg_right b.saving ((G.leafPower_pos s).le.trans hl)]

theorem pruneSum_le (h : 4 * G.app * G.leafWeight ≤ 1)
    (b : G.PruneBound s v c) (n : ℕ) : G.pruneSum s n ≤ v :=
  (pruneSum_step h b n).1

theorem summable_pushforward_of_pruneBound (h : 4 * G.app * G.leafWeight ≤ 1)
    (hs : s ≤ 1) (b : G.PruneBound s v c) : Summable (G.pushforwardZetaTerm s) := by
  apply G.summable_pushforward_of_description h hs (fun t => G.weight t.pruneK)
    (fun t => G.weight_pos _)
  · intro t
    simpa only [Term.pruneK_denote] using G.weight_le_fiberWeight h t.pruneK
  · change Summable (G.pruneMoment s)
    apply summable_of_sum_le (fun t => (G.pruneMoment_pos s t).le) (c := v)
    intro u
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun t _ _ => (G.pruneMoment_pos s t).le)).trans (pruneSum_le h b (u.sup Term.depth))
    exact fun t ht => Term.mem_depthTerms.mpr (Finset.le_sup ht)

end
end Hstar.Diffusion.GrammarWeights
