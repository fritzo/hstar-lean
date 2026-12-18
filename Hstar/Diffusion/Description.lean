module

public import Hstar.Diffusion.PushforwardZeta

/-!
# Bounding semantic power sums with descriptions

A sound description supplies a lower bound on the mass of the behavior it
describes. Its negative moments under the original grammar then control the
Rényi power sums, even when the description is ambiguous.
-/

@[expose] public section

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

/-- The score may use any positive lower bound on the mass of the whole fiber. -/
theorem summable_pushforward_of_description (h : 4 * G.app * G.leafWeight ≤ 1)
    {s : ℝ} (hs : s ≤ 1) (score : Term → ℝ) (hp : ∀ t, 0 < score t)
    (hle : ∀ t, score t ≤ G.fiberWeight (Algebra.denote t))
    (hm : Summable fun t => score t ^ (s - 1) * G.weight t) :
    Summable (G.pushforwardZetaTerm s) := by
  classical
  rw [G.summable_pushforward_iff h]
  apply summable_of_sum_le (fun c : RepresentedBehavior => Real.rpow_nonneg (G.fiberWeight_nonneg c.val) s)
    (c := ∑' t, score t ^ (s - 1) * G.weight t)
  intro u
  let f (c : RepresentedBehavior) (t : Term) :=
    G.fiberWeight c.val ^ (s - 1) * G.fiberTermWeight c.val t
  have hf (c) : Summable (f c) := (G.summable_fiberTermWeight h _).mul_left _
  have he (c : RepresentedBehavior) : G.fiberWeight c.val ^ s = ∑' t, f c t := by
    unfold f
    rw [tsum_mul_left, ← fiberWeight, ← Real.rpow_add_one (G.fiberWeight_pos h c.property).ne',
      sub_add_cancel]
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (fun c _ => hf c)]
  refine (summable_sum (s := u) (f := f) fun c _ => hf c).tsum_le_tsum (fun t => ?_) hm
  let d : RepresentedBehavior := ⟨Algebra.denote t, t, rfl⟩
  have hz (c : RepresentedBehavior) (hne : c ≠ d) : f c t = 0 := by
    have hn : (Algebra.denote t : Observation.Behavior) ≠ c.val :=
      fun e => hne (Subtype.ext e.symm)
    simp [f, fiberTermWeight, hn]
  by_cases hd : d ∈ u
  · rw [Finset.sum_eq_single_of_mem d hd (fun c _ => hz c)]
    simp only [f, d, fiberTermWeight, ite_true]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (hp t) (hle t) (sub_nonpos.mpr hs)) (G.weight_pos t).le
  · rw [Finset.sum_eq_zero fun c hc => hz c (by rintro rfl; contradiction)]
    exact mul_nonneg (Real.rpow_nonneg (hp t).le _) (G.weight_pos t).le

end Hstar.Diffusion.GrammarWeights
