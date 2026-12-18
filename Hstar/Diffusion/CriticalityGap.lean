module

public import Hstar.Diffusion.KPruning
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A strict Rényi criticality gap for the sum-product quotient

Even at raw criticality, erasing unused K arguments gives a strict
supersolution at exponent one. Continuity lets us lower the exponent.
-/

@[expose] public section

open Real Filter Topology

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

private theorem strict_prune_bound (h : 4 * G.app * G.leafWeight ≤ 1) :
    ∃ v c : ℝ, G.leafPower 1 < v ∧ 0 < c ∧
      c < G.app ^ (1 : ℝ) * v ∧ c * (G.app ^ (1 : ℝ) * v) < G.rowSaving 1 v ∧
      G.leafPower 1 + G.app ^ (1 : ℝ) * v * v < v + c * (v - G.leafPower 1) := by
  let d := G.app * G.k * G.leafWeight / 2
  have ha := G.app_pos
  have hk := G.k_pos
  have hl := G.leafWeight_pos
  have hd : 0 < d := by unfold d; positivity
  have e : G.leafPower 1 = G.leafWeight := by simp [leafPower, leafWeight]
  have hk' : G.app * G.k < 1 := by
    have hkL : G.k < G.leafWeight := by unfold leafWeight; linarith [G.s_pos, G.j_pos]
    linarith [mul_lt_mul_of_pos_left hkL ha]
  have hd' : d < G.leafWeight := by
    unfold d
    linarith [mul_lt_mul_of_pos_right hk' hl]
  have hv : G.app * (2 * G.leafWeight + d) < 1 := by
    linarith [mul_lt_mul_of_pos_left hd' ha, mul_pos ha hl]
  have hc : 0 < G.app ^ 2 * G.k * d := by positivity
  refine ⟨2 * G.leafWeight + d, G.app ^ 2 * G.k * d, ?_⟩
  rw [e, rpow_one, rowSaving, rpow_one, rpow_one]
  refine ⟨by linarith, hc, ?_, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_right hk' (mul_pos ha hd), mul_pos ha hl]
  · linarith only [mul_lt_mul_of_pos_left hv hc]
  · have hs := mul_le_mul_of_nonneg_right h (show 0 ≤ G.leafWeight + d by positivity)
    have ht : 0 < G.app * d ^ 2 := by positivity
    have hu := mul_pos hc hd
    unfold d at hs ht hu ⊢
    linarith only [hs, ht, hu]

theorem exists_pruneBound (h : 4 * G.app * G.leafWeight ≤ 1) :
    ∃ s v c : ℝ, s < 1 ∧ G.PruneBound s v c := by
  obtain ⟨v, c, h₁, hc, h₂, h₃, h₄⟩ := G.strict_prune_bound h
  have cp (a : ℝ) (ha : 0 < a) : ContinuousAt (fun s : ℝ => a ^ s) 1 :=
    continuousAt_const.rpow continuousAt_id (Or.inl ha.ne')
  have ca := cp G.app G.app_pos
  have ck := cp G.k G.k_pos
  have cl : ContinuousAt G.leafPower 1 :=
    ((cp G.s G.s_pos).add ck).add (cp G.j G.j_pos)
  have cv : ContinuousAt (fun _ : ℝ => v) 1 := continuousAt_const
  have cc : ContinuousAt (fun _ : ℝ => c) 1 := continuousAt_const
  have cd : ContinuousAt (fun s => G.rowSaving s v) 1 :=
    ((((ca.pow 2).mul ck).mul cv).sub continuousAt_const)
  have H : ∀ᶠ s in 𝓝 (1 : ℝ), G.PruneBound s v c := by
    filter_upwards [cl.eventually_lt cv h₁, cc.eventually_lt (ca.mul cv) h₂,
      (cc.mul (ca.mul cv)).eventually_lt cd h₃,
      (cl.add ((ca.mul cv).mul cv)).eventually_lt (cv.add (cc.mul (cv.sub cl))) h₄]
      with s hbase hslope hsave hstep
    exact ⟨hbase.le, hc.le, hslope.le, hsave.le, hstep.le⟩
  obtain ⟨s, hs, hb⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Iio 1).and (H.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, v, c, hs, hb⟩

/-- A convergent semantic power sum strictly below exponent one. -/
theorem sCrit_lt_one (h : 4 * G.app * G.leafWeight ≤ 1) : G.sCrit < 1 := by
  obtain ⟨s, v, c, hs, hb⟩ := G.exists_pruneBound h
  exact (G.sCrit_le h (summable_pushforward_of_pruneBound h hs.le hb)).trans_lt hs

/-- Semantic Shannon entropy is finite even at the raw critical point. -/
theorem summable_entropy (h : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun c => G.fiberPrior c.val * G.surprisal c) :=
  G.summable_entropy_of_sCrit_lt_one h (G.sCrit_lt_one h)

/-- An explicit certificate for the uniform critical grammar. -/
theorem uniform_critical_sCrit_le :
    (uniformSizeGrammar (log 12)).sCrit ≤ 49963 / 50000 := by
  have h := uniformSizeGrammar_critical_of_ge_log_twelve (le_refl (log 12))
  apply sCrit_le _ h
  apply summable_pushforward_of_pruneBound h (by norm_num) (v := 523 / 1000) (c := 366 / 100000)
  have hl : log 12 < 5 / 2 := by
    rw [show (12 : ℝ) = 2 * 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9, log_three_lt_d9]
  let x := exp (-log 12) ^ ((49963 : ℝ) / 50000)
  have hx : 1 / 12 ≤ x ∧ x ≤ 1 / 12 * (1 / (1 - 37 / 20000)) := by
    have he : x = 1 / 12 * exp (log 12 * (37 / 50000)) := by
      unfold x
      rw [rpow_def_of_pos (exp_pos _), log_exp,
        show -log 12 * (49963 / 50000) = -log 12 + log 12 * (37 / 50000) by ring,
        exp_add, exp_neg, exp_log (by norm_num), one_div]
    rw [he]
    constructor
    · exact le_mul_of_one_le_right (by norm_num)
        (one_le_exp (by have := log_pos (by norm_num : (1 : ℝ) < 12); positivity))
    · exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith :
        log 12 * (37 / 50000) ≤ 37 / 20000)).trans
        (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))) (by norm_num)
  have ht : exp (-log 12) = 1 / 12 := by rw [exp_neg, exp_log (by norm_num), one_div]
  have he : (uniformSizeGrammar (log 12)).leafPower (49963 / 50000) = x + x + x := rfl
  have hd : (uniformSizeGrammar (log 12)).rowSaving (49963 / 50000) (523 / 1000) =
      x * (523 / 1000) - 1 / 24 := by
    rw [rowSaving, uniformSizeGrammar_leafWeight]
    change (1 ^ ((49963 : ℝ) / 50000)) ^ 2 * x * _ - 1 ^ 2 * exp (-log 12) * _ = _
    rw [ht, one_rpow]
    ring
  have ha : (uniformSizeGrammar (log 12)).app ^ ((49963 : ℝ) / 50000) = 1 := one_rpow _
  constructor <;> (try simp only [he, hd, ha]) <;> linarith only [hx.1, hx.2]

end Hstar.Diffusion.GrammarWeights
