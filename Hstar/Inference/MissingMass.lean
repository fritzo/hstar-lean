module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sharp truncation error and a posterior stopping rule

All masses may be unnormalized. A finite cache need not have been selected
independently of the query.
-/

@[expose] public noncomputable section

namespace Hstar.Inference

variable {I : Type*} {w v f : I → ℝ} {s : Finset I}

/-- Mass outside a finite cache. -/
def missing (w : I → ℝ) (s : Finset I) : ℝ := (∑' i, w i) - ∑ i ∈ s, w i

def fullMean (w f : I → ℝ) : ℝ := (∑' i, w i * f i) / ∑' i, w i

def cacheMean (s : Finset I) (w f : I → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / ∑ i ∈ s, w i

theorem missing_nonneg (hw : Summable w) (pw : ∀ i, 0 ≤ w i) (s : Finset I) :
    0 ≤ missing w s :=
  sub_nonneg.mpr (hw.sum_le_tsum s fun i _ => pw i)

theorem missing_mono (hw : Summable w) (hv : Summable v) (hle : ∀ i, v i ≤ w i)
    (s : Finset I) : missing v s ≤ missing w s := by
  have h := missing_nonneg (hw.sub hv) (fun i => sub_nonneg.mpr (hle i)) s
  simp only [missing, hw.tsum_sub hv, Finset.sum_sub_distrib] at h ⊢
  linarith

theorem cacheMean_mem (pw : ∀ i, 0 ≤ w i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset I) : cacheMean s w f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (pw i) (hf i).1)
    (Finset.sum_nonneg fun i _ => pw i),
    div_le_one_of_le₀ (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (pw i) (hf i).2) (Finset.sum_nonneg fun i _ => pw i)⟩

/-- A unit interval query has error at most the omitted fraction. -/
theorem truncation_error (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ s, w i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |fullMean w f - cacheMean s w f| ≤ missing w s / ∑' i, w i := by
  let v (i : I) := w i * f i
  have pv (i : I) : 0 ≤ v i := mul_nonneg (pw i) (hf i).1
  have le (i : I) : v i ≤ w i := mul_le_of_le_one_right (pw i) (hf i).2
  have hv := Summable.of_nonneg_of_le pv le hw
  have ht := hs.trans_le (hw.sum_le_tsum s fun i _ => pw i)
  have h := cacheMean_mem pw hf s
  have eq : fullMean w f - cacheMean s w f =
      (missing v s - missing w s * cacheMean s w f) / ∑' i, w i := by
    unfold fullMean cacheMean missing v
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos ht]
  have mn := missing_nonneg hw pw s
  have lo := missing_nonneg hv pv s
  have hi := missing_mono hw hv le s
  apply div_le_div_of_nonneg_right _ ht.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mul_nonneg mn h.1)).trans hi,
    (sub_le_self _ lo).trans (mul_le_of_le_one_right mn h.2)⟩

/-- The indicator of omitted points attains the bound, giving total
variation in the unit interval test convention. -/
theorem truncation_sharp (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ s, w i) :
    IsGreatest {e | ∃ f : I → ℝ, (∀ i, f i ∈ Set.Icc (0 : ℝ) 1) ∧
      e = |fullMean w f - cacheMean s w f|} (missing w s / ∑' i, w i) := by
  classical
  refine ⟨⟨fun i => if i ∈ s then 0 else 1, fun i => ?_, ?_⟩, ?_⟩
  · by_cases hi : i ∈ s <;> simp [hi]
  · let v (i : I) := if i ∈ s then w i else 0
    have hv : ∑' i, v i = ∑ i ∈ s, w i := by
      rw [tsum_eq_sum (s := s) (fun i hi => by simp [v, hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [v, hi]
    have sv : Summable v := summable_of_ne_finset_zero (s := s) fun i hi => by simp [v, hi]
    have e (i : I) : w i * (if i ∈ s then 0 else 1) = w i - v i := by
      by_cases hi : i ∈ s <;> simp [v, hi]
    have z : ∑ i ∈ s, w i * (if i ∈ s then 0 else 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hi]
    unfold fullMean cacheMean
    rw [z, zero_div, sub_zero]
    simp_rw [e]
    rw [hw.tsum_sub sv, hv]
    exact (abs_of_nonneg (div_nonneg (missing_nonneg hw pw s) (tsum_nonneg pw))).symm
  · rintro _ ⟨f, hf, rfl⟩
    exact truncation_error hw pw hs hf

/-- A tail upper bound suffices even when the normalizer is unknown.
For likelihoods in the unit interval the prior itself is an envelope. -/
theorem posterior_certificate (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ s, w i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    {B : ℝ} (tail : missing w s ≤ B) :
    |fullMean w f - cacheMean s w f| ≤ B / ((∑ i ∈ s, w i) + B) := by
  have ht := hs.trans_le (hw.sum_le_tsum s fun i _ => pw i)
  have hb := (missing_nonneg hw pw s).trans tail
  refine (truncation_error hw pw hs hf).trans ((div_le_div_iff₀ ht (add_pos_of_pos_of_nonneg hs hb)).mpr ?_)
  have h := mul_le_mul_of_nonneg_right tail hs.le
  unfold missing at *
  linarith

/-- Stop as soon as the tail budget times the remaining tolerance
complement is covered by the retained evidence times the tolerance. -/
theorem posterior_stop (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ s, w i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    {B ε : ℝ} (tail : missing w s ≤ B) (stop : (1 - ε) * B ≤ ε * ∑ i ∈ s, w i) :
    |fullMean w f - cacheMean s w f| ≤ ε := by
  have hb := (missing_nonneg hw pw s).trans tail
  exact (posterior_certificate hw pw hs hf tail).trans
    ((div_le_iff₀ (add_pos_of_pos_of_nonneg hs hb)).mpr (by linarith))

end Hstar.Inference
