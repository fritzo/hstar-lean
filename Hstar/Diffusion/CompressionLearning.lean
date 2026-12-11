module

import Hstar.Diffusion.BehavioralDepth
public import Hstar.Bohm
public import Hstar.Diffusion.BehavioralMetric
import Hstar.Diffusion.BehavioralPatching

/-!
# Empirical lookup fits and biased compression

A finite join realizes all positive training labels below the target. It
therefore matches negative labels too. The posterior comparison uses prior
description length and the difference in empirical losses. A projection
with arbitrarily small behavioral error can still prevent recovery of the
true behavior.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open scoped BigOperators

variable {ι : Type*}

/-- Number of disagreements on the indexed sample. Distinct indices can
carry the same probe. -/
noncomputable def empiricalErrors (s : Finset ι) (probe : ι → Term) (x target : Behavior) : ℕ :=
  open scoped Classical in
  (s.filter fun i => ¬ (lhsAccepts (probe i) x ↔ lhsAccepts (probe i) target)).card

/-- Increasing the hypothesis below the target cannot introduce a new
empirical disagreement. -/
theorem empiricalErrors_le_of_le (s : Finset ι) (probe : ι → Term) {x z target : Behavior}
    (hxz : x ≤ z) (hz : z ≤ target) :
    empiricalErrors s probe z target ≤ empiricalErrors s probe x target := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨member, disagree⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨member, fun same => disagree ⟨lhsAccepts_mono _ hz, ?_⟩⟩
  exact fun h => lhsAccepts_mono _ hxz (same.mpr h)

/-- A single finite lookup tree built by joins of Böhm approximants fits all
sample labels. Its join with any sound starting behavior still fits. -/
theorem exists_bohm_empirical_patch (s : Finset ι) (probe : ι → Term) {x target : Behavior}
    (hx : x ≤ target) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧
      empiricalErrors s probe (x ⊔ b.denote Fin.elim0) target = 0 := by
  classical
  have cover : ∃ b : Bohm 0, b.denote Fin.elim0 ≤ target ∧
      ∀ i ∈ s, lhsAccepts (probe i) target → lhsAccepts (probe i) (b.denote Fin.elim0) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨.bot, by rw [Bohm.denote_bot]; exact _root_.bot_le, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      by_cases pos : lhsAccepts (probe i) target
      · obtain ⟨d, hd, hd'⟩ := lhsAccepts_bohm pos
        refine ⟨.join b d, by rw [Bohm.denote_join]; exact sup_le hb hd, ?_⟩
        intro j hj observe
        rw [Bohm.denote_join]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact lhsAccepts_mono _ le_sup_right hd'
        · exact lhsAccepts_mono _ le_sup_left (hb' _ hj observe)
      · refine ⟨b, hb, fun j hj observe => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (pos observe).elim
        · exact hb' _ hj observe
  obtain ⟨b, hb, hb'⟩ := cover
  refine ⟨b, hb, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_)⟩
  obtain ⟨member, disagree⟩ := Finset.mem_filter.mp hi
  exact disagree ⟨lhsAccepts_mono _ (sup_le hx hb), fun h => lhsAccepts_mono _ le_sup_right (hb' _ member h)⟩

end Hstar.Observation.Behavior

namespace Hstar.Diffusion

/-- Negative log weight of a representative, in natural logarithm units. -/
noncomputable def descriptionLength (weight : ℝ) : ℝ := -Real.log weight

/-- Unnormalized posterior weight, using inverse temperature beta and a
loss in the chosen units. -/
noncomputable def posteriorScore (weight beta loss : ℝ) : ℝ :=
  weight * Real.exp (-beta * loss)

/-- Exact prior-versus-loss threshold. For mean empirical loss, multiply
inverse temperature by the sample size to obtain the summed-loss convention. -/
theorem posteriorScore_le_iff {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) (beta l₁ l₂ : ℝ) :
    posteriorScore w₁ beta l₁ ≤ posteriorScore w₂ beta l₂ ↔
      descriptionLength w₂ - descriptionLength w₁ ≤ beta * (l₁ - l₂) := by
  unfold posteriorScore descriptionLength
  rw [← Real.log_le_log_iff (mul_pos h₁ (Real.exp_pos _)) (mul_pos h₂ (Real.exp_pos _))]
  rw [Real.log_mul h₁.ne' (Real.exp_pos _).ne', Real.log_mul h₂.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  constructor <;> intro h <;> nlinarith

/-- Once both hypotheses fit the sample perfectly, their posterior order is
exactly their prior-weight order at every inverse temperature. -/
theorem posteriorScore_exact_fit_le_iff (w₁ w₂ beta : ℝ) :
    posteriorScore w₁ beta 0 ≤ posteriorScore w₂ beta 0 ↔ w₁ ≤ w₂ := by
  simp [posteriorScore]

namespace GrammarWeights

open Observation.Behavior

/-- No positive distortion tolerance guarantees consistency of a mandatory
compressive projection. Two ordered targets within the tolerance can be
identified by an idempotent map, with the larger behavior retained. On this
two-point space every distribution after projection is supported entirely
on the larger behavior. -/
theorem exists_lossy_projection (G : GrammarWeights)
    (subcritical : 4 * G.app * G.leafWeight < 1) {ε : ℝ} (positive : 0 < ε) :
    ∃ (read : Bool → Observation.Behavior) (compress : Bool → Bool),
      read false < read true ∧ compress false = true ∧ compress true = true ∧
      (∀ x, compress (compress x) = compress x) ∧
      (∀ x, G.behavioralDist (read x) (read (compress x)) ≤ ε) ∧
      0 < G.behavioralDist (read false) (read true) := by
  have hpos : 0 ≤ 4 * G.app * G.leafWeight := by
    exact mul_nonneg (mul_nonneg (by norm_num) G.app_pos.le) G.leafWeight_pos.le
  have goes : Filter.Tendsto (fun n : ℕ =>
      (2 * G.leafWeight / G.totalWeight) * (4 * G.app * G.leafWeight) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hpos subcritical)
  obtain ⟨k, hk⟩ := (Filter.eventually_atTop.mp (goes.eventually_lt_const positive))
  obtain ⟨n, _, gap, tail, _⟩ := G.exists_nestedPair_hard_edge subcritical.le k
  let read : Bool → Observation.Behavior := fun b => if b then nestedPair (n + 1) else nestedPair n
  refine ⟨read, fun _ => true, nestedPair_strictMono (Nat.lt_succ_self n), rfl, rfl, fun _ => rfl,
    ?_, gap⟩
  intro b
  cases b with
  | false =>
    exact (tail.trans (G.probeMass_appCount_tail_le_geometric subcritical.le (k + 1))).trans
      (hk (k + 1) (Nat.le_succ _)).le
  | true =>
    change G.behavioralDist (nestedPair (n + 1)) (nestedPair (n + 1)) ≤ ε
    rw [behavioralDist, G.directedDist_eq_zero_of_le le_rfl, add_zero]
    exact positive.le

end GrammarWeights
end Hstar.Diffusion
