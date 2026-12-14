module

public import Hstar.Angelic.EGraphQuotient
public import Hstar.Bohm
public import Hstar.Diffusion.BehavioralMetric
import Hstar.Diffusion.BehavioralPatching

/-!
# Behavioral geometry of angelic guidance

The identity probe has positive mass. Thus bottom is isolated in this
metric. Averaging over the probes gives a bound with constant one.
-/

@[expose] public section

namespace Hstar.Diffusion.GrammarWeights

open Observation Behavior Angelic Filter
open scoped Topology

/-- Probability that a random closed probe converges on the argument. -/
noncomputable def acceptance (G : GrammarWeights) (x : Behavior) : ℝ :=
  G.probeMass fun c => lhsAccepts c x

variable {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
include critical

theorem acceptance_lipschitz (x y : Behavior) :
    |G.acceptance x - G.acceptance y| ≤ G.behavioralDist x y := by
  have h (a b : Behavior) : G.acceptance a ≤ G.acceptance b + G.behavioralDist a b := by
    rw [G.behavioralDist_eq_probeMass critical]
    exact G.probeMass_le_add critical fun _ ha => or_iff_not_imp_left.mpr fun hn he => hn (he.mp ha)
  have hy := h y x
  rw [show G.behavioralDist y x = G.behavioralDist x y from add_comm _ _] at hy
  exact abs_sub_le_iff.mpr ⟨by linarith [h x y], by linarith⟩

/-- Any change in may-convergence costs at least the mass of identity. -/
theorem mayWin_margin {q : Oracle Config} (hq : q.FullSupport) {a b : Code}
    (h : ¬ (MayWin q a ↔ MayWin q b)) :
    0 < G.infiniteMass .identity ∧
      G.infiniteMass .identity ≤ G.behavioralDist (ofCode a) (ofCode b) := by
  refine ⟨G.infiniteMass_pos critical _, G.behavioralDist_ge_of_separator critical ?_⟩
  rw [lhsAccepts, lhsAccepts, Behavior.identity_apply, Behavior.identity_apply]
  rwa [mayWin_iff hq, mayWin_iff hq] at h

/-- At any positive deadline two representatives at distance zero can
have the largest possible gap in success probability. -/
theorem deadline_gap (q : Oracle Config) (fuel : ℕ) (hf : 0 < fuel) :
    ∃ a b : Code, G.behavioralDist (ofCode a) (ofCode b) = 0 ∧
      success headStep q fuel (a, []) = 1 ∧ success headStep q fuel (b, []) = 0 := by
  refine ⟨delay 0, delay fuel, ?_, ?_, ?_⟩
  · rw [(delay_deadline q 0).1, (delay_deadline q fuel).1]
    exact (G.behavioralMetric critical).dist_self _
  · rw [(delay_deadline q 0).2, ite_eq_left (by omega)]
  · rw [(delay_deadline q fuel).2, ite_eq_right (by omega)]

/-- Along finite patches, average acceptance converges and each individual
probe eventually agrees with the target. The stage may depend on the probe. -/
theorem guidance_patches {x target : Behavior} (hx : x ≤ target) :
    ∃ (patch : ℕ → Bohm 0) (path : ℕ → Behavior), path 0 = x ∧
      (∀ n, path (n + 1) = path n ⊔ (patch n).denote Fin.elim0) ∧
      Monotone path ∧ Tendsto (fun n => G.acceptance (path n)) atTop (𝓝 (G.acceptance target)) ∧
      ∀ c, ∀ᶠ n in atTop, lhsAccepts c (path n) ↔ lhsAccepts c target := by
  obtain ⟨patch, path, h0, _, hs, _, hm, hd⟩ := G.exists_bohm_patch_chain critical hx
  refine ⟨patch, path, h0, hs, hm, Metric.tendsto_nhds.mpr ?_, fun c => ?_⟩
  · intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (G.acceptance_lipschitz critical _ _).trans_lt hn
  · filter_upwards [hd.eventually (gt_mem_nhds (G.infiniteMass_pos critical c))] with n hn
    exact by_contra fun h => hn.not_ge (G.behavioralDist_ge_of_separator critical h)

end Hstar.Diffusion.GrammarWeights
