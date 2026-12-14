module

public import Hstar.Markov.ParallelTempering
public import Hstar.Markov.NonBacktrackingVariance
public import Hstar.Diffusion.PCFGWalk
import Hstar.Diffusion.NonBacktrackingRefresh

/-!
# Replica exchange for finite grammar slices

Swap entire directed edges. A proposed exchange outside either positive
support is rejected. The exit estimate concerns two consecutive local steps
at the same temperature. The variance comparison concerns the motion component
alone, before adding refresh or swaps.
-/

@[expose] public noncomputable section

namespace Hstar.Diffusion.GrammarWeights

open ParallelTempering

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] {n : ℕ}

/-- The joint law includes a fair phase bit and independent tilted edge flows.
Projecting a target endpoint to its class gives the tilted quotient law. -/
theorem unifiedSampler (G : GrammarWeights) (read : α ↪ Term)
    (q : α → β) (hq : Function.Surjective q) (loss : β → ℝ)
    (t : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    let T := fun i => (G.leafWalk read).tilt ((t i • loss) ∘ q)
    let Q := fun i => ((G.leafWalk read).quotient q hq).tilt (t i • loss)
    let P := fun i => (T i).nonBacktrackingRefreshKernel q hq r hr.le hu.le
    let R := fun i => (T i).edgeLift
    let J := withPhase (joint R)
    let K := sampler R (fun _ => ⟨Subtype.val, Subtype.val_injective⟩) P
    K.IsStationary J.mass ∧
      (∀ f, (∀ x, 0 ≤ f x) → J.densityEntropy (K.densityStep J f) ≤ J.densityEntropy f) ∧
      ∀ i, (∀ b, ReversibleChain.sumFiber
        (fun x => q ((T i).edgeTarget (x.2 i))) J.mass b = (Q i).mass b) ∧
      (∀ e c, r * (1 - r) * (Q i).kernel (q ((T i).edgeTarget e)) c ≤
        ∑ z, (P i).step e z *
          ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P i).step z) c) ∧
      (∀ f v, (OracleKernel.ofReversible (T i)).HasVarianceRate (T i).mass f v →
        ∃ w g, (T i).nonBacktrackingKernel.HasVarianceRate (T i).edgeFlowMass
          (f ∘ (T i).edgeTarget) w ∧
          g - (OracleKernel.ofReversible (T i)).transition g = f ∧
          w + (T i).turnGain g ≤ v ∧ w ≤ v) := by
  intro T Q P R J K
  have h (i) := G.leafWalk_tilt_nonBacktrackingRefresh_renormalization
    read q hq (t i • loss) hr hu
  have hs : K.IsStationary J.mass := by
    apply sampler_stationary
    intro i
    change (P i).IsStationary (T i).edgeLift.mass
    rw [← (T i).edgeFlowMass_eq_edgeLift_mass]
    exact (h i).1
  refine ⟨hs, fun f hf => K.densityEntropy_step_le J hs f hf, fun i =>
    ⟨fun b => ?_, (h i).2.2.2.2.1, fun f _ hv => (T i).nonBacktracking_variance_le f hv⟩⟩
  refine (phase_marginal (joint R) (fun x => q ((T i).edgeTarget (x i))) b).trans ?_
  refine (marginal R i (q ∘ (T i).edgeTarget) b).trans ?_
  change ReversibleChain.sumFiber _ (T i).edgeLift.mass b = _
  rw [← (T i).edgeFlowMass_eq_edgeLift_mass]
  exact (h i).2.2.1 b

end Hstar.Diffusion.GrammarWeights
