module

public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.StrongLaw

/-!
# Shared empirical weights

Each coordinate obeys a strong law separately. Coordinates can be
dependent, for instance indicators of different classes of the same draw.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Function

namespace Hstar.Inference

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The assumptions are per coordinate, including independence across time. -/
structure Sample (μ : Measure Ω) (I : Type*) where
  draw : I → ℕ → Ω → ℝ
  integrable : ∀ i, Integrable (draw i 0) μ
  independent : ∀ i, Pairwise ((· ⟂ᵢ[μ] ·) on draw i)
  identical : ∀ i n, IdentDistrib (draw i n) (draw i 0) μ μ

noncomputable def Sample.mean (X : Sample μ I) (i : I) : ℝ := ∫ ω, X.draw i 0 ω ∂μ

noncomputable def Sample.weights (X : Sample μ I) (ω : Ω) (n : ℕ) (i : I) : ℝ :=
  (∑ k ∈ Finset.range n, X.draw i k ω) / n

/-- A single event of full measure supports all coordinate limits. -/
theorem Sample.consistent [Countable I] (X : Sample μ I) :
    ∀ᵐ ω ∂μ, Tendsto (X.weights ω) atTop (𝓝 X.mean) := by
  simp only [tendsto_pi_nhds, ae_all_iff]
  exact fun i => strong_law_ae_real (X.draw i) (X.integrable i) (X.independent i) (X.identical i)

end Hstar.Inference
