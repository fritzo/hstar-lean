module

public import Hstar.Inference.Empirical
public import Hstar.Inference.PPL.Elimination
public import Hstar.Inference.RSA.Stability

/-!
# Almost sure limits with shared empirical supports
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Hstar.Inference

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On one event of full measure every regular finite query is consistent.
The query class need not be countable. -/
theorem Sample.queries {I : Type*} [Countable I] (X : Sample μ I) :
    ∀ᵐ ω ∂μ, ∀ q : PPL.Query I, q.Regular X.mean →
      Tendsto (fun n => q.compile (X.weights ω n)) atTop (𝓝 (q.eval X.mean)) := by
  filter_upwards [X.consistent] with ω h q hq
  exact q.consistent hq h

open RSA

/-- World and utterance samples need no mutual independence. The sample
counts and reasoning depth may follow any diverging schedules. -/
theorem Sample.listener {W U : Type*} [Fintype W] [Fintype U] [Nonempty U]
    (P : Sample μ W) (V : Sample μ U) (r : W) {A : W → U → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (pp : ∀ i, 0 < P.mean i) (pv : ∀ j, 0 < V.mean j) :
    ∃ L, Function.IsFixedPt (listenerStep 1 P.mean V.mean) L ∧
      ∀ᵐ ω ∂μ, ∀ m n k : ℕ → ℕ, Tendsto m atTop atTop → Tendsto n atTop atTop →
        Tendsto k atTop atTop → ∀ i j u, Tendsto (fun t => logOdds
          ((listenerStep 1 (P.weights ω (m t)) (V.weights ω (n t)))^[k t]
            (scaledListener A (Real.log ∘ P.weights ω (m t)))) i j u)
          atTop (𝓝 (logOdds L i j u)) := by
  obtain ⟨L, fix, lim⟩ := listener_joint_limit r hlo lower upper pp pv
  refine ⟨L, fix, ?_⟩
  filter_upwards [P.consistent, V.consistent] with ω hp hv m n k hm hn hk
  exact lim _ _ k (hp.comp hm) (hv.comp hn) hk

end Hstar.Inference
