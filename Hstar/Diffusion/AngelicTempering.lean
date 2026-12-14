module

public import Hstar.Diffusion.PCFGWalk
public import Hstar.Diffusion.PragmaticListener
public import Hstar.Markov.AngelicHybrid
public import Hstar.Markov.ParallelTempering
import Hstar.Angelic.QuotientImportance
import Hstar.Diffusion.NonBacktrackingRefresh

/-!
# Angelic-seeded skew-balanced tempering and pragmatic rejuvenation

This module connects angelic witness discovery (`Hstar.Angelic.QuotientImportance`)
with skew-balanced non-backtracking walks (`Hstar.Markov.AngelicHybrid`),
deterministic even–odd replica exchange (`Hstar.Markov.ParallelTempering`), and
finite-support pragmatic conditioning (`Hstar.Diffusion.PragmaticListener`):

1. **`GrammarWeights.angelicUnifiedSampler`**:
   Composing per-temperature non-backtracking + class-conditional refresh with
   angelic-seeded `rev`-invariant independence-MH proposals and deterministic
   even–odd replica exchange preserves the exact joint law (fair phase bit +
   independent tilted edge flows), decreases joint relative entropy at every
   step, projects at each temperature `i` to the exact tilted quotient law
   `(Q i).mass` (matching `QuotientImportance.importance_unbiased`), retains the
   local two-step syntactic renormalization bound `(1 - w)^2 * r * (1 - r)`,
   and adds a uniform one-step global class-jump minorization `(w / M i) * (Q i).mass c`
   from every directed edge.
2. **`pragmaticRejuvenation`**:
   Sequential observations `us : List U` under any positive likelihood matrix
   `L : β → U → ℝ` (including a `PragmaticScaling.scaledListener` column) induce
   an additive log-likelihood loss `obsLoss L us b = -∑ u ∈ us, log (L b u)`.
   Tilting a finite grammar walk by `obsLoss L us ∘ q` yields the exact
   sequential Bayesian posterior on semantic classes, and coupling with an
   angelic proposal `p` rejuvenates that posterior with exact quotient
   invariance and uniform minorization.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.GrammarWeights

open ParallelTempering

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] {n : ℕ}

/-- **Angelic-seeded skew-balanced tempering sampler:**
At each temperature `i`, mix the tilted non-backtracking + refresh kernel
`(T i).nonBacktrackingRefreshKernel q hq r` (weight `1 - w`) with the
`rev`-invariant angelic independence-MH kernel lifted from vertex proposal `p i`
(weight `w`), then alternate with deterministic even–odd replica exchange.

Returns:
1. Exact joint stationarity `K.IsStationary J.mass`.
2. Exact joint relative-entropy contraction.
3. For every temperature `i`:
   - exact quotient-level class marginal `(Q i).mass b`;
   - exact quotient-level unbiasedness for every class observable `test : β → ℝ`,
     matching `Angelic.QuotientImportance.importance_unbiased`;
   - uniform one-step global class-jump minorization `(w / M i) * (Q i).mass c`;
   - two-step local syntactic renormalization lower bound
     `(1 - w) ^ 2 * r * (1 - r) * (Q i).kernel (q ((T i).edgeTarget e)) c`. -/
theorem angelicUnifiedSampler (G : GrammarWeights) (read : α ↪ Term)
    (q : α → β) (hq : Function.Surjective q) (loss : β → ℝ)
    (t : Fin (n + 1) → ℝ) {r w : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (p : Fin (n + 1) → α → ℝ) (hp : ∀ i x, 0 < p i x) (hpsum : ∀ i, ∑ x, p i x = 1)
    (M : Fin (n + 1) → ℝ) (hM : ∀ i, 0 < M i)
    (hbound : ∀ i x, ((G.leafWalk read).tilt ((t i • loss) ∘ q)).mass x ≤ M i * p i x) :
    let T := fun i => (G.leafWalk read).tilt ((t i • loss) ∘ q)
    let Q := fun i => ((G.leafWalk read).quotient q hq).tilt (t i • loss)
    let P_loc := fun i => (T i).nonBacktrackingRefreshKernel q hq r hr.le hr1.le
    let P_glob := fun i =>
      ((T i).skewEdge.independenceMH ((T i).symmEdgeProposal (p i))
        ((T i).symmEdgeProposal_pos (hp i))
        ((T i).symmEdgeProposal_sum (hpsum i))
        ((T i).symmEdgeProposal_rev (p i))).kernel
    let H := fun i => (P_loc i).mix (P_glob i) w hw hw1
    let R := fun i => (T i).edgeLift
    let J := withPhase (joint R)
    let K := sampler R (fun _ => ⟨Subtype.val, Subtype.val_injective⟩) H
    K.IsStationary J.mass ∧
      (∀ f, (∀ x, 0 ≤ f x) → J.densityEntropy (K.densityStep J f) ≤ J.densityEntropy f) ∧
      ∀ i, (∀ b, ReversibleChain.sumFiber
          (fun x => q ((T i).edgeTarget (x.2 i))) J.mass b = (Q i).mass b) ∧
        (∀ test : β → ℝ,
          ∑ x, J.mass x * test (q ((T i).edgeTarget (x.2 i))) =
            ∑ x, p i x * (((T i).mass x / p i x) * test (q x))) ∧
        (∀ e c, (w / M i) * (Q i).mass c ≤
          ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((H i).step e) c) ∧
        (∀ e c, (1 - w) ^ 2 * (r * (1 - r) * (Q i).kernel (q ((T i).edgeTarget e)) c) ≤
          ∑ z, (H i).step e z *
            ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((H i).step z) c) := by
  intro T Q P_loc P_glob H R J K
  have hrenorm (i) := G.leafWalk_tilt_nonBacktrackingRefresh_renormalization
    read q hq (t i • loss) hr hr1
  have hstat_H (i) : (H i).IsStationary (R i).mass := by
    change ((P_loc i).mix (P_glob i) w hw hw1).IsStationary (T i).edgeLift.mass
    rw [← (T i).edgeFlowMass_eq_edgeLift_mass]
    have h1 : (P_loc i).IsStationary (T i).edgeFlowMass := (hrenorm i).1
    have h2 : (P_glob i).IsStationary (T i).edgeFlowMass :=
      ((T i).skewEdge.independenceMH ((T i).symmEdgeProposal (p i))
        ((T i).symmEdgeProposal_pos (hp i))
        ((T i).symmEdgeProposal_sum (hpsum i))
        ((T i).symmEdgeProposal_rev (p i))).stationary
    funext y
    simp only [OracleKernel.push, OracleKernel.mix, mul_add, Finset.sum_add_distrib]
    have hrew1 : (∑ x, (T i).edgeFlowMass x * ((1 - w) * (P_loc i).step x y)) =
        (1 - w) * ∑ x, (T i).edgeFlowMass x * (P_loc i).step x y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hrew2 : (∑ x, (T i).edgeFlowMass x * (w * (P_glob i).step x y)) =
        w * ∑ x, (T i).edgeFlowMass x * (P_glob i).step x y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew1, hrew2]
    have s1 : ∑ x, (T i).edgeFlowMass x * (P_loc i).step x y = (T i).edgeFlowMass y :=
      congrFun h1 y
    have s2 : ∑ x, (T i).edgeFlowMass x * (P_glob i).step x y = (T i).edgeFlowMass y :=
      congrFun h2 y
    rw [s1, s2]
    ring
  have hs : K.IsStationary J.mass := sampler_stationary R _ H hstat_H
  have hmarg (i) (b) :
      ReversibleChain.sumFiber (fun x => q ((T i).edgeTarget (x.2 i))) J.mass b = (Q i).mass b := by
    refine (phase_marginal (joint R) (fun x => q ((T i).edgeTarget (x i))) b).trans ?_
    refine (marginal R i (q ∘ (T i).edgeTarget) b).trans ?_
    change ReversibleChain.sumFiber _ (T i).edgeLift.mass b = _
    rw [← (T i).edgeFlowMass_eq_edgeLift_mass]
    exact (hrenorm i).2.2.1 b
  refine ⟨hs, fun f hf => K.densityEntropy_step_le J hs f hf, fun i => ⟨hmarg i, ?_, ?_, ?_⟩⟩
  · -- Exact quotient-level unbiasedness matching QuotientImportance.importance_unbiased
    intro test
    have h1 : ∑ x, J.mass x * test (q ((T i).edgeTarget (x.2 i))) =
        ∑ b, (Q i).mass b * test b := by
      rw [← ReversibleChain.sumFiber_mul (fun x => q ((T i).edgeTarget (x.2 i))) J.mass test]
      exact Finset.sum_congr rfl fun b _ => by rw [hmarg i b]
    have h2 : ∑ x, p i x * (((T i).mass x / p i x) * test (q x)) =
        ∑ b, ReversibleChain.sumFiber q (T i).mass b * test b :=
      Hstar.Angelic.QuotientImportance.importance_unbiased q (hp i) (T i).mass test
    have hq_mass : ∀ b, ReversibleChain.sumFiber q (T i).mass b = (Q i).mass b := by
      intro b
      change ((T i).quotient q hq).mass b = (Q i).mass b
      rw [(G.leafWalk read).quotient_tilt q hq (t i • loss)]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun b _ => by rw [hq_mass b]
  · -- Uniform one-step global class-jump minorization
    intro e c
    have hmin_e : ∀ e' : (T i).PositiveEdge,
        (w / M i) * (T i).edgeFlowMass e' ≤ (H i).step e e' := by
      intro e'
      change (w / M i) * (T i).edgeFlowMass e' ≤
        (1 - w) * (P_loc i).step e e' + w * (P_glob i).step e e'
      have hloc_nn : 0 ≤ (1 - w) * (P_loc i).step e e' :=
        mul_nonneg (sub_nonneg.mpr hw1) ((P_loc i).nonneg e e')
      have hglob := (T i).skewEdge.independenceMH_minorization ((T i).symmEdgeProposal (p i))
        ((T i).symmEdgeProposal_pos (hp i)) ((T i).symmEdgeProposal_sum (hpsum i))
        ((T i).symmEdgeProposal_rev (p i)) (hM i)
        ((T i).symmEdgeProposal_ratio_le (hbound i)) e e'
      have hmul := mul_le_mul_of_nonneg_left hglob hw
      calc
        (w / M i) * (T i).edgeFlowMass e' = w * ((1 / M i) * (T i).edgeFlowMass e') := by ring
        _ ≤ w * (P_glob i).step e e' := hmul
        _ ≤ (1 - w) * (P_loc i).step e e' + w * (P_glob i).step e e' :=
          le_add_of_nonneg_left hloc_nn
    rw [← (hrenorm i).2.2.1 c]
    unfold ReversibleChain.sumFiber
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e' _ => hmin_e e'
  · -- Local two-step syntactic renormalization bound scaled by (1 - w)^2
    intro e c
    have hloc_step : ∀ x y, (1 - w) * (P_loc i).step x y ≤ (H i).step x y := fun x y =>
      le_add_of_nonneg_right (mul_nonneg hw ((P_glob i).nonneg x y))
    have hloc_fiber : ∀ z,
        (1 - w) * ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P_loc i).step z) c ≤
          ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((H i).step z) c := by
      intro z
      unfold ReversibleChain.sumFiber
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e' _ => hloc_step z e'
    have h2 : (1 - w) ^ 2 * (∑ z, (P_loc i).step e z *
        ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P_loc i).step z) c) ≤
        ∑ z, (H i).step e z *
          ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((H i).step z) c := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hsf_nn : 0 ≤ ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P_loc i).step z) c := by
        classical
        exact Finset.sum_nonneg fun e' _ => (P_loc i).nonneg z e'
      have hprod := mul_le_mul (hloc_step e z) (hloc_fiber z)
        (mul_nonneg (sub_nonneg.mpr hw1) hsf_nn) ((H i).nonneg e z)
      calc
        (1 - w) ^ 2 * ((P_loc i).step e z *
            ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P_loc i).step z) c) =
          ((1 - w) * (P_loc i).step e z) *
            ((1 - w) * ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((P_loc i).step z) c) := by
          ring
        _ ≤ (H i).step e z *
            ReversibleChain.sumFiber (q ∘ (T i).edgeTarget) ((H i).step z) c := hprod
    exact (mul_le_mul_of_nonneg_left ((hrenorm i).2.2.2.2.1 e c) (sq_nonneg _)).trans h2

/-! ### Sequential observation and pragmatic listener rejuvenation -/

/-- Cumulative negative log-likelihood loss over a sequence of observations. -/
noncomputable def obsLoss {U : Type*} (L : β → U → ℝ) (us : List U) (b : β) : ℝ :=
  -(us.map fun u => Real.log (L b u)).sum

omit [Fintype β] in
theorem exp_neg_obsLoss {U : Type*} (L : β → U → ℝ)
    (hL : ∀ b u, 0 < L b u) (us : List U) (b : β) :
    Real.exp (-obsLoss L us b) = (us.map fun u => L b u).prod := by
  induction us with
  | nil => simp [obsLoss]
  | cons u us ih =>
    simp only [obsLoss, List.map_cons, List.sum_cons, neg_neg, List.prod_cons, Real.exp_add,
      Real.exp_log (hL b u)] at ih ⊢
    rw [← ih]

/-- **Sequential observation rejuvenation on a finite canonical support:**
Given a grammar walk `C = G.leafWalk read`, semantic quotient `q : α → β`,
positive likelihood matrix `L : β → U → ℝ` (for instance, a pragmatic listener
`PragmaticScaling.scaledListener`), and observation sequence `us : List U`,
tilting `C` by `obsLoss L us ∘ q` yields the exact sequential Bayesian posterior
on semantic classes `β`. Coupling with an angelic proposal `p` via
`angelicNonBacktracking` preserves skew detailed balance, leaves this exact
posterior invariant, and achieves uniform one-step class-jump minorization. -/
theorem pragmaticRejuvenation {U : Type*} (G : GrammarWeights) (read : α ↪ Term)
    (q : α → β) (hq : Function.Surjective q)
    (L : β → U → ℝ) (hL : ∀ b u, 0 < L b u) (us : List U)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (hpsum : ∑ x, p x = 1)
    {w M : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 < M)
    (hbound : ∀ x, ((G.leafWalk read).tilt (obsLoss L us ∘ q)).mass x ≤ M * p x) :
    let T := (G.leafWalk read).tilt (obsLoss L us ∘ q)
    let Q := ((G.leafWalk read).quotient q hq)
    let H := T.angelicNonBacktracking p hp hpsum w hw hw1
    let like := fun b => (us.map fun u => L b u).prod
    H.kernel.IsStationary T.edgeFlowMass ∧
      (∀ b, (T.quotient q hq).mass b = Q.mass b * like b / Q.mean like) ∧
      (∀ e c, (w / M) * (Q.mass c * like c / Q.mean like) ≤
        ReversibleChain.sumFiber (q ∘ T.edgeTarget) (H.kernel.step e) c) := by
  intro T Q H like
  have hq_eq : T.quotient q hq = Q.tilt (obsLoss L us) :=
    (G.leafWalk read).quotient_tilt q hq (obsLoss L us)
  have hmass_eq (b : β) : (T.quotient q hq).mass b = Q.mass b * like b / Q.mean like := by
    rw [hq_eq]
    change Q.mass b * Real.exp (-obsLoss L us b) / Q.mean (fun c => Real.exp (-obsLoss L us c)) = _
    have hfn : (fun c => Real.exp (-obsLoss L us c)) = like := funext (exp_neg_obsLoss L hL us)
    rw [hfn, exp_neg_obsLoss L hL us b]
  refine ⟨H.stationary, hmass_eq, fun e c => ?_⟩
  rw [← hmass_eq c]
  exact T.angelicNonBacktracking_class_minorization q hq p hp hpsum hw hw1 hM hbound e c

/-- Direct specialization of `pragmaticRejuvenation` to a `PragmaticScaling.scaledListener`
likelihood matrix on semantic classes `β`. -/
theorem scaledListenerRejuvenation {U : Type*} [Nonempty β] (G : GrammarWeights)
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (A : β → U → ℝ) (hA : ∀ b u, 0 < A b u) (x : β → ℝ) (us : List U)
    (p : α → ℝ) (hp : ∀ a, 0 < p a) (hpsum : ∑ a, p a = 1)
    {w M : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 < M)
    (hbound : ∀ a, ((G.leafWalk read).tilt (obsLoss (PragmaticScaling.scaledListener A x) us ∘ q)).mass a ≤
      M * p a) :
    let L := PragmaticScaling.scaledListener A x
    let T := (G.leafWalk read).tilt (obsLoss L us ∘ q)
    let Q := ((G.leafWalk read).quotient q hq)
    let H := T.angelicNonBacktracking p hp hpsum w hw hw1
    let like := fun b => (us.map fun u => L b u).prod
    H.kernel.IsStationary T.edgeFlowMass ∧
      (∀ b, (T.quotient q hq).mass b = Q.mass b * like b / Q.mean like) ∧
      (∀ e c, (w / M) * (Q.mass c * like c / Q.mean like) ≤
        ReversibleChain.sumFiber (q ∘ T.edgeTarget) (H.kernel.step e) c) :=
  G.pragmaticRejuvenation read q hq (PragmaticScaling.scaledListener A x)
    (fun b u => div_pos (mul_pos (hA b u) (Real.exp_pos _))
      (Finset.sum_pos (fun z _ => mul_pos (hA z u) (Real.exp_pos _)) Finset.univ_nonempty))
    us p hp hpsum hw hw1 hM hbound

end Hstar.Diffusion.GrammarWeights
