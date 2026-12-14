module

public import Hstar.Markov.SkewBalance
import Mathlib.Algebra.BigOperators.Field

/-!
# Angelic independence proposals coupled with skew-balanced walks

When a global witness proposal `g` on a skew-reversible state space is
invariant under momentum reversal (`g (C.rev x) = g x`), standard independence
Metropolis–Hastings (which preserves momentum on rejection and redraws
isotropically on acceptance) satisfies *both* ordinary detailed balance and
skew detailed balance.

For any finite reversible chain `T` and any positive vertex proposal `p`
(for example, seeded by angelic witness discovery), lifting `p` to edges via
a fair orientation coin `g(u, v) = (p u * K(u, v) + p v * K(v, u)) / 2` yields
a `rev`-invariant positive edge proposal whose worst-case importance ratio
`max (T.edgeFlowMass e / g e)` is bounded by the vertex importance ratio
`max (T.mass x / p x)`.

Mixing this global witness proposal with `T.nonBacktrackingKernel` preserves
exact skew detailed balance, exact vertex and quotient marginals, relative
entropy decay, and adds a uniform one-step Doeblin minorization
`(w / M) * (T.quotient q hq).mass c` across all semantic classes.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar

variable {α β : Type*} [Fintype α] [Fintype β]

namespace SkewReversibleChain

variable (C : SkewReversibleChain α)

/-- Independence Metropolis–Hastings kernel for a `rev`-invariant positive
proposal `g`. On acceptance, the chain jumps to the proposed state; on
rejection, it holds in place and preserves momentum. -/
noncomputable def independenceMH (g : α → ℝ) (hg : ∀ x, 0 < g x)
    (hsum : ∑ x, g x = 1) (hrev : ∀ x, g (C.rev x) = g x) :
    SkewReversibleChain α := by
  classical
  let a x y := min (C.mass x * g y) (C.mass y * g x)
  have ha_nonneg (x y) : 0 ≤ a x y :=
    le_min (mul_nonneg (C.pos x).le (hg y).le) (mul_nonneg (C.pos y).le (hg x).le)
  have ha_row (x) : ∑ y, a x y ≤ C.mass x := by
    calc
      ∑ y, a x y ≤ ∑ y, C.mass x * g y :=
        Finset.sum_le_sum fun y _ => min_le_left _ _
      _ = C.mass x * ∑ y, g y := (Finset.mul_sum _ _ _).symm
      _ = C.mass x := by rw [hsum, mul_one]
  let f x y := a x y + if x = y then C.mass x - ∑ z, a x z else 0
  have hf_rev (x y) : f x y = f (C.rev y) (C.rev x) := by
    have ha_rev : a x y = a (C.rev y) (C.rev x) := by
      simp only [a, C.preserve, hrev, min_comm]
    by_cases h : x = y
    · subst y
      have hsum_rev : ∑ z, a (C.rev x) z = ∑ z, a x z := by
        refine Fintype.sum_equiv C.rev _ _ fun z => ?_
        simp only [a, C.preserve, hrev]
      simp only [f, ite_true, C.preserve, ha_rev, hsum_rev]
    · have h' : C.rev y ≠ C.rev x := fun he => h (C.rev.injective he.symm)
      simp only [f, ite_eq_right h, ite_eq_right h', add_zero, ha_rev]
  refine C.withKernel ⟨fun x y => f x y / C.mass x, ?_, ?_⟩ ?_
  · intro x y
    apply div_nonneg _ (C.pos x).le
    apply add_nonneg (ha_nonneg x y)
    split
    · exact sub_nonneg.mpr (ha_row x)
    · exact le_rfl
  · intro x
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (C.pos x).ne']
    simp [f, Finset.sum_add_distrib]
  · intro x y
    change C.mass x * (f x y / C.mass x) = C.mass y * (f (C.rev y) (C.rev x) / C.mass (C.rev y))
    rw [C.preserve, mul_div_cancel₀ _ (C.pos x).ne', mul_div_cancel₀ _ (C.pos y).ne', hf_rev]

/-- Independence Metropolis–Hastings with a `rev`-invariant proposal also
satisfies ordinary detailed balance. -/
theorem independenceMH_reversible (g : α → ℝ) (hg : ∀ x, 0 < g x)
    (hsum : ∑ x, g x = 1) (hrev : ∀ x, g (C.rev x) = g x) (x y : α) :
    C.mass x * (C.independenceMH g hg hsum hrev).kernel.step x y =
      C.mass y * (C.independenceMH g hg hsum hrev).kernel.step y x := by
  classical
  change C.mass x * (_ / C.mass x) = C.mass y * (_ / C.mass y)
  rw [mul_div_cancel₀ _ (C.pos x).ne', mul_div_cancel₀ _ (C.pos y).ne']
  by_cases h : x = y
  · subst y; rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero, min_comm]

/-- Uniform one-step Doeblin minorization: when the target-to-proposal ratio is
bounded by `M`, every transition probability is at least `(1 / M) * C.mass y`. -/
theorem independenceMH_minorization (g : α → ℝ) (hg : ∀ x, 0 < g x)
    (hsum : ∑ x, g x = 1) (hrev : ∀ x, g (C.rev x) = g x)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ x, C.mass x ≤ M * g x) (x y : α) :
    (1 / M) * C.mass y ≤ (C.independenceMH g hg hsum hrev).kernel.step x y := by
  classical
  have hmin : (1 / M) * C.mass x * C.mass y ≤ min (C.mass x * g y) (C.mass y * g x) := by
    apply le_min
    · have hy : (1 / M) * C.mass y ≤ g y := by
        rw [one_div_mul_eq_div, div_le_iff₀ hM, mul_comm]; exact hbound y
      calc
        (1 / M) * C.mass x * C.mass y = C.mass x * ((1 / M) * C.mass y) := by ring
        _ ≤ C.mass x * g y := mul_le_mul_of_nonneg_left hy (C.pos x).le
    · have hx : (1 / M) * C.mass x ≤ g x := by
        rw [one_div_mul_eq_div, div_le_iff₀ hM, mul_comm]; exact hbound x
      calc
        (1 / M) * C.mass x * C.mass y = C.mass y * ((1 / M) * C.mass x) := by ring
        _ ≤ C.mass y * g x := mul_le_mul_of_nonneg_left hx (C.pos y).le
  have hrow : ∑ z, min (C.mass x * g z) (C.mass z * g x) ≤ C.mass x := by
    calc
      ∑ z, min (C.mass x * g z) (C.mass z * g x) ≤ ∑ z, C.mass x * g z :=
        Finset.sum_le_sum fun z _ => min_le_left _ _
      _ = C.mass x * ∑ z, g z := (Finset.mul_sum _ _ _).symm
      _ = C.mass x := by rw [hsum, mul_one]
  change (1 / M) * C.mass y ≤
    (min (C.mass x * g y) (C.mass y * g x) +
      if x = y then C.mass x - ∑ z, min (C.mass x * g z) (C.mass z * g x) else 0) / C.mass x
  rw [le_div_iff₀ (C.pos x)]
  have hdiag : 0 ≤ if x = y then C.mass x - ∑ z, min (C.mass x * g z) (C.mass z * g x) else 0 := by
    split
    · exact sub_nonneg.mpr hrow
    · exact le_rfl
  calc
    (1 / M) * C.mass y * C.mass x = (1 / M) * C.mass x * C.mass y := by ring
    _ ≤ min (C.mass x * g y) (C.mass y * g x) := hmin
    _ ≤ min (C.mass x * g y) (C.mass y * g x) +
        if x = y then C.mass x - ∑ z, min (C.mass x * g z) (C.mass z * g x) else 0 :=
      le_add_of_nonneg_right hdiag

/-- Mix a skew-reversible chain with a `rev`-invariant independence-MH jump at
probability `w ∈ [0, 1]`, preserving skew detailed balance. -/
noncomputable def mixIndependenceMH (g : α → ℝ) (hg : ∀ x, 0 < g x)
    (hsum : ∑ x, g x = 1) (hrev : ∀ x, g (C.rev x) = g x)
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) : SkewReversibleChain α :=
  C.mix (C.independenceMH g hg hsum hrev).kernel
    (C.independenceMH g hg hsum hrev).balance w hw hw1

theorem mixIndependenceMH_minorization (g : α → ℝ) (hg : ∀ x, 0 < g x)
    (hsum : ∑ x, g x = 1) (hrev : ∀ x, g (C.rev x) = g x)
    {w M : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 < M)
    (hbound : ∀ x, C.mass x ≤ M * g x) (x y : α) :
    (w / M) * C.mass y ≤ (C.mixIndependenceMH g hg hsum hrev w hw hw1).kernel.step x y := by
  change (w / M) * C.mass y ≤
    (1 - w) * C.kernel.step x y + w * (C.independenceMH g hg hsum hrev).kernel.step x y
  have h1 : 0 ≤ (1 - w) * C.kernel.step x y :=
    mul_nonneg (sub_nonneg.mpr hw1) (C.kernel.nonneg x y)
  have h2 := mul_le_mul_of_nonneg_left
    (C.independenceMH_minorization g hg hsum hrev hM hbound x y) hw
  calc
    (w / M) * C.mass y = w * ((1 / M) * C.mass y) := by ring
    _ ≤ w * (C.independenceMH g hg hsum hrev).kernel.step x y := h2
    _ ≤ (1 - w) * C.kernel.step x y + w * (C.independenceMH g hg hsum hrev).kernel.step x y :=
      le_add_of_nonneg_left h1

end SkewReversibleChain

namespace ReversibleChain

variable (T : ReversibleChain α)

/-- Lift a vertex proposal `p` to a reversal-invariant distribution on positive
directed edges by proposing an endpoint from `p`, drawing a local neighbor via
`T.kernel`, and orienting the edge with a fair coin. -/
noncomputable def symmEdgeProposal (p : α → ℝ) (e : T.PositiveEdge) : ℝ :=
  (p e.val.1 * T.kernel e.val.1 e.val.2 + p e.val.2 * T.kernel e.val.2 e.val.1) / 2

theorem symmEdgeProposal_pos {p : α → ℝ} (hp : ∀ x, 0 < p x) (e : T.PositiveEdge) :
    0 < T.symmEdgeProposal p e := by
  have hk1 : 0 < T.kernel e.val.1 e.val.2 := div_pos e.property (T.mass_pos _)
  have hk2 : 0 < T.kernel e.val.2 e.val.1 := by
    rw [kernel, T.flow_symm]
    exact div_pos e.property (T.mass_pos _)
  unfold symmEdgeProposal
  exact div_pos (add_pos (mul_pos (hp _) hk1) (mul_pos (hp _) hk2)) (by norm_num)

theorem symmEdgeProposal_rev (p : α → ℝ) (e : T.PositiveEdge) :
    T.symmEdgeProposal p (T.reverseEdge e) = T.symmEdgeProposal p e := by
  simp only [symmEdgeProposal, reverseEdge, Prod.fst_swap, Prod.snd_swap, add_comm]

theorem symmEdgeProposal_sum {p : α → ℝ} (hsum : ∑ x, p x = 1) :
    ∑ e : T.PositiveEdge, T.symmEdgeProposal p e = 1 := by
  classical
  have hdir : ∑ e : T.PositiveEdge, p e.val.1 * T.kernel e.val.1 e.val.2 = 1 := by
    have hsub : ∑ e : T.PositiveEdge, p e.val.1 * T.kernel e.val.1 e.val.2 =
        ∑ xy : α × α, p xy.1 * T.kernel xy.1 xy.2 := by
      have h1 : (∑ e : T.PositiveEdge, p e.val.1 * T.kernel e.val.1 e.val.2) =
          ∑ xy ∈ Finset.univ.filter (fun xy : α × α => 0 < T.flow xy.1 xy.2),
            p xy.1 * T.kernel xy.1 xy.2 := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun xy : α × α => 0 < T.flow xy.1 xy.2))
          (fun xy => by simp) (fun xy => p xy.1 * T.kernel xy.1 xy.2)
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun xy _ hnot => ?_
      have hzero : T.flow xy.1 xy.2 = 0 :=
        le_antisymm (not_lt.mp (by simpa using hnot)) (T.flow_nonneg _ _)
      simp [kernel, hzero]
    rw [hsub, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, T.kernel_sum, mul_one, hsum]
  have hrev : ∑ e : T.PositiveEdge, p e.val.2 * T.kernel e.val.2 e.val.1 = 1 := by
    let revEquiv : T.PositiveEdge ≃ T.PositiveEdge :=
      ⟨T.reverseEdge, T.reverseEdge, T.reverseEdge_reverseEdge, T.reverseEdge_reverseEdge⟩
    have := Equiv.sum_comp revEquiv (fun e : T.PositiveEdge => p e.val.1 * T.kernel e.val.1 e.val.2)
    simpa [revEquiv, reverseEdge] using this.trans hdir
  unfold symmEdgeProposal
  rw [← Finset.sum_div, Finset.sum_add_distrib, hdir, hrev]
  norm_num

/-- A vertex importance-ratio bound `T.mass x ≤ M * p x` transfers without loss
to the symmetrized edge proposal: `T.edgeFlowMass e ≤ M * T.symmEdgeProposal p e`. -/
theorem symmEdgeProposal_ratio_le {p : α → ℝ} {M : ℝ}
    (hbound : ∀ x, T.mass x ≤ M * p x) (e : T.PositiveEdge) :
    T.edgeFlowMass e ≤ M * T.symmEdgeProposal p e := by
  have h1 : T.flow e.val.1 e.val.2 ≤ M * (p e.val.1 * T.kernel e.val.1 e.val.2) := by
    rw [← T.mass_mul_kernel]
    calc
      T.mass e.val.1 * T.kernel e.val.1 e.val.2 ≤
          (M * p e.val.1) * T.kernel e.val.1 e.val.2 :=
        mul_le_mul_of_nonneg_right (hbound e.val.1) (T.kernel_nonneg _ _)
      _ = M * (p e.val.1 * T.kernel e.val.1 e.val.2) := by ring
  have h2 : T.flow e.val.1 e.val.2 ≤ M * (p e.val.2 * T.kernel e.val.2 e.val.1) := by
    rw [T.flow_symm, ← T.mass_mul_kernel]
    calc
      T.mass e.val.2 * T.kernel e.val.2 e.val.1 ≤
          (M * p e.val.2) * T.kernel e.val.2 e.val.1 :=
        mul_le_mul_of_nonneg_right (hbound e.val.2) (T.kernel_nonneg _ _)
      _ = M * (p e.val.2 * T.kernel e.val.2 e.val.1) := by ring
  change T.flow e.val.1 e.val.2 ≤ M * ((p e.val.1 * T.kernel e.val.1 e.val.2 +
    p e.val.2 * T.kernel e.val.2 e.val.1) / 2)
  linarith

/-- Hybrid skew-balanced non-backtracking walk mixed with global angelic
independence-MH proposals at probability `w ∈ [0, 1]`. -/
noncomputable def angelicNonBacktracking (p : α → ℝ) (hp : ∀ x, 0 < p x)
    (hsum : ∑ x, p x = 1) (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    SkewReversibleChain T.PositiveEdge :=
  T.skewEdge.mixIndependenceMH (T.symmEdgeProposal p)
    (T.symmEdgeProposal_pos hp) (T.symmEdgeProposal_sum hsum)
    (T.symmEdgeProposal_rev p) w hw hw1

/-- One-step class-jump minorization for the hybrid angelic non-backtracking
chain: from any directed edge `e`, the probability of landing in semantic class
`c` in one step is at least `(w / M) * (T.quotient q hq).mass c`. -/
theorem angelicNonBacktracking_class_minorization (q : α → β) (hq : Function.Surjective q)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    {w M : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 < M)
    (hbound : ∀ x, T.mass x ≤ M * p x) (e : T.PositiveEdge) (c : β) :
    (w / M) * (T.quotient q hq).mass c ≤
      sumFiber (q ∘ T.edgeTarget) ((T.angelicNonBacktracking p hp hsum w hw hw1).kernel.step e) c := by
  classical
  have hmin : ∀ e' : T.PositiveEdge,
      (w / M) * T.edgeFlowMass e' ≤ (T.angelicNonBacktracking p hp hsum w hw hw1).kernel.step e e' :=
    fun e' => T.skewEdge.mixIndependenceMH_minorization (T.symmEdgeProposal p)
      (T.symmEdgeProposal_pos hp) (T.symmEdgeProposal_sum hsum) (T.symmEdgeProposal_rev p)
      hw hw1 hM (T.symmEdgeProposal_ratio_le hbound) e e'
  have hmass : sumFiber (q ∘ T.edgeTarget) T.edgeFlowMass c = (T.quotient q hq).mass c := by
    have h1 : sumFiber (q ∘ T.edgeTarget) T.edgeFlowMass c =
        sumFiber q (sumFiber T.edgeTarget T.edgeFlowMass) c := by
      calc
        sumFiber (q ∘ T.edgeTarget) T.edgeFlowMass c =
            ∑ e' : T.PositiveEdge, T.edgeFlowMass e' * (if q (T.edgeTarget e') = c then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sumFiber, Function.comp_apply]
        _ = ∑ x : α, sumFiber T.edgeTarget T.edgeFlowMass x * (if q x = c then 1 else 0) :=
          (sumFiber_mul T.edgeTarget T.edgeFlowMass (fun x => if q x = c then 1 else 0)).symm
        _ = sumFiber q (sumFiber T.edgeTarget T.edgeFlowMass) c := by
          simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sumFiber]
    rw [h1]
    change ∑ x ∈ Finset.univ.filter (fun x => q x = c), sumFiber T.edgeTarget T.edgeFlowMass x =
      ∑ x ∈ Finset.univ.filter (fun x => q x = c), T.mass x
    exact Finset.sum_congr rfl fun x _ => T.sum_edgeFlowMass_target x
  rw [← hmass]
  unfold sumFiber
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e' _ => hmin e'

end ReversibleChain

end Hstar
