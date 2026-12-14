module

public import Hstar.Diffusion.CompressionSeparation
public import Hstar.Markov.NonBacktracking
public import Hstar.Markov.StationarySums
import Hstar.Markov.NonBacktrackingVariance
import Hstar.Diffusion.BehavioralDepth
import Hstar.Diffusion.BehavioralSearch

/-!
# Non-backtracking leaf-edit walks with compression-oracle refresh

This module connects the general non-backtracking + lifted refresh framework in
`Hstar/Markov/NonBacktracking.lean` to PCFG leaf-edit diffusion on finite SKJ
syntax slices, addressing Conjecture C4 from `doc/fiber-entropy-conjectures.md`:

1. **Syntactic renormalization on arbitrary finite PCFG slices**
   (`GrammarWeights.leafWalk_tilt_nonBacktrackingRefresh_renormalization`):
   For any grammar `G`, finite syntax slice `read : α ↪ Term`, semantic quotient
   `q : α → β`, class-dependent loss `loss : β → ℝ`, and refresh rate `r ∈ (0, 1)`,
   the tilted lifted non-backtracking + refresh kernel preserves the exact
   posterior edge-flow law (vertex marginal `T.mass`, class marginal
   `((G.leafWalk read).quotient q hq).tilt loss`), never increases relative
   entropy, and achieves two-step class transition probability at least
   `r * (1 - r) * Q_tilt.kernel (q v) c` from *every* directed edge `(u, v)`,
   independently of the current representative and fiber degeneracy.
2. **Neutral-payload trapping cancelled on the `K K u` family**
   (`nbRefresh_vs_local_separation`, `nbRefreshWalk_survival_le`,
   `tiltedNbRefreshWalk_survival_le`):
   On the finite syntax family `CompressionExample.State n` (`K K (payload n i)`),
   the compact portal `K = compactStart n` has exact degree `2` in `localWalk n`
   and `tiltedLocal n beta` (`0 ≤ beta`), so `nonBacktrackingKernel` crosses
   deterministically from `(K, K)` to `(K, S)` with probability `1` (zero
   backtracking, twice the reversible crossing rate `1 / 2`). Combining with
   rate-`1/2` class-conditional edge refresh gives uniform geometric survival
   `≤ (39 / 40)^k` in `2 * k` steps from *any* starting edge (including bloated
   `K K (payload n 0)` starts) for every `n` and every `beta ≥ 0`, while
   preserving the exact (tilted) posterior law—in sharp contrast to the
   exponentially small `(t + 1) * exp(beta) * 2^(-n)` local hitting bound.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion

/-! ### 1. Syntactic renormalization on general finite PCFG slices -/

namespace GrammarWeights

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

/-- Long-run variance comparison on the class-tilted quotient of a finite
grammar slice. Both walks here run on the quotient without refresh. -/
theorem leafWalk_tilt_quotient_variance_le (G : GrammarWeights)
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (loss f : β → ℝ) (v : ℝ) :
    let T := ((G.leafWalk read).quotient q hq).tilt loss
    (OracleKernel.ofReversible T).HasVarianceRate T.mass f v →
      ∃ w, T.nonBacktrackingKernel.HasVarianceRate T.edgeFlowMass (f ∘ T.edgeTarget) w ∧
        w ≤ v := by
  intro T hv
  obtain ⟨w, _, hw, _, _, hle⟩ := T.nonBacktracking_variance_le f hv
  exact ⟨w, hw, hle⟩

/-- **Syntactic renormalization for tilted finite PCFG leaf-edit walks:**
Composing weighted non-backtracking leaf-edit steps with class-conditional
edge refresh at rate `r ∈ (0, 1)` on `T = (G.leafWalk read).tilt (loss ∘ q)`:
1. preserves the exact tilted edge-flow law `T.edgeFlowMass`, whose vertex
   marginal is the exact posterior `T.mass` and whose class marginal is the
   tilted quotient posterior `((G.leafWalk read).quotient q hq).tilt loss`;
2. never increases relative entropy against `T.edgeLift`;
3. recovers at least `r * (1 - r)` times the tilted quotient transition
   probability in two steps from *any* directed edge, independent of the
   current representative or fiber degeneracy;
4. pairs with uniform within-fiber spectral gap `≥ r` for the reversible
   refresh chain `T.withRefresh q hq r`. -/
theorem leafWalk_tilt_nonBacktrackingRefresh_renormalization (G : GrammarWeights)
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (loss : β → ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    let T := (G.leafWalk read).tilt (loss ∘ q)
    let D := T.nonBacktrackingRefreshKernel q hq r hr.le hr₁.le
    D.IsStationary T.edgeFlowMass ∧
      (∀ x : α, ReversibleChain.sumFiber T.edgeTarget T.edgeFlowMass x = T.mass x) ∧
      (∀ b : β, ReversibleChain.sumFiber (q ∘ T.edgeTarget) T.edgeFlowMass b =
        (((G.leafWalk read).quotient q hq).tilt loss).mass b) ∧
      (∀ f : T.PositiveEdge → ℝ, (∀ e, 0 ≤ f e) →
        T.edgeLift.densityEntropy (D.densityStep T.edgeLift f) ≤ T.edgeLift.densityEntropy f) ∧
      (∀ (e₁ : T.PositiveEdge) (c : β),
        r * (1 - r) * (((G.leafWalk read).quotient q hq).tilt loss).kernel (q e₁.val.2) c ≤
          ∑ e₂ : T.PositiveEdge, D.step e₁ e₂ *
            ReversibleChain.sumFiber (q ∘ T.edgeTarget) (D.step e₂) c) ∧
      ((r : EReal) ≤ (T.withRefresh q hq r hr.le hr₁.le).fiberGap q hq) := by
  intro T D
  have hstat := (G.leafWalk read).tilt_nonBacktrackingRefreshKernel_stationary q hq loss r hr.le hr₁.le
  refine ⟨hstat.1, hstat.2.1, hstat.2.2,
    fun f hf => T.nonBacktrackingRefreshKernel_densityEntropy_le q hq r hr.le hr₁.le f hf,
    fun e₁ c => ?_, T.le_fiberGap_withRefresh q hq r hr.le hr₁.le⟩
  have htwo := T.nonBacktrackingRefreshKernel_twoStep_class_ge q hq r hr.le hr₁.le e₁ c
  rwa [(G.leafWalk read).quotient_tilt q hq loss] at htwo

end GrammarWeights

/-! ### 2. Cancelling neutral-payload trapping on the `K K u` family -/

namespace NonBacktrackingExample

open Hstar.Diffusion.CompressionExample
open Hstar.ReversibleChain

/-- Non-backtracking + rate-`1/2` class-conditional edge refresh on `CompressionExample.localWalk n`. -/
noncomputable def nbRefreshWalk (n : ℕ) :
    OracleKernel (localWalk n).PositiveEdge :=
  (localWalk n).nonBacktrackingRefreshKernel (classOf n) (classOf_surjective n)
    (1 / 2) (by norm_num) (by norm_num)

/-- Tilted non-backtracking + rate-`1/2` class-conditional edge refresh on
`CompressionExample.tiltedLocal n beta`. -/
noncomputable def tiltedNbRefreshWalk (n : ℕ) (beta : ℝ) :
    OracleKernel (tiltedLocal n beta).PositiveEdge :=
  (tiltedLocal n beta).nonBacktrackingRefreshKernel (classOf n) (classOf_surjective n)
    (1 / 2) (by norm_num) (by norm_num)

/-- Lifted target edges arriving in `CompressionExample.goal n`. -/
noncomputable def liftedGoal (n : ℕ) : Finset (localWalk n).PositiveEdge := by
  classical
  exact Finset.univ.filter fun e => e.val.2 ∈ goal n

/-- Lifted target edges for the tilted chain `tiltedLocal n beta`. -/
noncomputable def tiltedLiftedGoal (n : ℕ) (beta : ℝ) :
    Finset (tiltedLocal n beta).PositiveEdge := by
  classical
  exact Finset.univ.filter fun e => e.val.2 ∈ goal n

/-- Exact stationarity of `nbRefreshWalk n` for `(localWalk n).edgeFlowMass`. -/
theorem nbRefreshWalk_stationary (n : ℕ) :
    (nbRefreshWalk n).IsStationary (localWalk n).edgeFlowMass ∧
      ∀ x : State n, sumFiber (localWalk n).edgeTarget (localWalk n).edgeFlowMass x =
        (localWalk n).mass x :=
  ⟨(localWalk n).nonBacktrackingRefreshKernel_stationary _ _ _ _ _,
   fun x => (localWalk n).sum_edgeFlowMass_target x⟩

/-- Exact stationarity of `tiltedNbRefreshWalk n beta` for `(tiltedLocal n beta).edgeFlowMass`. -/
theorem tiltedNbRefreshWalk_stationary (n : ℕ) (beta : ℝ) :
    (tiltedNbRefreshWalk n beta).IsStationary (tiltedLocal n beta).edgeFlowMass ∧
      ∀ x : State n, sumFiber (tiltedLocal n beta).edgeTarget
        (tiltedLocal n beta).edgeFlowMass x = (tiltedLocal n beta).mass x :=
  ⟨(tiltedLocal n beta).nonBacktrackingRefreshKernel_stationary _ _ _ _ _,
   fun x => (tiltedLocal n beta).sum_edgeFlowMass_target x⟩

private theorem compactStart_ne_compactGoal (n : ℕ) : compactStart n ≠ compactGoal n :=
  fun h => compactStart_not_mem n (h ▸ compactGoal_mem n)

private theorem local_compact_kernel_ne (n : ℕ) {y : State n}
    (hne : compactStart n ≠ y) :
    (localWalk n).kernel (compactStart n) y =
      if y = compactGoal n then 1 / 2 else 0 := by
  by_cases hy : y = compactGoal n
  · subst hy
    rw [ite_eq_left rfl]
    have edit : (read n (compactStart n)).SingleLeafEdit (read n (compactGoal n)) := by
      change Term.k.SingleLeafEdit Term.s
      exact .leaf ⟨trivial, trivial, by decide⟩
    have prop : leafProposal (read n) (compactStart n) (compactGoal n) = 1 / 2 := by
      rw [leafProposal, ite_eq_left (Term.mem_leafNeighbors.mpr edit)]
      norm_num [CompressionExample.read, compactStart, Term.leafChoices, Term.appCount]
    rw [ReversibleChain.kernel, localWalk, grammar.leafWalk_flow_ne _ hne, prop,
      GrammarWeights.leafWalk_mass]
    have same : grammar.mass (read n) (compactStart n) = grammar.mass (read n) (compactGoal n) := rfl
    rw [← same, min_self, mul_comm, mul_div_cancel_right₀ _ (grammar.mass_pos (read n) _).ne']
  · rw [ite_eq_right hy]
    have hnot : read n y ∉ (read n (compactStart n)).leafNeighbors := by
      intro hmem
      have edit := Term.mem_leafNeighbors.mp hmem
      have happ : (read n y).appCount = 0 :=
        (Term.appCount_eq_of_singleLeafEdit edit).symm
      have member : read n y ∈ terms n := y.property
      rcases Finset.mem_union.mp member with ha | hb
      · rcases Finset.mem_insert.mp ha with hk | himg
        · exact hne (Subtype.ext hk.symm)
        · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp himg
          have hsz := pending_size n i
          rw [eq] at hsz
          omega
      · rcases Finset.mem_insert.mp hb with hs | hlg
        · exact hy (Subtype.ext hs)
        · have eq := Finset.mem_singleton.mp hlg
          have hsz := largeTarget_size n
          rw [← eq] at hsz
          omega
    rw [ReversibleChain.kernel, localWalk, grammar.leafWalk_flow_ne _ hne, leafProposal,
      ite_eq_right hnot, mul_zero, zero_div]

private theorem local_compact_kernel (n : ℕ) (y : State n) :
    (localWalk n).kernel (compactStart n) y =
      if y = compactStart n ∨ y = compactGoal n then 1 / 2 else 0 := by
  by_cases hself : y = compactStart n
  · subst hself
    rw [ite_eq_left (Or.inl rfl)]
    have hsplit := Finset.sum_erase_add (s := Finset.univ)
      ((localWalk n).kernel (compactStart n)) (Finset.mem_univ (compactStart n))
    rw [(localWalk n).kernel_sum] at hsplit
    have hoff : ∑ z ∈ Finset.univ.erase (compactStart n),
        (localWalk n).kernel (compactStart n) z = 1 / 2 := by
      rw [Finset.sum_eq_single (compactGoal n)]
      · rw [local_compact_kernel_ne n (compactStart_ne_compactGoal n), ite_eq_left rfl]
      · intro z hz hzg
        have hne : compactStart n ≠ z := (Finset.mem_erase.mp hz).1.symm
        rw [local_compact_kernel_ne n hne, ite_eq_right hzg]
      · intro hnotmem
        exact (hnotmem (Finset.mem_erase.mpr
          ⟨(compactStart_ne_compactGoal n).symm, Finset.mem_univ _⟩)).elim
    linarith
  · by_cases hgoal : y = compactGoal n
    · rw [ite_eq_left (Or.inr hgoal), local_compact_kernel_ne n (Ne.symm hself), ite_eq_left hgoal]
    · rw [ite_eq_right (by tauto), local_compact_kernel_ne n (Ne.symm hself), ite_eq_right hgoal]

private theorem tilted_compact_kernel (n : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta) (y : State n) :
    (tiltedLocal n beta).kernel (compactStart n) y =
      (localWalk n).kernel (compactStart n) y := by
  have hoff : ∀ z, compactStart n ≠ z →
      (tiltedLocal n beta).kernel (compactStart n) z =
        (localWalk n).kernel (compactStart n) z := by
    intro z hne
    apply (localWalk n).tilt_kernel_eq_of_loss_le (targetLoss n beta) hne
    unfold targetLoss
    rw [ite_eq_right (compactStart_not_mem n)]
    split_ifs
    · exact hbeta
    · exact le_rfl
  by_cases hself : y = compactStart n
  · subst hself
    have h1 := Finset.sum_erase_add (s := Finset.univ)
      ((tiltedLocal n beta).kernel (compactStart n)) (Finset.mem_univ (compactStart n))
    have h2 := Finset.sum_erase_add (s := Finset.univ)
      ((localWalk n).kernel (compactStart n)) (Finset.mem_univ (compactStart n))
    rw [(tiltedLocal n beta).kernel_sum] at h1
    rw [(localWalk n).kernel_sum] at h2
    have heq : ∑ z ∈ Finset.univ.erase (compactStart n),
        (tiltedLocal n beta).kernel (compactStart n) z =
        ∑ z ∈ Finset.univ.erase (compactStart n),
        (localWalk n).kernel (compactStart n) z :=
      Finset.sum_congr rfl fun z hz => hoff z (Finset.mem_erase.mp hz).1.symm
    linarith
  · exact hoff y (Ne.symm hself)

private theorem partition_le_five (n : ℕ) : grammar.partition (read n) ≤ 5 := by
  have fits (x : State n) : (read n x).appCount ≤ n + 2 := by
    have member : read n x ∈ terms n := x.property
    rcases Finset.mem_union.mp member with hx | hx
    · rcases Finset.mem_insert.mp hx with he | he
      · simp [he, Term.appCount]
      · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp he
        rw [← eq, pending_size]
    · rcases Finset.mem_insert.mp hx with he | he
      · simp [he, Term.appCount]
      · rw [Finset.mem_singleton.mp he, largeTarget_size]
  have eq : grammar.partition (read n) = ∑ t ∈ terms n, grammar.weight t := by
    unfold GrammarWeights.partition
    symm
    exact Finset.sum_subtype (terms n) (fun _ => Iff.rfl) _
  rw [eq]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Term.depthTerms (n + 2))
    (fun t ht => Term.mem_depthTerms.mpr (t.depth_le_appCount.trans (fits ⟨t, ht⟩)))
    (fun y _ _ => (grammar.weight_pos y).le)).trans ?_
  exact (grammar.depthPartition_le (by norm_num [grammar, GrammarWeights.leafWeight]) _).trans_eq
    (by norm_num [grammar, GrammarWeights.leafWeight])

/-- Self-loop edge `(K, K)` at the compact start representative in `localWalk n`. -/
noncomputable def compactSelfEdge (n : ℕ) : (localWalk n).PositiveEdge :=
  ⟨(compactStart n, compactStart n), by
    rw [← (localWalk n).mass_mul_kernel, local_compact_kernel, ite_eq_left (Or.inl rfl)]
    exact mul_pos ((localWalk n).mass_pos _) (by norm_num)⟩

/-- Portal-crossing edge `(K, S)` from the compact start to the compact goal in `localWalk n`. -/
noncomputable def compactCrossEdge (n : ℕ) : (localWalk n).PositiveEdge :=
  ⟨(compactStart n, compactGoal n), by
    rw [← (localWalk n).mass_mul_kernel, local_compact_kernel, ite_eq_left (Or.inr rfl)]
    exact mul_pos ((localWalk n).mass_pos _) (by norm_num)⟩

/-- At the compact portal `K`, `nonBacktrackingKernel` transitions deterministically from
`(K, K)` to `(K, S)` with probability `1` (zero backtracking, twice the reversible rate). -/
theorem localWalk_nonBacktracking_compact_step (n : ℕ) :
    (localWalk n).nonBacktrackingKernel.step (compactSelfEdge n) (compactCrossEdge n) = 1 := by
  have hunif : ∀ w : State n,
      (localWalk n).kernel (compactSelfEdge n).val.2 w = 0 ∨
      (localWalk n).kernel (compactSelfEdge n).val.2 w = ((2 : ℕ) : ℝ)⁻¹ := by
    intro w
    dsimp only [compactSelfEdge]
    rw [local_compact_kernel]
    split_ifs <;> norm_num
  rw [(localWalk n).nonBacktrackingKernel_eq_hashimoto_div (d := 2) le_rfl _ _ hunif]
  have hne : compactStart n ≠ compactGoal n := compactStart_ne_compactGoal n
  simp [hashimoto, compactSelfEdge, compactCrossEdge, hne]
  norm_num

/-- Self-loop edge `(K, K)` in `tiltedLocal n beta` (`0 ≤ beta`). -/
noncomputable def tiltedCompactSelfEdge (n : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    (tiltedLocal n beta).PositiveEdge :=
  ⟨(compactStart n, compactStart n), by
    rw [← (tiltedLocal n beta).mass_mul_kernel, tilted_compact_kernel n hbeta,
      local_compact_kernel, ite_eq_left (Or.inl rfl)]
    exact mul_pos ((tiltedLocal n beta).mass_pos _) (by norm_num)⟩

/-- Portal-crossing edge `(K, S)` in `tiltedLocal n beta` (`0 ≤ beta`). -/
noncomputable def tiltedCompactCrossEdge (n : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    (tiltedLocal n beta).PositiveEdge :=
  ⟨(compactStart n, compactGoal n), by
    rw [← (tiltedLocal n beta).mass_mul_kernel, tilted_compact_kernel n hbeta,
      local_compact_kernel, ite_eq_left (Or.inr rfl)]
    exact mul_pos ((tiltedLocal n beta).mass_pos _) (by norm_num)⟩

/-- Deterministic portal crossing at `K` persists under any nonnegative target penalty `beta`. -/
theorem tiltedLocal_nonBacktracking_compact_step (n : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    (tiltedLocal n beta).nonBacktrackingKernel.step
      (tiltedCompactSelfEdge n hbeta) (tiltedCompactCrossEdge n hbeta) = 1 := by
  have hunif : ∀ w : State n,
      (tiltedLocal n beta).kernel (tiltedCompactSelfEdge n hbeta).val.2 w = 0 ∨
      (tiltedLocal n beta).kernel (tiltedCompactSelfEdge n hbeta).val.2 w = ((2 : ℕ) : ℝ)⁻¹ := by
    intro w
    dsimp only [tiltedCompactSelfEdge]
    rw [tilted_compact_kernel n hbeta, local_compact_kernel]
    split_ifs <;> norm_num
  rw [(tiltedLocal n beta).nonBacktrackingKernel_eq_hashimoto_div (d := 2) le_rfl _ _ hunif]
  have hne : compactStart n ≠ compactGoal n := compactStart_ne_compactGoal n
  simp [hashimoto, tiltedCompactSelfEdge, tiltedCompactCrossEdge, hne]
  norm_num

private theorem nbRefreshWalk_hitBy_two (n : ℕ) (e : (localWalk n).PositiveEdge) :
    1 / 40 ≤ (open Classical in (nbRefreshWalk n).hitBy (liftedGoal n) 2 e) := by
  classical
  by_cases he : e ∈ liftedGoal n
  · rw [(nbRefreshWalk n).hitBy_eq_one (liftedGoal n) he]
    norm_num
  have hnot : e.val.2 ∉ goal n := by
    intro h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hcls : classOf n e.val.2 = classOf n (compactStart n) :=
    (decide_eq_false hnot).trans (decide_eq_false (compactStart_not_mem n)).symm
  have hmass : 1 / 5 ≤ (localWalk n).mass (compactStart n) := by
    change 1 / 5 ≤ 1 / grammar.partition (read n)
    exact div_le_div_of_nonneg_left (by norm_num) (grammar.partition_pos _) (partition_le_five n)
  have hflow_self : 1 / 10 ≤ (localWalk n).edgeFlowMass (compactSelfEdge n) := by
    change 1 / 10 ≤ (localWalk n).flow (compactStart n) (compactStart n)
    rw [← (localWalk n).mass_mul_kernel, local_compact_kernel, ite_eq_left (Or.inl rfl)]
    linarith
  have hq_le : ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) ≤ 1 := by
    rw [← ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_sum]
    exact Finset.single_le_sum
      (fun b _ => (((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_pos b).le)
      (Finset.mem_univ _)
  have href : 1 / 10 ≤ ((localWalk n).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
      e (compactSelfEdge n) := by
    have hstep_eq : ((localWalk n).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
        e (compactSelfEdge n) =
        (localWalk n).edgeFlowMass (compactSelfEdge n) /
          ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) := by
      simp [edgeRefreshKernel, compactSelfEdge, hcls]
    rw [hstep_eq]
    exact hflow_self.trans ((le_div_iff₀
      (((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_pos _)).mpr
      (mul_le_of_le_one_right ((localWalk n).edgeFlowMass_pos _).le hq_le))
  have hfirst : 1 / 20 ≤ (nbRefreshWalk n).step e (compactSelfEdge n) := by
    change 1 / 20 ≤ (1 - 1 / 2) * (localWalk n).nonBacktrackingKernel.step e (compactSelfEdge n) +
      (1 / 2) * ((localWalk n).edgeRefreshKernel (classOf n) (classOf_surjective n)).step e
        (compactSelfEdge n)
    linarith only [href, (localWalk n).nonBacktrackingKernel.nonneg e (compactSelfEdge n)]
  have hsecond : 1 / 2 ≤ (nbRefreshWalk n).step (compactSelfEdge n) (compactCrossEdge n) := by
    change 1 / 2 ≤ (1 - 1 / 2) *
      (localWalk n).nonBacktrackingKernel.step (compactSelfEdge n) (compactCrossEdge n) +
      (1 / 2) * ((localWalk n).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
        (compactSelfEdge n) (compactCrossEdge n)
    rw [localWalk_nonBacktracking_compact_step n]
    linarith only [((localWalk n).edgeRefreshKernel (classOf n) (classOf_surjective n)).nonneg
      (compactSelfEdge n) (compactCrossEdge n)]
  have hgoal_mem : compactCrossEdge n ∈ liftedGoal n := by
    simp only [liftedGoal, Finset.mem_filter, Finset.mem_univ, true_and, compactCrossEdge]
    exact compactGoal_mem n
  refine le_trans ?_ ((nbRefreshWalk n).mul_step_le_hitBy_two (liftedGoal n)
    e (compactSelfEdge n) hgoal_mem)
  have hprod := mul_le_mul hfirst hsecond (by norm_num)
    ((nbRefreshWalk n).nonneg e (compactSelfEdge n))
  norm_num at hprod
  exact hprod

/-- **Uniform geometric hitting bound for `nbRefreshWalk n`:**
For every payload length `n`, every `k`, and *every* starting edge `e` (including
bloated `K K (payload n 0)` starts), survival outside `liftedGoal n` after `2 * k`
steps is at most `(39 / 40)^k`. -/
theorem nbRefreshWalk_survival_le (n k : ℕ) (e : (localWalk n).PositiveEdge) :
    (open Classical in (nbRefreshWalk n).survival (liftedGoal n) (2 * k) e) ≤ (39 / 40 : ℝ) ^ k := by
  classical
  have hbound := (nbRefreshWalk n).survival_mul_le_geometric (liftedGoal n) 2
    (δ := 1 / 40) (by norm_num) (nbRefreshWalk_hitBy_two n) k e
  convert hbound using 2
  norm_num

private theorem tiltedNbRefreshWalk_hitBy_two (n : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta)
    (e : (tiltedLocal n beta).PositiveEdge) :
    1 / 40 ≤ (open Classical in (tiltedNbRefreshWalk n beta).hitBy (tiltedLiftedGoal n beta) 2 e) := by
  classical
  by_cases he : e ∈ tiltedLiftedGoal n beta
  · rw [(tiltedNbRefreshWalk n beta).hitBy_eq_one (tiltedLiftedGoal n beta) he]
    norm_num
  have hnot : e.val.2 ∉ goal n := by
    intro h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hcls : classOf n e.val.2 = classOf n (compactStart n) :=
    (decide_eq_false hnot).trans (decide_eq_false (compactStart_not_mem n)).symm
  -- Within the `false` class, the tilted conditional mass of `K` equals its prior conditional mass.
  have hloss_eq : targetLoss n beta = (fun b => if b then 0 else beta) ∘ classOf n := by
    funext x
    simp [targetLoss, classOf]
  have hcond_eq :
      (tiltedLocal n beta).mass (compactStart n) /
        ((tiltedLocal n beta).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) =
      (localWalk n).mass (compactStart n) /
        ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) := by
    have htr := (localWalk n).tilt_refreshKernel_eq (classOf n) (classOf_surjective n)
      (fun b => if b then 0 else beta)
    have hpt := congrFun (congrFun htr e.val.2) (compactStart n)
    simp only [refreshKernel, hcls, ite_true] at hpt
    rw [hcls]
    simpa only [tiltedLocal, hloss_eq] using hpt
  have hmass : 1 / 5 ≤ (localWalk n).mass (compactStart n) := by
    change 1 / 5 ≤ 1 / grammar.partition (read n)
    exact div_le_div_of_nonneg_left (by norm_num) (grammar.partition_pos _) (partition_le_five n)
  have hq_le : ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) ≤ 1 := by
    rw [← ((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_sum]
    exact Finset.single_le_sum
      (fun b _ => (((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_pos b).le)
      (Finset.mem_univ _)
  have hcond_ge : 1 / 5 ≤ (tiltedLocal n beta).mass (compactStart n) /
      ((tiltedLocal n beta).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) := by
    rw [hcond_eq]
    exact hmass.trans ((le_div_iff₀
      (((localWalk n).quotient (classOf n) (classOf_surjective n)).mass_pos _)).mpr
      (mul_le_of_le_one_right ((localWalk n).mass_pos _).le hq_le))
  have href : 1 / 10 ≤ ((tiltedLocal n beta).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
      e (tiltedCompactSelfEdge n hbeta) := by
    have hstep_eq : ((tiltedLocal n beta).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
        e (tiltedCompactSelfEdge n hbeta) =
        (tiltedLocal n beta).edgeFlowMass (tiltedCompactSelfEdge n hbeta) /
          ((tiltedLocal n beta).quotient (classOf n) (classOf_surjective n)).mass (classOf n e.val.2) := by
      simp [edgeRefreshKernel, tiltedCompactSelfEdge, hcls]
    rw [hstep_eq]
    have hflow_eq : (tiltedLocal n beta).edgeFlowMass (tiltedCompactSelfEdge n hbeta) =
        (tiltedLocal n beta).mass (compactStart n) * (1 / 2) := by
      change (tiltedLocal n beta).flow (compactStart n) (compactStart n) = _
      rw [← (tiltedLocal n beta).mass_mul_kernel, tilted_compact_kernel n hbeta,
        local_compact_kernel, ite_eq_left (Or.inl rfl)]
    rw [hflow_eq, mul_div_right_comm]
    linarith
  have hfirst : 1 / 20 ≤ (tiltedNbRefreshWalk n beta).step e (tiltedCompactSelfEdge n hbeta) := by
    change 1 / 20 ≤ (1 - 1 / 2) *
      (tiltedLocal n beta).nonBacktrackingKernel.step e (tiltedCompactSelfEdge n hbeta) +
      (1 / 2) * ((tiltedLocal n beta).edgeRefreshKernel (classOf n) (classOf_surjective n)).step e
        (tiltedCompactSelfEdge n hbeta)
    linarith only [href, (tiltedLocal n beta).nonBacktrackingKernel.nonneg e
      (tiltedCompactSelfEdge n hbeta)]
  have hsecond : 1 / 2 ≤ (tiltedNbRefreshWalk n beta).step
      (tiltedCompactSelfEdge n hbeta) (tiltedCompactCrossEdge n hbeta) := by
    change 1 / 2 ≤ (1 - 1 / 2) *
      (tiltedLocal n beta).nonBacktrackingKernel.step
        (tiltedCompactSelfEdge n hbeta) (tiltedCompactCrossEdge n hbeta) +
      (1 / 2) * ((tiltedLocal n beta).edgeRefreshKernel (classOf n) (classOf_surjective n)).step
        (tiltedCompactSelfEdge n hbeta) (tiltedCompactCrossEdge n hbeta)
    rw [tiltedLocal_nonBacktracking_compact_step n hbeta]
    linarith only [((tiltedLocal n beta).edgeRefreshKernel (classOf n) (classOf_surjective n)).nonneg
      (tiltedCompactSelfEdge n hbeta) (tiltedCompactCrossEdge n hbeta)]
  have hgoal_mem : tiltedCompactCrossEdge n hbeta ∈ tiltedLiftedGoal n beta := by
    simp only [tiltedLiftedGoal, Finset.mem_filter, Finset.mem_univ, true_and, tiltedCompactCrossEdge]
    exact compactGoal_mem n
  refine le_trans ?_ ((tiltedNbRefreshWalk n beta).mul_step_le_hitBy_two
    (tiltedLiftedGoal n beta) e (tiltedCompactSelfEdge n hbeta) hgoal_mem)
  have hprod := mul_le_mul hfirst hsecond (by norm_num)
    ((tiltedNbRefreshWalk n beta).nonneg e (tiltedCompactSelfEdge n hbeta))
  norm_num at hprod
  exact hprod

/-- **Uniform geometric hitting bound for the tilted non-backtracking + refresh walk:**
For every payload length `n`, every nonnegative target penalty `beta ≥ 0`, every `k`,
and *every* starting edge `e`, survival outside `tiltedLiftedGoal n beta` after `2 * k`
steps is at most `(39 / 40)^k`. -/
theorem tiltedNbRefreshWalk_survival_le (n k : ℕ) {beta : ℝ} (hbeta : 0 ≤ beta)
    (e : (tiltedLocal n beta).PositiveEdge) :
    (open Classical in (tiltedNbRefreshWalk n beta).survival (tiltedLiftedGoal n beta) (2 * k) e) ≤
      (39 / 40 : ℝ) ^ k := by
  classical
  have hbound := (tiltedNbRefreshWalk n beta).survival_mul_le_geometric (tiltedLiftedGoal n beta) 2
    (δ := 1 / 40) (by norm_num) (tiltedNbRefreshWalk_hitBy_two n hbeta) k e
  convert hbound using 2
  norm_num

/-- **Combined separation on the `K K u` neutral-payload family:**
For every payload length `n` and every penalty `beta` with `5 < Real.exp beta` (so the
posterior puts majority mass `> 1/2` on `goal n`):
1. `tiltedNbRefreshWalk n beta` preserves the exact tilted posterior flow law (whose
   vertex marginal is `(tiltedLocal n beta).mass`) and achieves uniform geometric
   survival `≤ (39 / 40)^k` in `2 * k` steps from *every* directed edge (including
   any edge at `largeStart n = K K (payload n 0)`), independent of `n`;
2. the reversible local-only posterior walk `tiltedLocal n beta` from `largeStart n`
   has finite-horizon hitting probability at most `(t + 1) * (Real.exp beta * (1 / 2)^n)`. -/
theorem nbRefresh_vs_local_separation (n : ℕ) {beta : ℝ} (strong : 5 < Real.exp beta) :
    (tiltedNbRefreshWalk n beta).IsStationary (tiltedLocal n beta).edgeFlowMass ∧
    (∀ x : State n, sumFiber (tiltedLocal n beta).edgeTarget
      (tiltedLocal n beta).edgeFlowMass x = (tiltedLocal n beta).mass x) ∧
    1 / 2 < ∑ x ∈ goal n, (tiltedLocal n beta).mass x ∧
    (∀ (k : ℕ) (e : (tiltedLocal n beta).PositiveEdge),
      (open Classical in (tiltedNbRefreshWalk n beta).survival (tiltedLiftedGoal n beta) (2 * k) e) ≤
        (39 / 40 : ℝ) ^ k) ∧
    (∀ t : ℕ, (tiltedLocal n beta).hitBy (goal n) t (largeStart n) ≤
      (t + 1 : ℝ) * (Real.exp beta * (1 / 2 : ℝ) ^ n)) := by
  have hbeta : 0 ≤ beta := by
    have h1 : (1 : ℝ) < Real.exp beta := by linarith
    exact (Real.one_lt_exp_iff.mp h1).le
  exact ⟨(tiltedNbRefreshWalk_stationary n beta).1,
    (tiltedNbRefreshWalk_stationary n beta).2,
    tiltedLocal_target_majority n strong,
    fun k e => tiltedNbRefreshWalk_survival_le n k hbeta e,
    fun t => tiltedLocal_hitBy_le n t beta⟩

end NonBacktrackingExample

end Hstar.Diffusion
