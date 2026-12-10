module

public import Hstar.Diffusion.PCFGWalk

/-!
# The grammar partition function on all finite terms

At each depth, the partition function obeys a quadratic recurrence.
The interval bounded by twice the sum of leaf weights is invariant under
that recurrence, including at the critical parameter.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators

namespace Hstar.Term

/-- All terms of binary-tree height at most `n`, with leaves at height zero. -/
def depthTerms : ℕ → Finset Term
  | 0 => {.s, .k, .j}
  | n + 1 => {.s, .k, .j} ∪ ((depthTerms n ×ˢ depthTerms n).map
      ⟨fun p => .app p.1 p.2, fun _ _ eq => Prod.ext (Term.app.inj eq).1 (Term.app.inj eq).2⟩)

def depth : Term → ℕ
  | .s | .k | .j => 0
  | .app f x => max (depth f) (depth x) + 1

theorem mem_depthTerms {t : Term} {n : ℕ} : t ∈ depthTerms n ↔ t.depth ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> simp [depthTerms, depth]
  | succ n ih =>
    cases t with
    | s | k | j => simp [depthTerms, depth]
    | app f x =>
      simp only [depthTerms, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false, false_or, Finset.mem_map, depth, Nat.succ_le_succ_iff, max_le_iff]
      constructor
      · rintro ⟨⟨a, b⟩, member, eq⟩
        change Term.app a b = Term.app f x at eq
        obtain ⟨rfl, rfl⟩ := Term.app.inj eq
        exact ⟨ih.mp (Finset.mem_product.mp member).1, ih.mp (Finset.mem_product.mp member).2⟩
      · rintro ⟨hf, hx⟩
        exact ⟨(f, x), Finset.mem_product.mpr ⟨ih.mpr hf, ih.mpr hx⟩, rfl⟩

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

def leafWeight : ℝ := G.s + G.k + G.j

theorem leafWeight_pos : 0 < G.leafWeight := by
  unfold leafWeight
  linarith [G.s_pos, G.k_pos, G.j_pos]

noncomputable def depthPartition (n : ℕ) : ℝ := ∑ t ∈ Term.depthTerms n, G.weight t

theorem depthPartition_nonneg (n : ℕ) : 0 ≤ G.depthPartition n :=
  Finset.sum_nonneg fun t _ => (G.weight_pos t).le

theorem depthPartition_zero : G.depthPartition 0 = G.leafWeight := by
  norm_num [depthPartition, Term.depthTerms, weight, leafWeight, add_assoc]

theorem depthPartition_succ (n : ℕ) :
    G.depthPartition (n + 1) = G.leafWeight + G.app * (G.depthPartition n) ^ 2 := by
  have disjoint : Disjoint ({.s, .k, .j} : Finset Term) ((Term.depthTerms n ×ˢ Term.depthTerms n).map
      ⟨fun p => .app p.1 p.2, fun _ _ eq => Prod.ext (Term.app.inj eq).1 (Term.app.inj eq).2⟩) := by
    apply Finset.disjoint_left.mpr
    intro t ht hp
    obtain ⟨⟨f, x⟩, _, eq⟩ := Finset.mem_map.mp hp
    subst t
    simp at ht
  rw [depthPartition, Term.depthTerms, Finset.sum_union disjoint]
  change G.depthPartition 0 + _ = _
  rw [G.depthPartition_zero, Finset.sum_map, Finset.sum_product]
  change G.leafWeight + ∑ x ∈ Term.depthTerms n, ∑ y ∈ Term.depthTerms n, G.weight (.app x y) = _
  simp only [weight, ← Finset.mul_sum, ← Finset.sum_mul, sq, depthPartition]

theorem depthPartition_le (critical : 4 * G.app * G.leafWeight ≤ 1) (n : ℕ) :
    G.depthPartition n ≤ 2 * G.leafWeight := by
  induction n with
  | zero => rw [G.depthPartition_zero]; linarith [G.leafWeight_pos]
  | succ n ih =>
    rw [G.depthPartition_succ]
    have grow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (G.depthPartition_nonneg n) ih 2) G.app_pos.le
    have limit := mul_le_mul_of_nonneg_right critical G.leafWeight_pos.le
    nlinarith only [grow, limit]

/-- The production weight is summable, even when the quadratic threshold
is attained. -/
theorem summable_weight (critical : 4 * G.app * G.leafWeight ≤ 1) : Summable G.weight := by
  apply summable_of_sum_le (fun t => (G.weight_pos t).le) (c := 2 * G.leafWeight)
  intro s
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => (G.weight_pos t).le)).trans
    (G.depthPartition_le critical (s.sup Term.depth))
  exact fun t ht => Term.mem_depthTerms.mpr (Finset.le_sup ht)

noncomputable def totalWeight : ℝ := ∑' t, G.weight t

theorem tendsto_depthPartition (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Tendsto G.depthPartition atTop (𝓝 G.totalWeight) := by
  have seq : Tendsto Term.depthTerms atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro s
    refine ⟨s.sup Term.depth, fun n hn t ht => ?_⟩
    exact Term.mem_depthTerms.mpr ((Finset.le_sup ht).trans hn)
  have sums := (G.summable_weight critical).hasSum
  change Tendsto (fun s : Finset Term => ∑ t ∈ s, G.weight t) (SummationFilter.unconditional Term).filter
    (𝓝 G.totalWeight) at sums
  rw [SummationFilter.unconditional_filter] at sums
  exact sums.comp seq

/-- Exact quadratic partition equation on the countable syntax space. -/
theorem totalWeight_eq (critical : 4 * G.app * G.leafWeight ≤ 1) :
    G.totalWeight = G.leafWeight + G.app * G.totalWeight ^ 2 := by
  have limit := G.tendsto_depthPartition critical
  have shifted : Tendsto (fun n : ℕ => G.depthPartition (n + 1)) atTop (𝓝 G.totalWeight) :=
    (tendsto_add_atTop_iff_nat 1).mpr limit
  have rhs : Tendsto (fun n => G.leafWeight + G.app * G.depthPartition n ^ 2) atTop
      (𝓝 (G.leafWeight + G.app * G.totalWeight ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (limit.pow 2))
  simp_rw [G.depthPartition_succ] at shifted
  exact tendsto_nhds_unique shifted rhs

theorem totalWeight_pos (critical : 4 * G.app * G.leafWeight ≤ 1) : 0 < G.totalWeight := by
  refine (G.weight_pos .s).trans_le ?_
  have lower := (G.summable_weight critical).sum_le_tsum {Term.s}
    (fun t _ => (G.weight_pos t).le)
  simpa only [Finset.sum_singleton, totalWeight] using lower

/-- The normalized law on all finite terms. -/
noncomputable def infiniteMass (t : Term) : ℝ := G.weight t / G.totalWeight

theorem summable_infiniteMass (critical : 4 * G.app * G.leafWeight ≤ 1) : Summable G.infiniteMass :=
  (G.summable_weight critical).div_const _

theorem infiniteMass_sum (critical : 4 * G.app * G.leafWeight ≤ 1) : ∑' t, G.infiniteMass t = 1 := by
  simp only [infiniteMass, tsum_div_const]
  exact div_self (G.totalWeight_pos critical).ne'

/-- Off-diagonal Metropolis conductance of the size-preserving leaf walk
on the countable syntax space. Holding plays no role in Dirichlet energy. -/
noncomputable def infiniteLeafFlow (t u : Term) : ℝ :=
  min (G.infiniteMass t) (G.infiniteMass u) * leafProposal id t u

/-- The raw leaf walk has a bounded nonconstant invariant and thus no
positive Poincaré constant. This is a claim about raw syntax. -/
theorem infiniteLeaf_zero_energy (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∃ f : Term → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
      let m := ∑' t, G.infiniteMass t * f t
      Summable (fun t => G.infiniteMass t * (f t - m) ^ 2) ∧
      0 < (∑' t, G.infiniteMass t * (f t - m) ^ 2) ∧
      ∀ t u, G.infiniteLeafFlow t u * (f t - f u) ^ 2 = 0 := by
  let f (t : Term) : ℝ := if t.appCount = 0 then 1 else 0
  let m := ∑' t, G.infiniteMass t * f t
  have f_range (t : Term) : 0 ≤ f t ∧ f t ≤ 1 := by unfold f; split <;> norm_num
  have mass_pos (t : Term) : 0 < G.infiniteMass t :=
    div_pos (G.weight_pos t) (G.totalWeight_pos critical)
  have centered : Summable (fun t => G.infiniteMass t * (f t - m) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (mass_pos t).le (sq_nonneg _)) ?_
      ((G.summable_infiniteMass critical).mul_right ((1 + |m|) ^ 2))
    intro t
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (mass_pos t).le
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |m|)]
    exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg (f_range t).1).trans_le (f_range t).2) _)
  have nonconstant : ∃ t, f t ≠ m := by
    by_cases h : m = 1
    · exact ⟨.app .s .s, by simp [f, h, Term.appCount]⟩
    · exact ⟨.s, by simpa [f, Term.appCount] using Ne.symm h⟩
  obtain ⟨t, different⟩ := nonconstant
  have point : 0 < G.infiniteMass t * (f t - m) ^ 2 :=
    mul_pos (mass_pos t) (sq_pos_of_ne_zero (sub_ne_zero.mpr different))
  have lower := centered.sum_le_tsum {t}
    (fun u _ => mul_nonneg (mass_pos u).le (sq_nonneg _))
  refine ⟨f, f_range, centered, point.trans_le (by simpa only [Finset.sum_singleton] using lower), ?_⟩
  intro t u
  by_cases h : t.SingleLeafEdit u
  · have eq : f t = f u := by simp only [f, Term.appCount_eq_of_singleLeafEdit h]
    rw [eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · have none : ¬ u ∈ t.leafNeighbors := fun h' => h (Term.mem_leafNeighbors.mp h')
    simp only [infiniteLeafFlow, leafProposal, id_eq, ite_eq_right none, mul_zero, zero_mul]

end Hstar.Diffusion.GrammarWeights
