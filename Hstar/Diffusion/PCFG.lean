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

/-- Sum an arbitrary weight over the leaf terms and the application pairs
at the next depth bound. -/
theorem sum_depthTerms_succ (f : Term → ℝ) (n : ℕ) :
    (∑ t ∈ depthTerms (n + 1), f t) =
      (∑ t ∈ depthTerms 0, f t) + ∑ x ∈ depthTerms n, ∑ y ∈ depthTerms n, f (.app x y) := by
  have disjoint : Disjoint ({.s, .k, .j} : Finset Term) ((Term.depthTerms n ×ˢ Term.depthTerms n).map
      ⟨fun p => .app p.1 p.2, fun _ _ eq => Prod.ext (Term.app.inj eq).1 (Term.app.inj eq).2⟩) := by
    apply Finset.disjoint_left.mpr
    intro t ht hp
    obtain ⟨⟨f, x⟩, _, eq⟩ := Finset.mem_map.mp hp
    subst t
    simp at ht
  change (∑ t ∈ ({.s, .k, .j} : Finset Term) ∪
    ((depthTerms n ×ˢ depthTerms n).map
      ⟨fun p => .app p.1 p.2, fun _ _ h => Prod.ext (Term.app.inj h).1 (Term.app.inj h).2⟩), f t) = _
  rw [Finset.sum_union disjoint, Finset.sum_map, Finset.sum_product]
  rfl

theorem tendsto_sum_depthTerms (f : Term → ℝ) (hf : Summable f) :
    Tendsto (fun n => ∑ t ∈ depthTerms n, f t) atTop (𝓝 (∑' t, f t)) := by
  have seq : Tendsto depthTerms atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro s
    refine ⟨s.sup Term.depth, fun n hn t ht => mem_depthTerms.mpr ((Finset.le_sup ht).trans hn)⟩
  have sums := hf.hasSum
  change Tendsto (fun s : Finset Term => ∑ t ∈ s, f t) (SummationFilter.unconditional Term).filter
    (𝓝 (∑' t, f t)) at sums
  rw [SummationFilter.unconditional_filter] at sums
  exact sums.comp seq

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
  unfold depthPartition
  rw [Term.sum_depthTerms_succ, ← depthPartition, G.depthPartition_zero]
  simp only [weight, ← Finset.mul_sum, ← Finset.sum_mul, sq]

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
  exact Term.tendsto_sum_depthTerms _ (G.summable_weight critical)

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

/-- Unnormalized mass times the number of leaves in a binary term. -/
noncomputable def weightedLeaves (t : Term) : ℝ := G.weight t * (t.appCount + 1)

noncomputable def depthLeafMoment (n : ℕ) : ℝ := ∑ t ∈ Term.depthTerms n, G.weightedLeaves t

theorem depthLeafMoment_zero : G.depthLeafMoment 0 = G.leafWeight := by
  norm_num [depthLeafMoment, weightedLeaves, Term.depthTerms, Term.appCount, weight, leafWeight, add_assoc]

theorem depthLeafMoment_succ (n : ℕ) :
    G.depthLeafMoment (n + 1) = G.leafWeight + 2 * G.app * G.depthPartition n * G.depthLeafMoment n := by
  unfold depthLeafMoment
  rw [Term.sum_depthTerms_succ, ← depthLeafMoment, G.depthLeafMoment_zero]
  have split (x y : Term) :
      G.weightedLeaves (.app x y) =
        G.app * (G.weightedLeaves x * G.weight y + G.weight x * G.weightedLeaves y) := by
    simp only [weightedLeaves, Term.appCount, Nat.cast_add, Nat.cast_one, weight]
    ring
  simp only [split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    depthPartition]
  ring

/-- Strict subcriticality suffices for the unnormalized first leaf moment. -/
theorem summable_weightedLeaves (subcritical : 4 * G.app * G.leafWeight < 1) :
    Summable G.weightedLeaves := by
  let r := 4 * G.app * G.leafWeight
  let B := G.leafWeight / (1 - r)
  have hr : 0 ≤ r := by dsimp [r]; positivity [G.app_pos, G.leafWeight_pos]
  have hr₁ : r < 1 := subcritical
  have hB : 0 ≤ B := div_nonneg G.leafWeight_pos.le (sub_nonneg.mpr hr₁.le)
  have eq : G.leafWeight + r * B = B := by
    dsimp [B]
    field_simp [(sub_pos.mpr hr₁).ne']
    ring
  have nonneg (t : Term) : 0 ≤ G.weightedLeaves t := by unfold weightedLeaves; positivity [G.weight_pos t]
  have bound (n : ℕ) : G.depthLeafMoment n ≤ B := by
    induction n with
    | zero =>
      rw [G.depthLeafMoment_zero, ← eq]
      exact le_add_of_nonneg_right (mul_nonneg hr hB)
    | succ n ih =>
      rw [G.depthLeafMoment_succ]
      have size : 2 * G.app * G.depthPartition n ≤ r := by
        dsimp [r]
        have h := mul_le_mul_of_nonneg_left (G.depthPartition_le hr₁.le n)
          (show 0 ≤ 2 * G.app by positivity [G.app_pos])
        linarith only [h]
      have moment : 0 ≤ G.depthLeafMoment n := Finset.sum_nonneg fun t _ => nonneg t
      have step := mul_le_mul size ih moment hr
      linarith only [eq, step]
  apply summable_of_sum_le nonneg (c := B)
  intro s
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => nonneg t)).trans (bound (s.sup Term.depth))
  exact fun t ht => Term.mem_depthTerms.mpr (Finset.le_sup ht)

theorem weightedLeaves_not_summable_at_critical (critical : 4 * G.app * G.leafWeight = 1) :
    ¬Summable G.weightedLeaves := by
  intro sums
  let M := ∑' t, G.weightedLeaves t
  have limit : Tendsto G.depthLeafMoment atTop (𝓝 M) := Term.tendsto_sum_depthTerms _ sums
  have shifted : Tendsto (fun n : ℕ => G.depthLeafMoment (n + 1)) atTop (𝓝 M) :=
    (tendsto_add_atTop_iff_nat 1).mpr limit
  have partition := G.tendsto_depthPartition critical.le
  have rhs : Tendsto (fun n : ℕ => G.leafWeight + 2 * G.app * G.depthPartition n * G.depthLeafMoment n)
      atTop (𝓝 (G.leafWeight + 2 * G.app * G.totalWeight * M)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul partition).mul limit)
  simp_rw [G.depthLeafMoment_succ] at shifted
  have moment := tendsto_nhds_unique shifted rhs
  have rootEq := G.totalWeight_eq critical.le
  have square : (2 * G.app * G.totalWeight - 1) ^ 2 = 0 := by
    nlinarith only [congrArg (fun k => 4 * G.app * k) rootEq, critical]
  have root : 2 * G.app * G.totalWeight = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp square)
  rw [root, one_mul] at moment
  linarith [G.leafWeight_pos]

/-- The normalized grammar has finite mean leaf count exactly below the
quadratic critical threshold, within the normalizable parameter range. -/
theorem summable_infiniteMass_leafCount_iff (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun t => G.infiniteMass t * (t.appCount + 1)) ↔ 4 * G.app * G.leafWeight < 1 := by
  have eq (t : Term) : G.infiniteMass t * (t.appCount + 1) = G.weightedLeaves t / G.totalWeight := by
    unfold infiniteMass weightedLeaves
    ring
  simp only [eq]
  constructor
  · intro sums
    by_contra! h
    have weighted : Summable G.weightedLeaves := by
      simpa only [div_mul_cancel₀ _ (G.totalWeight_pos critical).ne'] using sums.mul_right G.totalWeight
    exact G.weightedLeaves_not_summable_at_critical (critical.antisymm h) weighted
  · intro h
    exact (G.summable_weightedLeaves h).div_const _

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
