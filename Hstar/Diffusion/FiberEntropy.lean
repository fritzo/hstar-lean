module

public import Hstar.Diffusion.PCFG
public import Hstar.Behavior

/-!
# Fiber entropy, neutral-mutation degeneracy, and strict criticality gaps

This module formalizes Theorems A and B from `doc/fiber-entropy-conjectures.md`,
analyzing the unnormalized fiber partition functions over finite terms
`Z_c = ∑' t, if denote t = c then G.weight t else 0` of a combinatory PCFG pushed
forward to the contextual quotient `Observation.Behavior`.

1. **Theorem A (Uniform fiber criticality & infinite critical mean leaf count):**
   Using the neutral `K`-padding injection `u ↦ K t u`, every represented
   behavior class `c` satisfies `a^2 * G.k * G.weight t * Z_raw ≤ Z_c ≤ Z_raw`
   for every `t` denoting `c` whenever `4 * a * ℓ ≤ 1`. Consequently, every
   represented fiber shares the exact summability threshold `4 * a * ℓ ≤ 1`,
   and at criticality `4 * a * ℓ = 1` its weighted leaf count diverges.
2. **Theorem B (Exponential neutral-mutation degeneracy & strict criticality gap):**
   Let `δ = a^2 * G.k * Z_raw < 1/8`. Independently wrapping every leaf `x` of
   any representative `t` with arbitrary chains `W(x) ::= x | K W(x) u` yields
   pairwise distinct terms in the same behavioral fiber, giving
   `G.weight t * (1 - δ)^(-L(t)) ≤ Z_c`.
   Corollaries:
   - Failure of `O(1)` Levin coding: `Z_c / G.weight t ≥ (1 - δ)^(-L(t))`.
   - Strict criticality gap: summing over any choice of representatives
     `rep : RepresentedBehavior → Term` gives a summable boosted quotient sum
     bounded by `Z_raw`. For uniform size-discounted weights
     `w_β(t) = exp(-β * L(t))`, the quotient sum converges on `[log (23/2), ∞)`
     while the raw and fiber sums diverge on `(-∞, log 12)`.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators ENNReal

namespace Hstar.Term

/-- Number of primitive leaves in a binary application tree. -/
def leafCount (t : Term) : ℕ := t.appCount + 1

@[simp] theorem leafCount_s : Term.s.leafCount = 1 := rfl
@[simp] theorem leafCount_k : Term.k.leafCount = 1 := rfl
@[simp] theorem leafCount_j : Term.j.leafCount = 1 := rfl

@[simp] theorem leafCount_app (f x : Term) : (Term.app f x).leafCount = f.leafCount + x.leafCount := by
  simp only [leafCount, appCount]
  omega

theorem leafCount_pos (t : Term) : 0 < t.leafCount := by
  unfold leafCount
  omega

/-- Wrap a term in a single neutral `K`-redex discarding `u`. -/
def kWrap (t u : Term) : Term := .app (.app .k t) u

theorem kWrap_denote (t u : Term) :
    (Algebra.denote (kWrap t u) : Observation.Behavior) = Algebra.denote t :=
  CombinatoryAlgebra.app_k (Algebra.denote t) (Algebra.denote u)

theorem kWrap_injective (t : Term) : Function.Injective (kWrap t) :=
  fun _ _ h => (Term.app.inj h).2

/-- Repeatedly wrap a term in neutral `K`-redexes with dead arguments from a list. -/
def wrapLeaf (x : Term) : List Term → Term
  | [] => x
  | u :: us => .app (.app .k (wrapLeaf x us)) u

theorem wrapLeaf_denote (x : Term) (us : List Term) :
    (Algebra.denote (wrapLeaf x us) : Observation.Behavior) = Algebra.denote x := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k
      (Algebra.denote (wrapLeaf x us))) (Algebra.denote u) = Algebra.denote x
    rw [CombinatoryAlgebra.app_k, ih]

theorem wrapLeaf_injective {x : Term} (hx : x.IsLeaf) : Function.Injective (wrapLeaf x) := by
  intro us vs h
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases x <;> simp [IsLeaf, wrapLeaf] at hx h
  | cons u us ih =>
    cases vs with
    | nil =>
      cases x <;> simp [IsLeaf, wrapLeaf] at hx h
    | cons v vs =>
      simp only [wrapLeaf, Term.app.injEq] at h
      exact congrArg₂ List.cons h.2 (ih h.1.2)

/-- Independent neutral `K`-wrapper lists attached to each leaf of a fixed term skeleton. -/
def LeafWrappers : Term → Type
  | .s | .k | .j => List Term
  | .app f x => LeafWrappers f × LeafWrappers x

/-- Apply a leaf-wrapper assignment to every leaf of a fixed term skeleton. -/
def applyWrappers : (t : Term) → LeafWrappers t → Term
  | .s, us => wrapLeaf .s us
  | .k, us => wrapLeaf .k us
  | .j, us => wrapLeaf .j us
  | .app f x, (wf, wx) => .app (applyWrappers f wf) (applyWrappers x wx)

theorem applyWrappers_denote (t : Term) (w : LeafWrappers t) :
    (Algebra.denote (applyWrappers t w) : Observation.Behavior) = Algebra.denote t := by
  induction t with
  | s => exact wrapLeaf_denote .s w
  | k => exact wrapLeaf_denote .k w
  | j => exact wrapLeaf_denote .j w
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    change CombinatoryAlgebra.app (Algebra.denote (applyWrappers f wf))
      (Algebra.denote (applyWrappers x wx)) =
      CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
    rw [ihf wf, ihx wx]

theorem applyWrappers_injective (t : Term) : Function.Injective (applyWrappers t) := by
  induction t with
  | s => exact wrapLeaf_injective (x := .s) trivial
  | k => exact wrapLeaf_injective (x := .k) trivial
  | j => exact wrapLeaf_injective (x := .j) trivial
  | app f x ihf ihx =>
    rintro ⟨wf₁, wx₁⟩ ⟨wf₂, wx₂⟩ h
    simp only [applyWrappers, Term.app.injEq] at h
    exact Prod.ext (ihf h.1) (ihx h.2)

end Hstar.Term

namespace Hstar.Diffusion

/-- Behaviors represented by at least one closed SKJ term. -/
abbrev RepresentedBehavior : Type :=
  Set.range (Algebra.denote : Term → Observation.Behavior)

namespace GrammarWeights

variable (G : GrammarWeights)

/-! ### Partition function bounds and supercritical divergence -/

theorem totalWeight_le (critical : 4 * G.app * G.leafWeight ≤ 1) :
    G.totalWeight ≤ 2 * G.leafWeight :=
  le_of_tendsto (G.tendsto_depthPartition critical) (Eventually.of_forall (G.depthPartition_le critical))

theorem totalWeight_at_critical (critical : 4 * G.app * G.leafWeight = 1) :
    2 * G.app * G.totalWeight = 1 := by
  have rootEq := G.totalWeight_eq critical.le
  have square : (2 * G.app * G.totalWeight - 1) ^ 2 = 0 := by
    nlinarith only [congrArg (fun k => 4 * G.app * k) rootEq, critical]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp square)

theorem not_summable_weight_of_supercritical (supercritical : 1 < 4 * G.app * G.leafWeight) :
    ¬ Summable G.weight := by
  intro sums
  have limit : Tendsto G.depthPartition atTop (𝓝 G.totalWeight) :=
    Term.tendsto_sum_depthTerms _ sums
  have shifted : Tendsto (fun n : ℕ => G.depthPartition (n + 1)) atTop (𝓝 G.totalWeight) :=
    (tendsto_add_atTop_iff_nat 1).mpr limit
  have rhs : Tendsto (fun n => G.leafWeight + G.app * G.depthPartition n ^ 2) atTop
      (𝓝 (G.leafWeight + G.app * G.totalWeight ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (limit.pow 2))
  simp_rw [G.depthPartition_succ] at shifted
  have rootEq : G.totalWeight = G.leafWeight + G.app * G.totalWeight ^ 2 :=
    tendsto_nhds_unique shifted rhs
  have sq_nonneg' : 0 ≤ (2 * G.app * G.totalWeight - 1) ^ 2 := sq_nonneg _
  nlinarith only [congrArg (fun k => 4 * G.app * k) rootEq, supercritical, sq_nonneg']

theorem summable_weight_iff : Summable G.weight ↔ 4 * G.app * G.leafWeight ≤ 1 := by
  constructor
  · intro h
    by_contra! gt
    exact G.not_summable_weight_of_supercritical gt h
  · exact G.summable_weight

/-! ### Fiber weights and Theorem A -/

/-- Grammar weight restricted to raw terms denoting the behavior `c`. -/
noncomputable def fiberTermWeight (c : Observation.Behavior) (t : Term) : ℝ := by
  classical
  exact if (Algebra.denote t : Observation.Behavior) = c then G.weight t else 0

/-- Unnormalized fiber partition function `Z_c = ∑_{denote t = c} G.weight t`. -/
noncomputable def fiberWeight (c : Observation.Behavior) : ℝ :=
  ∑' t : Term, G.fiberTermWeight c t

theorem fiberTermWeight_nonneg (c : Observation.Behavior) (t : Term) :
    0 ≤ G.fiberTermWeight c t := by
  unfold fiberTermWeight
  split
  · exact (G.weight_pos t).le
  · exact le_rfl

theorem fiberTermWeight_le (c : Observation.Behavior) (t : Term) :
    G.fiberTermWeight c t ≤ G.weight t := by
  unfold fiberTermWeight
  split
  · exact le_rfl
  · exact (G.weight_pos t).le

theorem summable_fiberTermWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) : Summable (G.fiberTermWeight c) :=
  Summable.of_nonneg_of_le (G.fiberTermWeight_nonneg c) (G.fiberTermWeight_le c)
    (G.summable_weight critical)

theorem fiberWeight_nonneg (c : Observation.Behavior) : 0 ≤ G.fiberWeight c :=
  tsum_nonneg (G.fiberTermWeight_nonneg c)

theorem fiberWeight_le_totalWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) : G.fiberWeight c ≤ G.totalWeight :=
  (G.summable_fiberTermWeight critical c).tsum_le_tsum (G.fiberTermWeight_le c)
    (G.summable_weight critical)

theorem weight_le_fiberWeight (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    G.weight t ≤ G.fiberWeight (Algebra.denote t) := by
  have lower := (G.summable_fiberTermWeight critical (Algebra.denote t)).sum_le_tsum {t}
    (fun u _ => G.fiberTermWeight_nonneg _ u)
  simpa only [Finset.sum_singleton, fiberTermWeight, ite_true, fiberWeight] using lower

theorem fiberWeight_pos (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, Algebra.denote t = c) :
    0 < G.fiberWeight c := by
  obtain ⟨t, rfl⟩ := hc
  exact (G.weight_pos t).trans_le (G.weight_le_fiberWeight critical t)

theorem weight_kWrap (t u : Term) :
    G.weight (Term.kWrap t u) = G.app ^ 2 * G.k * G.weight t * G.weight u := by
  simp only [Term.kWrap, weight]
  ring

private theorem tsum_comp_le_tsum_of_injective {α β : Type*} {f : α → ℝ} {g : β → α}
    (hf : Summable f) (hnonneg : ∀ a, 0 ≤ f a) (hg : Function.Injective g) :
    ∑' b, f (g b) ≤ ∑' a, f a := by
  have hfg : Summable (f ∘ g) := hf.comp_injective hg
  have h_enn : ∑' b, ENNReal.ofReal (f (g b)) ≤ ∑' a, ENNReal.ofReal (f a) :=
    ENNReal.tsum_comp_le_tsum_of_injective hg (fun a => ENNReal.ofReal (f a))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => hnonneg (g b)) hfg,
      ← ENNReal.ofReal_tsum_of_nonneg hnonneg hf] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnonneg)).mp h_enn

/-- **Theorem A (Part 1, sandwich bound):** For every representative `t` of a
behavior `c` in the normalizable regime `4 * G.app * G.leafWeight ≤ 1`,
`G.app^2 * G.k * G.weight t * G.totalWeight ≤ G.fiberWeight c ≤ G.totalWeight`. -/
theorem fiberWeight_sandwich (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term} (ht : (Algebra.denote t : Observation.Behavior) = c) :
    G.app ^ 2 * G.k * G.weight t * G.totalWeight ≤ G.fiberWeight c ∧
      G.fiberWeight c ≤ G.totalWeight := by
  refine ⟨?_, G.fiberWeight_le_totalWeight critical c⟩
  have hcomp : ∀ u : Term,
      G.app ^ 2 * G.k * G.weight t * G.weight u = G.fiberTermWeight c (Term.kWrap t u) := by
    intro u
    rw [fiberTermWeight, ite_eq_left ((Term.kWrap_denote t u).trans ht), G.weight_kWrap]
  calc
    G.app ^ 2 * G.k * G.weight t * G.totalWeight
        = ∑' u, G.app ^ 2 * G.k * G.weight t * G.weight u := by
          rw [totalWeight, tsum_mul_left]
    _ = ∑' u, G.fiberTermWeight c (Term.kWrap t u) := tsum_congr hcomp
    _ ≤ ∑' r, G.fiberTermWeight c r :=
          tsum_comp_le_tsum_of_injective (G.summable_fiberTermWeight critical c)
            (G.fiberTermWeight_nonneg c) (Term.kWrap_injective t)
    _ = G.fiberWeight c := rfl

/-- **Theorem A (Part 2, supercritical divergence):** Above the raw critical
threshold `4 * G.app * G.leafWeight > 1`, every represented fiber diverges. -/
theorem fiberTermWeight_not_summable_of_supercritical
    (supercritical : 1 < 4 * G.app * G.leafWeight)
    {c : Observation.Behavior} (hc : ∃ t : Term, Algebra.denote t = c) :
    ¬ Summable (G.fiberTermWeight c) := by
  obtain ⟨t, rfl⟩ := hc
  intro h
  have hcomp : Summable (fun u => G.fiberTermWeight (Algebra.denote t) (Term.kWrap t u)) :=
    h.comp_injective (Term.kWrap_injective t)
  have heq : (fun u => G.fiberTermWeight (Algebra.denote t) (Term.kWrap t u)) =
      fun u => (G.app ^ 2 * G.k * G.weight t) * G.weight u := by
    ext u
    rw [fiberTermWeight, ite_eq_left (Term.kWrap_denote t u), G.weight_kWrap]
  rw [heq] at hcomp
  have coeff_pos : 0 < G.app ^ 2 * G.k * G.weight t :=
    mul_pos (mul_pos (sq_pos_of_pos G.app_pos) G.k_pos) (G.weight_pos t)
  have hweight : Summable G.weight :=
    (hcomp.mul_left (G.app ^ 2 * G.k * G.weight t)⁻¹).congr fun u =>
      inv_mul_cancel_left₀ coeff_pos.ne' (G.weight u)
  exact G.not_summable_weight_of_supercritical supercritical hweight

/-- **Theorem A (Uniform fiber criticality):** Every represented behavior fiber
has the exact same summability threshold `4 * G.app * G.leafWeight ≤ 1` as the
full raw grammar. -/
theorem summable_fiberTermWeight_iff {c : Observation.Behavior}
    (hc : ∃ t : Term, Algebra.denote t = c) :
    Summable (G.fiberTermWeight c) ↔ 4 * G.app * G.leafWeight ≤ 1 := by
  constructor
  · intro h
    by_contra! gt
    exact G.fiberTermWeight_not_summable_of_supercritical gt hc h
  · intro h
    exact G.summable_fiberTermWeight h c

/-- Weighted leaf count restricted to the behavioral fiber `c`. -/
noncomputable def fiberWeightedLeaves (c : Observation.Behavior) (t : Term) : ℝ := by
  classical
  exact if (Algebra.denote t : Observation.Behavior) = c then (t.leafCount : ℝ) * G.weight t else 0

/-- **Theorem A (Part 3, infinite critical mean leaf count):** At the critical
threshold `4 * G.app * G.leafWeight = 1`, the weighted leaf count restricted to
every represented fiber is not summable. -/
theorem fiberWeightedLeaves_not_summable_at_critical
    (critical : 4 * G.app * G.leafWeight = 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, Algebra.denote t = c) :
    ¬ Summable (G.fiberWeightedLeaves c) := by
  obtain ⟨t, rfl⟩ := hc
  intro h
  have hcomp : Summable (fun u => G.fiberWeightedLeaves (Algebra.denote t) (Term.kWrap t u)) :=
    h.comp_injective (Term.kWrap_injective t)
  have coeff_pos : 0 < G.app ^ 2 * G.k * G.weight t :=
    mul_pos (mul_pos (sq_pos_of_pos G.app_pos) G.k_pos) (G.weight_pos t)
  have hle : ∀ u : Term,
      (G.app ^ 2 * G.k * G.weight t) * G.weightedLeaves u ≤
        G.fiberWeightedLeaves (Algebra.denote t) (Term.kWrap t u) := by
    intro u
    rw [fiberWeightedLeaves, ite_eq_left (Term.kWrap_denote t u), G.weight_kWrap, weightedLeaves]
    have hleaf : (u.appCount : ℝ) + 1 ≤ ((Term.kWrap t u).leafCount : ℝ) := by
      have hnat : u.appCount + 1 ≤ (Term.kWrap t u).leafCount := by
        simp only [Term.kWrap, Term.leafCount, Term.appCount]
        omega
      exact_mod_cast hnat
    have hfac : 0 ≤ G.app ^ 2 * G.k * G.weight t * G.weight u :=
      mul_nonneg coeff_pos.le (G.weight_pos u).le
    calc
      (G.app ^ 2 * G.k * G.weight t) * (G.weight u * ((u.appCount : ℝ) + 1))
          = (G.app ^ 2 * G.k * G.weight t * G.weight u) * ((u.appCount : ℝ) + 1) := by ring
      _ ≤ (G.app ^ 2 * G.k * G.weight t * G.weight u) * ((Term.kWrap t u).leafCount : ℝ) :=
          mul_le_mul_of_nonneg_left hleaf hfac
      _ = ((Term.kWrap t u).leafCount : ℝ) * (G.app ^ 2 * G.k * G.weight t * G.weight u) := by ring
  have hnonneg : ∀ u : Term, 0 ≤ (G.app ^ 2 * G.k * G.weight t) * G.weightedLeaves u := fun u => by
    unfold weightedLeaves
    positivity [coeff_pos, G.weight_pos u]
  have hscaled : Summable (fun u => (G.app ^ 2 * G.k * G.weight t) * G.weightedLeaves u) :=
    Summable.of_nonneg_of_le hnonneg hle hcomp
  have hwl : Summable G.weightedLeaves :=
    (hscaled.mul_left (G.app ^ 2 * G.k * G.weight t)⁻¹).congr fun u =>
      inv_mul_cancel_left₀ coeff_pos.ne' (G.weightedLeaves u)
  exact G.weightedLeaves_not_summable_at_critical critical hwl

theorem summable_fiberWeightedLeaves_iff (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, Algebra.denote t = c) :
    Summable (G.fiberWeightedLeaves c) ↔ 4 * G.app * G.leafWeight < 1 := by
  constructor
  · intro h
    by_contra! ge
    exact G.fiberWeightedLeaves_not_summable_at_critical (critical.antisymm ge) hc h
  · intro subcritical
    refine Summable.of_nonneg_of_le ?_ ?_ (G.summable_weightedLeaves subcritical)
    · intro t
      unfold fiberWeightedLeaves
      split
      · positivity [G.weight_pos t]
      · exact le_rfl
    · intro t
      unfold fiberWeightedLeaves weightedLeaves
      split
      · simp only [Term.leafCount, Nat.cast_add, Nat.cast_one]
        linarith
      · positivity [G.weight_pos t]

/-! ### Theorem B: Exponential neutral-mutation degeneracy and strict criticality gap -/

/-- Per-wrapper neutral-mutation branching factor `δ = G.app^2 * G.k * G.totalWeight`. -/
noncomputable def delta : ℝ := G.app ^ 2 * G.k * G.totalWeight

theorem delta_pos (critical : 4 * G.app * G.leafWeight ≤ 1) : 0 < G.delta :=
  mul_pos (mul_pos (sq_pos_of_pos G.app_pos) G.k_pos) (G.totalWeight_pos critical)

theorem delta_lt_one_eighth (critical : 4 * G.app * G.leafWeight ≤ 1) : G.delta < 1 / 8 := by
  have hk : G.k < G.leafWeight := by
    unfold leafWeight
    linarith [G.s_pos, G.j_pos]
  have hZ : G.totalWeight ≤ 2 * G.leafWeight := G.totalWeight_le critical
  have h1 : G.delta < G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) := by
    unfold delta
    have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical
    have ha2 : 0 < G.app ^ 2 := sq_pos_of_pos G.app_pos
    have step1 : G.app ^ 2 * G.k * G.totalWeight < G.app ^ 2 * G.leafWeight * G.totalWeight :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk ha2) hZ_pos
    have step2 : G.app ^ 2 * G.leafWeight * G.totalWeight ≤
        G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) :=
      mul_le_mul_of_nonneg_left hZ (mul_nonneg ha2.le G.leafWeight_pos.le)
    exact step1.trans_le step2
  have h2 : G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) ≤ 1 / 8 := by
    have hprod : G.app * G.leafWeight ≤ 1 / 4 := by linarith
    have hprod_nn : 0 ≤ G.app * G.leafWeight := mul_nonneg G.app_pos.le G.leafWeight_pos.le
    have hsq : (G.app * G.leafWeight) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hprod_nn hprod 2
    nlinarith only [hsq]
  exact h1.trans_le h2

theorem delta_lt_one (critical : 4 * G.app * G.leafWeight ≤ 1) : G.delta < 1 :=
  (G.delta_lt_one_eighth critical).trans (by norm_num)

theorem one_sub_delta_pos (critical : 4 * G.app * G.leafWeight ≤ 1) : 0 < 1 - G.delta :=
  sub_pos.mpr (G.delta_lt_one critical)

/-- Multiplicative weight factor of a list of neutral `K`-wrappers attached to a leaf. -/
noncomputable def listWeight : List Term → ℝ
  | [] => 1
  | u :: us => (G.app ^ 2 * G.k * G.weight u) * listWeight us

theorem listWeight_pos (us : List Term) : 0 < G.listWeight us := by
  induction us with
  | nil => simp [listWeight]
  | cons u us ih =>
    unfold listWeight
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos G.app_pos) G.k_pos) (G.weight_pos u)) ih

theorem weight_wrapLeaf (x : Term) (us : List Term) :
    G.weight (Term.wrapLeaf x us) = G.weight x * G.listWeight us := by
  induction us with
  | nil => simp [Term.wrapLeaf, listWeight]
  | cons u us ih =>
    simp only [Term.wrapLeaf, weight, listWeight, ih]
    ring

/-- Multiplicative weight factor of a full tree of leaf wrappers. -/
noncomputable def wrappersWeight : (t : Term) → Term.LeafWrappers t → ℝ
  | .s, us => G.listWeight us
  | .k, us => G.listWeight us
  | .j, us => G.listWeight us
  | .app f x, (wf, wx) => wrappersWeight f wf * wrappersWeight x wx

theorem wrappersWeight_pos (t : Term) (w : Term.LeafWrappers t) : 0 < G.wrappersWeight t w := by
  induction t with
  | s | k | j => exact G.listWeight_pos w
  | app f x ihf ihx => exact mul_pos (ihf w.1) (ihx w.2)

theorem weight_applyWrappers (t : Term) (w : Term.LeafWrappers t) :
    G.weight (Term.applyWrappers t w) = G.weight t * G.wrappersWeight t w := by
  induction t with
  | s => exact G.weight_wrapLeaf .s w
  | k => exact G.weight_wrapLeaf .k w
  | j => exact G.weight_wrapLeaf .j w
  | app f x ihf ihx =>
    rcases w with ⟨wf, wx⟩
    simp only [Term.applyWrappers, weight, wrappersWeight, ihf wf, ihx wx]
    ring

private def consLengthEquiv (n : ℕ) :
    ((List.length : List Term → ℕ) ⁻¹' {n + 1}) ≃
      Term × ((List.length : List Term → ℕ) ⁻¹' {n}) where
  toFun p := match p with
    | ⟨u :: us, h⟩ => (u, ⟨us, Nat.succ.inj h⟩)
  invFun q := ⟨q.1 :: q.2.1, congrArg Nat.succ q.2.2⟩
  left_inv p := by
    rcases p with ⟨_ | ⟨u, us⟩, h⟩
    · simp at h
    · rfl
  right_inv q := by
    rcases q with ⟨u, ⟨us, h⟩⟩
    rfl

private theorem tsum_listWeight_length (critical : 4 * G.app * G.leafWeight ≤ 1) (n : ℕ) :
    ∑' p : (List.length : List Term → ℕ) ⁻¹' {n}, ENNReal.ofReal (G.listWeight p.1) =
      ENNReal.ofReal (G.delta ^ n) := by
  induction n with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : (List.length : List Term → ℕ) ⁻¹' {0})]
    · simp [listWeight]
    · intro p hp
      exact (hp (Subtype.ext (List.eq_nil_of_length_eq_zero p.2))).elim
  | succ n ih =>
    have hstep : ∑' u : Term, ENNReal.ofReal (G.app ^ 2 * G.k * G.weight u) =
        ENNReal.ofReal G.delta := by
      have hnn : ∀ u : Term, 0 ≤ G.app ^ 2 * G.k * G.weight u := fun u =>
        mul_nonneg (mul_nonneg (sq_nonneg _) G.k_pos.le) (G.weight_pos u).le
      have hsum : Summable (fun u : Term => G.app ^ 2 * G.k * G.weight u) :=
        (G.summable_weight critical).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left]
      rfl
    have heq : ∑' p : (List.length : List Term → ℕ) ⁻¹' {n + 1}, ENNReal.ofReal (G.listWeight p.1) =
        ∑' q : Term × ((List.length : List Term → ℕ) ⁻¹' {n}),
          ENNReal.ofReal (G.app ^ 2 * G.k * G.weight q.1) * ENNReal.ofReal (G.listWeight q.2.1) := by
      rw [← (consLengthEquiv n).tsum_eq]
      apply tsum_congr
      intro p
      rcases p with ⟨_ | ⟨u, us⟩, h⟩
      · simp at h
      · simp only [consLengthEquiv, Equiv.coe_fn_mk, listWeight]
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) G.k_pos.le) (G.weight_pos u).le)]
    rw [heq, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, hstep, ← ENNReal.ofReal_mul (G.delta_pos critical).le, pow_succ']

private theorem tsum_listWeight (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' us : List Term, ENNReal.ofReal (G.listWeight us) = ENNReal.ofReal ((1 - G.delta)⁻¹) := by
  rw [← ENNReal.tsum_fiberwise (fun us : List Term => ENNReal.ofReal (G.listWeight us)) List.length]
  simp_rw [G.tsum_listWeight_length critical]
  have hgeom : Summable (fun n : ℕ => G.delta ^ n) :=
    summable_geometric_of_lt_one (G.delta_pos critical).le (G.delta_lt_one critical)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (G.delta_pos critical).le n) hgeom,
      tsum_geometric_of_lt_one (G.delta_pos critical).le (G.delta_lt_one critical)]

private theorem tsum_wrappersWeight (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    ∑' w : Term.LeafWrappers t, ENNReal.ofReal (G.wrappersWeight t w) =
      ENNReal.ofReal (((1 - G.delta)⁻¹) ^ t.leafCount) := by
  induction t with
  | s | k | j =>
    simpa [Term.LeafWrappers, wrappersWeight, Term.leafCount, Term.appCount] using
      G.tsum_listWeight critical
  | app f x ihf ihx =>
    change ∑' w : Term.LeafWrappers f × Term.LeafWrappers x,
      ENNReal.ofReal (G.wrappersWeight f w.1 * G.wrappersWeight x w.2) = _
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.ofReal_mul (G.wrappersWeight_pos f _).le, ENNReal.tsum_mul_left, ihx]
    rw [ENNReal.tsum_mul_right, ihf,
        ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (G.one_sub_delta_pos critical).le) _),
        ← pow_add, Term.leafCount_app]

/-- **Theorem B (Exponential neutral-mutation degeneracy):** For every term `t`
in the normalizable regime `4 * G.app * G.leafWeight ≤ 1`,
`G.weight t * (1 - G.delta) ^ (-(t.leafCount : ℤ)) ≤ G.fiberWeight (Algebra.denote t)`. -/
theorem weight_mul_neutral_degeneracy_le_fiberWeight
    (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    G.weight t * (1 - G.delta) ^ (-(t.leafCount : ℤ)) ≤ G.fiberWeight (Algebra.denote t) := by
  have hpow : (1 - G.delta) ^ (-(t.leafCount : ℤ)) = ((1 - G.delta)⁻¹) ^ t.leafCount := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
  rw [hpow]
  have h_enn : ENNReal.ofReal (G.weight t * ((1 - G.delta)⁻¹) ^ t.leafCount) ≤
      ENNReal.ofReal (G.fiberWeight (Algebra.denote t)) := by
    calc
      ENNReal.ofReal (G.weight t * ((1 - G.delta)⁻¹) ^ t.leafCount)
          = ENNReal.ofReal (G.weight t) *
              ∑' w : Term.LeafWrappers t, ENNReal.ofReal (G.wrappersWeight t w) := by
            rw [G.tsum_wrappersWeight critical t, ENNReal.ofReal_mul (G.weight_pos t).le]
      _ = ∑' w : Term.LeafWrappers t,
            ENNReal.ofReal (G.weight (Term.applyWrappers t w)) := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro w
            rw [G.weight_applyWrappers t w, ENNReal.ofReal_mul (G.weight_pos t).le]
      _ = ∑' w : Term.LeafWrappers t,
            ENNReal.ofReal (G.fiberTermWeight (Algebra.denote t) (Term.applyWrappers t w)) := by
            apply tsum_congr
            intro w
            rw [fiberTermWeight, ite_eq_left (Term.applyWrappers_denote t w)]
      _ ≤ ∑' r : Term, ENNReal.ofReal (G.fiberTermWeight (Algebra.denote t) r) :=
            ENNReal.tsum_comp_le_tsum_of_injective (Term.applyWrappers_injective t)
              (fun r => ENNReal.ofReal (G.fiberTermWeight (Algebra.denote t) r))
      _ = ENNReal.ofReal (G.fiberWeight (Algebra.denote t)) := by
            rw [fiberWeight, ← ENNReal.ofReal_tsum_of_nonneg (G.fiberTermWeight_nonneg _)
              (G.summable_fiberTermWeight critical _)]
  exact (ENNReal.ofReal_le_ofReal_iff (G.fiberWeight_nonneg _)).mp h_enn

/-- Multiplicative form of Theorem B without negative exponents. -/
theorem weight_le_fiberWeight_mul_one_sub_delta_pow
    (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    G.weight t ≤ G.fiberWeight (Algebra.denote t) * (1 - G.delta) ^ t.leafCount := by
  have h := G.weight_mul_neutral_degeneracy_le_fiberWeight critical t
  have hpos : 0 < (1 - G.delta) ^ t.leafCount := pow_pos (G.one_sub_delta_pos critical) _
  have hmul := mul_le_mul_of_nonneg_right h hpos.le
  rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  exact hmul

/-- **Theorem B (Corollary 1, failure of `O(1)` Levin coding):** For every
representative `t` of a behavior `c`, the fiber degeneracy ratio
`G.fiberWeight c / G.weight t` grows at least exponentially in `t.leafCount`. -/
theorem fiber_degeneracy_ratio_ge (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term} (ht : (Algebra.denote t : Observation.Behavior) = c) :
    (1 - G.delta) ^ (-(t.leafCount : ℤ)) ≤ G.fiberWeight c / G.weight t := by
  subst ht
  rw [le_div_iff₀ (G.weight_pos t), mul_comm]
  exact G.weight_mul_neutral_degeneracy_le_fiberWeight critical t

/-- Logarithmic coding-length form of Corollary 1: the pushforward description
length `-log (Z_c / Z_raw)` beats the representative code length `-log w(t)` by
at least `t.leafCount * log ((1 - δ)⁻¹)` (up to the global normalizer `log Z_raw`). -/
theorem neg_log_fiber_prior_le (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term} (ht : (Algebra.denote t : Observation.Behavior) = c) :
    -Real.log (G.fiberWeight c / G.totalWeight) ≤
      -Real.log (G.weight t) - (t.leafCount : ℝ) * Real.log ((1 - G.delta)⁻¹) +
        Real.log G.totalWeight := by
  subst ht
  have hmain := G.weight_mul_neutral_degeneracy_le_fiberWeight critical t
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hmain
  have hpos_lhs : 0 < G.weight t * ((1 - G.delta)⁻¹) ^ t.leafCount :=
    mul_pos (G.weight_pos t) (pow_pos (inv_pos.mpr (G.one_sub_delta_pos critical)) _)
  have hpos_Z : 0 < G.totalWeight := G.totalWeight_pos critical
  have hpos_fib : 0 < G.fiberWeight (Algebra.denote t) := hpos_lhs.trans_le hmain
  have hlog : Real.log (G.weight t * ((1 - G.delta)⁻¹) ^ t.leafCount) ≤
      Real.log (G.fiberWeight (Algebra.denote t)) :=
    Real.log_le_log hpos_lhs hmain
  rw [Real.log_mul (G.weight_pos t).ne'
        (pow_pos (inv_pos.mpr (G.one_sub_delta_pos critical)) _).ne',
      Real.log_pow] at hlog
  rw [Real.log_div hpos_fib.ne' hpos_Z.ne']
  linarith

/-! ### Sum of fiber weights and Corollary 2 (Strict criticality gap) -/

private theorem fiberWeight_eq_zero_of_not_represented {c : Observation.Behavior}
    (hc : c ∉ Set.range (Algebra.denote : Term → Observation.Behavior)) :
    G.fiberWeight c = 0 := by
  unfold fiberWeight
  have hzero : ∀ t : Term, G.fiberTermWeight c t = 0 := fun t => by
    rw [fiberTermWeight, ite_eq_right (fun h => hc ⟨t, h⟩)]
  simp [hzero]

private theorem tsum_ofReal_fiberWeight_represented (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' c : RepresentedBehavior, ENNReal.ofReal (G.fiberWeight c.1) =
      ENNReal.ofReal G.totalWeight := by
  have hall : ∑' c : Observation.Behavior, ENNReal.ofReal (G.fiberWeight c) =
      ENNReal.ofReal G.totalWeight := by
    have hterm (c : Observation.Behavior) :
        ENNReal.ofReal (G.fiberWeight c) =
          ∑' t : (Algebra.denote : Term → Observation.Behavior) ⁻¹' {c},
            ENNReal.ofReal (G.weight t.1) := by
      rw [fiberWeight, ENNReal.ofReal_tsum_of_nonneg (G.fiberTermWeight_nonneg c)
        (G.summable_fiberTermWeight critical c)]
      rw [tsum_subtype ((Algebra.denote : Term → Observation.Behavior) ⁻¹' {c})
        (fun t => ENNReal.ofReal (G.weight t))]
      apply tsum_congr
      intro t
      by_cases h : (Algebra.denote t : Observation.Behavior) = c <;>
        simp [fiberTermWeight, Set.indicator, h]
    simp_rw [hterm]
    rw [ENNReal.tsum_fiberwise (fun t : Term => ENNReal.ofReal (G.weight t))
          (Algebra.denote : Term → Observation.Behavior),
        ← ENNReal.ofReal_tsum_of_nonneg (fun t => (G.weight_pos t).le)
          (G.summable_weight critical)]
    rfl
  rw [← hall, tsum_subtype (Set.range (Algebra.denote : Term → Observation.Behavior))
    (fun c => ENNReal.ofReal (G.fiberWeight c))]
  apply tsum_congr
  intro c
  by_cases hc : c ∈ Set.range (Algebra.denote : Term → Observation.Behavior)
  · simp [Set.indicator, hc]
  · simp [Set.indicator, hc, G.fiberWeight_eq_zero_of_not_represented hc]

theorem summable_fiberWeight_represented (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun c : RepresentedBehavior => G.fiberWeight c.1) :=
  (ENNReal.summable_toReal (by
    rw [G.tsum_ofReal_fiberWeight_represented critical]
    exact ENNReal.ofReal_ne_top)).congr fun c =>
    ENNReal.toReal_ofReal (G.fiberWeight_nonneg c.1)

theorem tsum_fiberWeight_represented (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' c : RepresentedBehavior, G.fiberWeight c.1 = G.totalWeight := by
  have h1 := ENNReal.ofReal_tsum_of_nonneg (f := fun c : RepresentedBehavior => G.fiberWeight c.1)
    (fun c => G.fiberWeight_nonneg c.1) (G.summable_fiberWeight_represented critical)
  have hall : ENNReal.ofReal (∑' c : RepresentedBehavior, G.fiberWeight c.1) =
      ENNReal.ofReal G.totalWeight :=
    h1.trans (G.tsum_ofReal_fiberWeight_represented critical)
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun c : RepresentedBehavior => G.fiberWeight_nonneg c.1)
    (G.totalWeight_pos critical).le).mp hall

/-- **Theorem B (Corollary 2, boosted quotient sum):** For any choice of
representatives `rep : RepresentedBehavior → Term` in the normalizable regime
`4 * G.app * G.leafWeight ≤ 1`, the exponentially boosted representative weights
are summable and bounded by `G.totalWeight`. -/
theorem summable_boosted_representatives (critical : 4 * G.app * G.leafWeight ≤ 1)
    (rep : RepresentedBehavior → Term)
    (hrep : ∀ c : RepresentedBehavior, (Algebra.denote (rep c) : Observation.Behavior) = c.1) :
    Summable (fun c : RepresentedBehavior =>
      G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ))) ∧
    ∑' c : RepresentedBehavior,
      G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ)) ≤ G.totalWeight := by
  have hnonneg : ∀ c : RepresentedBehavior,
      0 ≤ G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ)) := fun c => by
    rw [zpow_neg, zpow_natCast]
    exact mul_nonneg (G.weight_pos _).le (inv_nonneg.mpr (pow_nonneg (G.one_sub_delta_pos critical).le _))
  have hle : ∀ c : RepresentedBehavior,
      G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ)) ≤ G.fiberWeight c.1 := fun c => by
    simpa only [hrep c] using G.weight_mul_neutral_degeneracy_le_fiberWeight critical (rep c)
  have hsum : Summable (fun c : RepresentedBehavior =>
      G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ))) :=
    Summable.of_nonneg_of_le hnonneg hle (G.summable_fiberWeight_represented critical)
  refine ⟨hsum, ?_⟩
  calc
    ∑' c : RepresentedBehavior,
        G.weight (rep c) * (1 - G.delta) ^ (-((rep c).leafCount : ℤ))
        ≤ ∑' c : RepresentedBehavior, G.fiberWeight c.1 :=
          hsum.tsum_le_tsum hle (G.summable_fiberWeight_represented critical)
    _ = G.totalWeight := G.tsum_fiberWeight_represented critical

/-! ### Uniform size-discounted weights and explicit criticality gap -/

/-- Grammar with uniform leaf weight `exp(-β)` and unit application weight,
producing `weight t = exp(-β * t.leafCount)`. -/
noncomputable def uniformSizeGrammar (β : ℝ) : GrammarWeights where
  s := Real.exp (-β)
  k := Real.exp (-β)
  j := Real.exp (-β)
  app := 1
  s_pos := Real.exp_pos _
  k_pos := Real.exp_pos _
  j_pos := Real.exp_pos _
  app_pos := zero_lt_one

theorem uniformSizeGrammar_weight (β : ℝ) (t : Term) :
    (uniformSizeGrammar β).weight t = Real.exp (-β * (t.leafCount : ℝ)) := by
  induction t with
  | s | k | j => simp [uniformSizeGrammar, weight]
  | app f x ihf ihx =>
    rw [weight, ihf, ihx]
    change 1 * (Real.exp (-β * (f.leafCount : ℝ)) * Real.exp (-β * (x.leafCount : ℝ))) = _
    rw [one_mul, ← Real.exp_add, Term.leafCount_app, Nat.cast_add]
    ring_nf

theorem uniformSizeGrammar_leafWeight (β : ℝ) :
    (uniformSizeGrammar β).leafWeight = 3 * Real.exp (-β) := by
  unfold leafWeight uniformSizeGrammar
  ring

private theorem uniformSizeGrammar_critical_at_log_twelve :
    4 * (uniformSizeGrammar (Real.log 12)).app * (uniformSizeGrammar (Real.log 12)).leafWeight = 1 := by
  rw [uniformSizeGrammar_leafWeight]
  change 4 * 1 * (3 * Real.exp (-Real.log 12)) = 1
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
  norm_num

private theorem uniformSizeGrammar_totalWeight_at_log_twelve :
    (uniformSizeGrammar (Real.log 12)).totalWeight = 1 / 2 := by
  have h := (uniformSizeGrammar (Real.log 12)).totalWeight_at_critical
    uniformSizeGrammar_critical_at_log_twelve
  change 2 * 1 * (uniformSizeGrammar (Real.log 12)).totalWeight = 1 at h
  linarith

private theorem uniformSizeGrammar_delta_at_log_twelve :
    (uniformSizeGrammar (Real.log 12)).delta = 1 / 24 := by
  unfold delta
  rw [uniformSizeGrammar_totalWeight_at_log_twelve]
  change 1 ^ 2 * Real.exp (-Real.log 12) * (1 / 2) = 1 / 24
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
  norm_num

/-- **Theorem B (Explicit strict criticality gap for uniform size-discounted
weights):** For any inverse temperature `β` in the strictly nonempty interval
`[log (23 / 2), log 12)` and any choice of representatives
`rep : RepresentedBehavior → Term`:
1. The raw partition function `fun t => exp(-β * L(t))` is not summable (and
   every represented fiber diverges).
2. The quotient partition function `fun c => exp(-β * L(rep c))` is summable
   with sum at most `1 / 2`. -/
theorem strict_criticality_gap_uniformSize
    {β : ℝ} (hlo : Real.log (23 / 2) ≤ β) (hhi : β < Real.log 12)
    (rep : RepresentedBehavior → Term)
    (hrep : ∀ c : RepresentedBehavior, (Algebra.denote (rep c) : Observation.Behavior) = c.1) :
    ¬ Summable (fun t : Term => Real.exp (-β * (t.leafCount : ℝ))) ∧
    Summable (fun c : RepresentedBehavior => Real.exp (-β * ((rep c).leafCount : ℝ))) ∧
    ∑' c : RepresentedBehavior, Real.exp (-β * ((rep c).leafCount : ℝ)) ≤ 1 / 2 := by
  have hsuper : 1 < 4 * (uniformSizeGrammar β).app * (uniformSizeGrammar β).leafWeight := by
    rw [uniformSizeGrammar_leafWeight]
    change 1 < 4 * 1 * (3 * Real.exp (-β))
    have hexp : Real.exp (-Real.log 12) < Real.exp (-β) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hhi)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)] at hexp
    linarith
  have hraw : ¬ Summable (fun t : Term => Real.exp (-β * (t.leafCount : ℝ))) := by
    simpa only [← uniformSizeGrammar_weight β] using
      (uniformSizeGrammar β).not_summable_weight_of_supercritical hsuper
  let G₀ := uniformSizeGrammar (Real.log 12)
  have hcrit : 4 * G₀.app * G₀.leafWeight ≤ 1 := uniformSizeGrammar_critical_at_log_twelve.le
  obtain ⟨hsum₀, hle₀⟩ := G₀.summable_boosted_representatives hcrit rep hrep
  have hterm_le : ∀ c : RepresentedBehavior,
      Real.exp (-β * ((rep c).leafCount : ℝ)) ≤
        G₀.weight (rep c) * (1 - G₀.delta) ^ (-((rep c).leafCount : ℤ)) := by
    intro c
    have hboost : G₀.weight (rep c) * (1 - G₀.delta) ^ (-((rep c).leafCount : ℤ)) =
        Real.exp (-Real.log (23 / 2) * ((rep c).leafCount : ℝ)) := by
      rw [uniformSizeGrammar_weight, uniformSizeGrammar_delta_at_log_twelve,
          zpow_neg, zpow_natCast, ← inv_pow]
      have h1 : (1 - (1 / 24 : ℝ))⁻¹ = 24 / 23 := by norm_num
      rw [h1]
      have h2 : ((24 / 23 : ℝ)) ^ (rep c).leafCount =
          Real.exp (((rep c).leafCount : ℝ) * Real.log (24 / 23)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 24 / 23)]
      rw [h2, ← Real.exp_add]
      congr 1
      have hlog : Real.log (23 / 2) = Real.log 12 - Real.log (24 / 23) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      rw [hlog]
      ring
    rw [hboost]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlo) (Nat.cast_nonneg _))
  have hsum : Summable (fun c : RepresentedBehavior => Real.exp (-β * ((rep c).leafCount : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm_le hsum₀
  refine ⟨hraw, hsum, ?_⟩
  calc
    ∑' c : RepresentedBehavior, Real.exp (-β * ((rep c).leafCount : ℝ))
        ≤ ∑' c : RepresentedBehavior,
            G₀.weight (rep c) * (1 - G₀.delta) ^ (-((rep c).leafCount : ℤ)) :=
          hsum.tsum_le_tsum hterm_le hsum₀
    _ ≤ G₀.totalWeight := hle₀
    _ = 1 / 2 := uniformSizeGrammar_totalWeight_at_log_twelve

end GrammarWeights
end Hstar.Diffusion
