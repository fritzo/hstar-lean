module

public import Hstar.Diffusion.BehavioralMetric
public import Hstar.ForMathlib.MarkovResistance
import Hstar.ForMathlib.MarkovPathCapacity

/-!
# Behavioral loss and tilted search

Metropolis tilt accepts all moves that lower the behavioral loss. A finite
quotient path below the target has an explicit capacity certificate if its
selector wrappers fit in the syntax space. The bound charges grammar
weights and sizes of the representatives used on each edge.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

theorem tilt_flow_eq_of_loss_le (loss : α → ℝ) {x y : α} (hne : x ≠ y)
    (down : loss y ≤ loss x) :
    (C.tilt loss).flow x y =
      C.flow x y * Real.exp (-loss x) / C.mean (fun a => Real.exp (-loss a)) := by
  rw [tilt, reweight, C.reweightOn_flow_ne _ _ _ _ _ hne]
  congr 2
  exact min_eq_left (Real.exp_le_exp.mpr (neg_le_neg down))

/-- A move that lowers the loss retains its full original transition
probability after tilting. -/
theorem tilt_kernel_eq_of_loss_le (loss : α → ℝ) {x y : α} (hne : x ≠ y)
    (down : loss y ≤ loss x) :
    (C.tilt loss).kernel x y = C.kernel x y := by
  rw [tilt, reweight, C.reweightOn_kernel_ne _ _ _ _ _ hne]
  change C.kernel x y * min 1 (Real.exp (-loss y) / Real.exp (-loss x)) = C.kernel x y
  rw [min_eq_left ((le_div_iff₀ (Real.exp_pos _)).mpr (by
    rw [one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg down))), mul_one]

end Hstar.ReversibleChain

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

variable (G : GrammarWeights)

/-- Loss with separate costs for false positive and missed observations. -/
noncomputable def behavioralLoss (falsePositive missed : ℝ) (x target : Observation.Behavior) : ℝ :=
  falsePositive * G.directedDist x target + missed * G.directedDist target x

theorem behavioralLoss_eq_of_le (falsePositive missed : ℝ) {x target : Observation.Behavior}
    (h : x ≤ target) : G.behavioralLoss falsePositive missed x target =
      missed * G.behavioralDist x target := by
  simp [behavioralLoss, behavioralDist, G.directedDist_eq_zero_of_le h]

variable {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
include critical

/-- Below the target, every strict gain in information strictly lowers the
loss if a missed observation has positive cost. -/
theorem behavioralLoss_lt_of_lt (falsePositive : ℝ) {missed : ℝ} (positive : 0 < missed)
    {x y target : Observation.Behavior} (hxy : x < y) (hyt : y ≤ target) :
    G.behavioralLoss falsePositive missed y target < G.behavioralLoss falsePositive missed x target := by
  rw [G.behavioralLoss_eq_of_le falsePositive missed hyt,
    G.behavioralLoss_eq_of_le falsePositive missed (hxy.le.trans hyt),
    G.behavioralDist_add_of_le critical hxy.le hyt, mul_add]
  let := G.behavioralMetric critical
  have gap : 0 < dist x y := dist_pos.mpr hxy.ne
  change 0 < G.behavioralDist x y at gap
  rw [behavioralDist, G.directedDist_eq_zero_of_le hxy.le, zero_add] at gap
  exact lt_add_of_pos_right _ (mul_pos positive gap)

/-- For an increasing move, the cost of newly introduced false positives
and the benefit of newly covered target probes enter with opposite signs. -/
theorem behavioralLoss_sub_of_le (falsePositive missed : ℝ) {x z target : Observation.Behavior}
    (hxz : x ≤ z) :
    G.behavioralLoss falsePositive missed z target - G.behavioralLoss falsePositive missed x target =
      falsePositive * G.probeMass (fun c => lhsAccepts c z ∧ ¬ lhsAccepts c x ∧ ¬ lhsAccepts c target) -
      missed * G.probeMass (fun c => lhsAccepts c z ∧ ¬ lhsAccepts c x ∧ lhsAccepts c target) := by
  classical
  have gainedFalse : G.directedDist z target = G.directedDist x target +
      G.probeMass (fun c => lhsAccepts c z ∧ ¬ lhsAccepts c x ∧ ¬ lhsAccepts c target) := by
    unfold directedDist
    rw [← G.probeMass_add_of_disjoint critical]
    · congr 1
      funext c
      apply propext
      have mono := lhsAccepts_mono c hxz
      tauto
    · intro c
      tauto
  have gainedTrue : G.directedDist target x = G.directedDist target z +
      G.probeMass (fun c => lhsAccepts c z ∧ ¬ lhsAccepts c x ∧ lhsAccepts c target) := by
    unfold directedDist
    rw [← G.probeMass_add_of_disjoint critical]
    · congr 1
      funext c
      apply propext
      have mono := lhsAccepts_mono c hxz
      tauto
    · intro c
      tauto
  simp only [behavioralLoss, gainedFalse, gainedTrue]
  ring

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

omit critical in
/-- A covered selector edge contributes this much flow to the quotient.
Its representatives can be chosen separately for each edge. -/
theorem quotient_leafWalk_selector_flow_ge (read : α ↪ Term) (q : α → β)
    (hq : Function.Surjective q) (x y u v : α)
    (left : read u = wrap Term.firstSelector (read x) (read y))
    (right : read v = wrap Term.secondSelector (read x) (read y))
    (hu : q u = q x) (hv : q v = q y) :
    G.bridgeCoefficient read x y * G.mass read x * G.mass read y ≤
      ((G.leafWalk read).quotient q hq).flow (q x) (q y) := by
  classical
  rw [← G.selector_flow_eq read x y left right]
  simpa only [Finset.sum_singleton] using (G.leafWalk read).sum_flow_le_quotient_flow
    q hq (q x) (q y) {(u, v)} (by
      intro e he
      obtain rfl := Finset.mem_singleton.mp he
      exact ⟨hu, hv⟩)

omit critical in
private theorem wrapper_choices_pos (x y : Term) :
    0 < ((wrap Term.firstSelector x y).leafChoices : ℝ) := by
  rw [wrapped_leafChoices]
  positivity

omit critical in
/-- Stationary contribution of a selector wrapper before the behavioral
tilt. Its numerator is proportional to the weights of the two chosen
representatives, and its denominator to the number of leaves in the wrapper. -/
theorem bridgeFlow_eq (read : α ↪ Term) (x y : α) :
    G.bridgeCoefficient read x y * G.mass read x * G.mass read y =
      min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector) *
        G.weight (read x) * G.weight (read y) /
        (G.partition read * ((wrap Term.firstSelector (read x) (read y)).leafChoices : ℝ)) := by
  unfold bridgeCoefficient mass
  field_simp [(G.partition_pos read).ne', (wrapper_choices_pos _ _).ne']

omit critical in
theorem bridgeFlow_pos (read : α ↪ Term) (x y : α) :
    0 < G.bridgeCoefficient read x y * G.mass read x * G.mass read y := by
  rw [G.bridgeFlow_eq]
  have selector (sel : Term) : 0 < G.selectorFactor sel :=
    mul_pos (sq_pos_of_pos G.app_pos) (G.weight_pos sel)
  exact div_pos (mul_pos (mul_pos (lt_min (selector _) (selector _)) (G.weight_pos _)) (G.weight_pos _))
    (mul_pos (G.partition_pos read) (wrapper_choices_pos _ _))

omit critical [Fintype β] in
/-- Within a fixed syntax space, extracting representatives of greater
grammar weight and fewer applications strengthens the selector certificate.
Class equality and availability of the new wrappers must be checked
when applying this comparison to a quotient edge. -/
theorem bridgeFlow_le_of_weight_le_of_appCount_le (read : α ↪ Term) {x y x' y' : α}
    (wx : G.weight (read x) ≤ G.weight (read x')) (wy : G.weight (read y) ≤ G.weight (read y'))
    (sx : (read x').appCount ≤ (read x).appCount) (sy : (read y').appCount ≤ (read y).appCount) :
    G.bridgeCoefficient read x y * G.mass read x * G.mass read y ≤
      G.bridgeCoefficient read x' y' * G.mass read x' * G.mass read y' := by
  simp only [G.bridgeFlow_eq]
  have nonneg (sel : Term) : 0 ≤ G.selectorFactor sel :=
    mul_nonneg (sq_nonneg _) (G.weight_pos _).le
  have denom (a b : α) : 0 < G.partition read *
      ((wrap Term.firstSelector (read a) (read b)).leafChoices : ℝ) :=
    mul_pos (G.partition_pos read) (wrapper_choices_pos _ _)
  refine (div_le_div_of_nonneg_right ?_ (denom _ _).le).trans
    (div_le_div_of_nonneg_left ?_ (denom _ _) ?_)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left wx (le_min (nonneg _) (nonneg _))) wy
      (G.weight_pos _).le (mul_nonneg (le_min (nonneg _) (nonneg _)) (G.weight_pos _).le)
  · exact mul_nonneg (mul_nonneg (le_min (nonneg _) (nonneg _)) (G.weight_pos _).le) (G.weight_pos _).le
  · apply mul_le_mul_of_nonneg_left _ (G.partition_pos read).le
    simp only [wrapped_leafChoices]
    exact_mod_cast (show 2 * ((read x').appCount + (read y').appCount + 6) ≤
      2 * ((read x).appCount + (read y).appCount + 6) by omega)

/-- A finite path that strictly increases the behavior below the target
has a capacity lower bound after exponential tilt. Each edge uses covered
wrappers of any two representatives of its successive classes. On that
edge, the tilted flow certificate uses the likelihood at its source. -/
theorem tilted_leafQuotient_capacity_of_behavioral_path (read : α ↪ Term)
    (q : α → β) (hq : Function.Surjective q) (observe : β → Observation.Behavior)
    (target : Observation.Behavior) (falsePositive : ℝ) {missed : ℝ} (positive : 0 < missed)
    (p : ℕ → β) {n : ℕ} (B : Set β) (outside : p 0 ∉ B) (ends : p n ∈ B)
    (increases : StrictMonoOn (observe ∘ p) (Set.Iic n))
    (below : ∀ i ≤ n, observe (p i) ≤ target)
    (x y : ℕ → α)
    (rep : ∀ i < n, q (x i) = p i ∧ q (y i) = p (i + 1))
    (available : ∀ i < n, ∃ u v : α,
      read u = wrap Term.firstSelector (read (x i)) (read (y i)) ∧
      read v = wrap Term.secondSelector (read (x i)) (read (y i)) ∧
      q u = p i ∧ q v = p (i + 1)) :
    let C := (G.leafWalk read).quotient q hq
    let loss a := G.behavioralLoss falsePositive missed (observe a) target
    let b i := G.bridgeCoefficient read (x i) (y i) * G.mass read (x i) * G.mass read (y i) *
      Real.exp (-loss (p i)) / C.mean (fun a => Real.exp (-loss a))
    (∑ i ∈ Finset.range n, (b i)⁻¹)⁻¹ ≤ (C.tilt loss).capacity {p 0} B := by
  intro C loss b
  have simple : Set.InjOn p (Set.Iic n) :=
    fun _ hi _ hj eq => increases.injOn hi hj (congrArg observe eq)
  have normalizer : 0 < C.mean (fun a => Real.exp (-loss a)) := C.mean_pos _ (fun _ => Real.exp_pos _)
  apply (C.tilt loss).inv_sum_inv_le_capacity_of_path p outside ends simple b
  · intro i _
    exact div_pos (mul_pos (G.bridgeFlow_pos read (x i) (y i)) (Real.exp_pos _)) normalizer
  · intro i hi
    have grow : observe (p i) < observe (p (i + 1)) :=
      increases (Set.mem_Iic.mpr (le_of_lt hi)) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.lt_succ_self i)
    have down : loss (p (i + 1)) < loss (p i) :=
      G.behavioralLoss_lt_of_lt critical falsePositive positive grow (below (i + 1) (Nat.succ_le_of_lt hi))
    rw [C.tilt_flow_eq_of_loss_le loss (fun eq => grow.ne (congrArg observe eq)) down.le]
    obtain ⟨u, v, hu, hv, qu, qv⟩ := available i hi
    obtain ⟨qx, qy⟩ := rep i hi
    have flow := G.quotient_leafWalk_selector_flow_ge read q hq (x i) (y i) u v
      hu hv (qu.trans qx.symm) (qv.trans qy.symm)
    rw [qx, qy] at flow
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right flow (Real.exp_pos _).le) normalizer.le

end Hstar.Diffusion.GrammarWeights
