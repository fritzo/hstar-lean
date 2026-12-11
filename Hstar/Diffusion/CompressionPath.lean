module

public import Hstar.Diffusion.CompressionLearning
import Hstar.ForMathlib.MarkovPathCapacity
public import Hstar.ForMathlib.MarkovResistance
import Hstar.Diffusion.BehavioralSearch

/-!
# Compression slack in a selector path

Re-extracting equal representatives keeps the path of classes unchanged.
A size bound bounds the selector's number of leaf choices. A production
weight bound controls the numerator of each edge flow. These two bounds
can be certified separately.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Term

/-- Repeat a join with the original term. The behavior is unchanged and
the number of applications increases by a fixed amount each time. -/
def repeatedJoin (t : Term) : ℕ → Term
  | 0 => t
  | n + 1 => .app (.app .j (t.repeatedJoin n)) t

theorem repeatedJoin_denote (t : Term) (n : ℕ) :
    (Algebra.denote (t.repeatedJoin n) : Observation.Behavior) = Algebra.denote t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Observation.Behavior.app
      (Observation.Behavior.app (Algebra.denote .j) (Algebra.denote (t.repeatedJoin n)))
      (Algebra.denote t) = _
    rw [Observation.Behavior.j_apply, ih, sup_idem]

theorem repeatedJoin_appCount (t : Term) (n : ℕ) :
    (t.repeatedJoin n).appCount = t.appCount + n * (t.appCount + 2) := by
  induction n with
  | zero => simp [repeatedJoin]
  | succ n ih =>
    simp only [repeatedJoin, appCount, Nat.zero_add, ih, Nat.succ_mul]
    omega

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

theorem repeatedJoin_weight (t : Term) (n : ℕ) :
    G.weight (t.repeatedJoin n) = G.weight t * (G.app ^ 2 * G.j * G.weight t) ^ n := by
  induction n with
  | zero => simp [Term.repeatedJoin]
  | succ n ih =>
    simp only [Term.repeatedJoin, weight, ih, pow_succ]
    ring

/-- Under the summable grammar condition, repeating a semantically redundant
join reduces the raw grammar weight by at least a factor of eight each time. -/
theorem repeatedJoin_weight_le (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) (n : ℕ) :
    G.weight (t.repeatedJoin n) ≤ G.weight t * (1 / 8 : ℝ) ^ n := by
  have total : G.totalWeight ≤ 2 * G.leafWeight :=
    le_of_tendsto' (G.tendsto_depthPartition critical) (G.depthPartition_le critical)
  have raw : G.weight t ≤ G.totalWeight :=
    (G.summable_weight critical).le_tsum t (fun u _ => (G.weight_pos u).le)
  have leaf : G.j ≤ G.leafWeight := by
    unfold leafWeight
    linarith [G.s_pos, G.k_pos]
  have appLeaf : G.app * G.leafWeight ≤ 1 / 4 := by linarith
  have factor : G.app ^ 2 * G.j * G.weight t ≤ 1 / 8 := by
    calc
      _ ≤ G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) :=
        mul_le_mul (mul_le_mul_of_nonneg_left leaf (sq_nonneg _)) (raw.trans total)
          (G.weight_pos t).le (mul_nonneg (sq_nonneg _) G.leafWeight_pos.le)
      _ = 2 * (G.app * G.leafWeight) ^ 2 := by ring
      _ ≤ _ := by
        have square := pow_le_pow_left₀ (mul_pos G.app_pos G.leafWeight_pos).le appLeaf 2
        linarith
  rw [G.repeatedJoin_weight]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg _) G.j_pos.le) (G.weight_pos _).le) factor n)
    (G.weight_pos _).le

/-- A certificate of additive slack in negative log weight gives a
multiplicative lower bound on the representative's grammar weight. -/
theorem weight_ge_of_descriptionLength_slack (t : Term) {w slack : ℝ} (hw : 0 < w)
    (quality : descriptionLength (G.weight t) ≤ descriptionLength w + slack) :
    w * Real.exp (-slack) ≤ G.weight t := by
  apply (Real.log_le_log_iff (mul_pos hw (Real.exp_pos _)) (G.weight_pos t)).mp ?_
  rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold descriptionLength at quality
  linarith

/-- Logarithmic loss of log weight costs only an inverse polynomial in
the grammar weight. -/
theorem weight_ge_of_logarithmic_slack (t : Term) {w scale : ℝ} (hw : 0 < w) (hs : 0 < scale)
    (degree : ℕ) (quality : descriptionLength (G.weight t) ≤
      descriptionLength w + (degree : ℝ) * Real.log scale) :
    w / scale ^ degree ≤ G.weight t := by
  have h := G.weight_ge_of_descriptionLength_slack t hw quality
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs, ← div_eq_mul_inv] at h
  exact h

/-- Even an arbitrary certified gain in raw prior can accompany a lossy
projection that strictly increases convergence behavior. Padding the
smaller behavior leaves the behavioral error unchanged. -/
theorem exists_weightImproving_lossy_pair (subcritical : 4 * G.app * G.leafWeight < 1)
    {ε gain : ℝ} (tolerance : 0 < ε) (gainPos : 0 < gain) :
    ∃ t u : Term, (Algebra.denote t : Observation.Behavior) < Algebra.denote u ∧
      0 < G.behavioralDist (Algebra.denote t) (Algebra.denote u) ∧
      G.behavioralDist (Algebra.denote t) (Algebra.denote u) ≤ ε ∧
      gain * G.weight t ≤ G.weight u := by
  obtain ⟨read, compress, lt, step, _, _, close, apart⟩ :=
    G.exists_lossy_projection subcritical tolerance
  obtain ⟨x, hx⟩ := Observation.Behavior.exists_term (read false)
  obtain ⟨y, hy⟩ := Observation.Behavior.exists_term (read true)
  have limit : Filter.Tendsto (fun n : ℕ => (gain * G.weight x) * (1 / 8 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 8 : ℝ)) (by norm_num))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (limit.eventually_lt_const (G.weight_pos y))
  refine ⟨x.repeatedJoin n, y, ?_, ?_, ?_, ?_⟩
  · rwa [Term.repeatedJoin_denote, hx, hy]
  · rwa [Term.repeatedJoin_denote, hx, hy]
  · simpa only [Term.repeatedJoin_denote, hx, hy, step] using close false
  · exact (mul_le_mul_of_nonneg_left (G.repeatedJoin_weight_le subcritical.le x n) gainPos.le).trans
      (by rw [← mul_assoc]; exact (hn n le_rfl).le)

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

/-- Uniform bound for a selector edge when both representatives have at
most budget applications and weight at least floor. -/
noncomputable def selectorFlowFloor (read : α ↪ Term) (budget : ℕ) (floor : ℝ) : ℝ :=
  min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector) *
    floor ^ 2 / (G.partition read * (4 * (budget : ℝ) + 12))

theorem selectorFlowFloor_le_bridge (read : α ↪ Term) (budget : ℕ) {floor : ℝ}
    (floorNonneg : 0 ≤ floor) (x y : α)
    (wx : floor ≤ G.weight (read x)) (wy : floor ≤ G.weight (read y))
    (sx : (read x).appCount ≤ budget) (sy : (read y).appCount ≤ budget) :
    G.selectorFlowFloor read budget floor ≤ G.bridgeCoefficient read x y * G.mass read x * G.mass read y := by
  let factor := min (G.selectorFactor Term.firstSelector) (G.selectorFactor Term.secondSelector)
  have factorNonneg : 0 ≤ factor := le_min
    (mul_nonneg (sq_nonneg _) (G.weight_pos _).le) (mul_nonneg (sq_nonneg _) (G.weight_pos _).le)
  have pos : 0 < G.partition read * ((wrap Term.firstSelector (read x) (read y)).leafChoices : ℝ) := by
    rw [wrapped_leafChoices]
    exact mul_pos (G.partition_pos read) (by positivity)
  have den : G.partition read * ((wrap Term.firstSelector (read x) (read y)).leafChoices : ℝ) ≤
      G.partition read * (4 * (budget : ℝ) + 12) := by
    apply mul_le_mul_of_nonneg_left _ (G.partition_pos read).le
    rw [wrapped_leafChoices]
    push_cast
    have h₁ : ((read x).appCount : ℝ) ≤ budget := by exact_mod_cast sx
    have h₂ : ((read y).appCount : ℝ) ≤ budget := by exact_mod_cast sy
    linarith
  rw [G.bridgeFlow_eq]
  unfold selectorFlowFloor
  exact (div_le_div_of_nonneg_left (mul_nonneg factorNonneg (sq_nonneg _)) pos den).trans
    (div_le_div_of_nonneg_right
      (by
        simpa only [sq, ← mul_assoc] using
          mul_le_mul_of_nonneg_left (mul_le_mul wx wy floorNonneg (G.weight_pos _).le) factorNonneg)
      pos.le)

theorem selectorFlowFloor_pos (read : α ↪ Term) (budget : ℕ) {floor : ℝ} (pos : 0 < floor) :
    0 < G.selectorFlowFloor read budget floor := by
  have selector (term : Term) : 0 < G.selectorFactor term :=
    mul_pos (sq_pos_of_pos G.app_pos) (G.weight_pos _)
  exact div_pos (mul_pos (lt_min (selector _) (selector _)) (sq_pos_of_pos pos))
    (mul_pos (G.partition_pos read) (by positivity))

/-- A covered simple quotient path of length n with compressed representatives
has reciprocal capacity at most n divided by the common certified tilted
flow. Slack is measured separately in applications and negative log weight. -/
theorem compressed_path_capacity_ge (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (p : ℕ → β) {n : ℕ} (simple : Set.InjOn p (Set.Iic n))
    (B : Set β) (outside : p 0 ∉ B) (ends : p n ∈ B)
    (loss : β → ℝ) (lossNonneg : ∀ b, 0 ≤ loss b)
    (barrier : ℝ) (bounded : ∀ i < n, loss (p i) ≤ barrier)
    (down : ∀ i < n, loss (p (i + 1)) ≤ loss (p i))
    (budget sizeSlack : ℕ) {w : ℝ} (hw : 0 < w) (logSlack : ℝ)
    (x y : ℕ → α)
    (rep : ∀ i < n, q (x i) = p i ∧ q (y i) = p (i + 1))
    (size : ∀ i < n, (read (x i)).appCount ≤ budget + sizeSlack ∧
      (read (y i)).appCount ≤ budget + sizeSlack)
    (weight : ∀ i < n, descriptionLength (G.weight (read (x i))) ≤ descriptionLength w + logSlack ∧
      descriptionLength (G.weight (read (y i))) ≤ descriptionLength w + logSlack)
    (wrappers : ∀ i < n, ∃ u v : α, read u = wrap Term.firstSelector (read (x i)) (read (y i)) ∧
      read v = wrap Term.secondSelector (read (x i)) (read (y i)) ∧ q u = p i ∧ q v = p (i + 1)) :
    G.selectorFlowFloor read (budget + sizeSlack) (w * Real.exp (-logSlack)) *
      Real.exp (-barrier) / n ≤
      (((G.leafWalk read).quotient q hq).tilt loss).capacity {p 0} B := by
  classical
  let C := (G.leafWalk read).quotient q hq
  let w' := w * Real.exp (-logSlack)
  let b := G.selectorFlowFloor read (budget + sizeSlack) w' * Real.exp (-barrier)
  have wPos : 0 < w' := mul_pos hw (Real.exp_pos _)
  have bPos : 0 < b := mul_pos (G.selectorFlowFloor_pos read _ wPos) (Real.exp_pos _)
  let Z := C.mean fun a => Real.exp (-loss a)
  have zPos : 0 < Z := C.mean_pos _ fun _ => Real.exp_pos _
  have zLe : Z ≤ 1 := by
    change ∑ a, C.mass a * Real.exp (-loss a) ≤ 1
    rw [← C.mass_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (C.mass_pos a).le
      (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (neg_nonpos.mpr (lossNonneg a)))
  have edges (i : ℕ) (hi : i < n) : b ≤ (C.tilt loss).flow (p i) (p (i + 1)) := by
    obtain ⟨u, v, hu, hv, qu, qv⟩ := wrappers i hi
    obtain ⟨qx, qy⟩ := rep i hi
    have flow := G.quotient_leafWalk_selector_flow_ge read q hq (x i) (y i) u v
      hu hv (qu.trans qx.symm) (qv.trans qy.symm)
    rw [qx, qy] at flow
    have sz := size i hi
    have qual := weight i hi
    have lower := (G.selectorFlowFloor_le_bridge read _ wPos.le (x i) (y i)
      (G.weight_ge_of_descriptionLength_slack _ hw qual.1)
      (G.weight_ge_of_descriptionLength_slack _ hw qual.2) sz.1 sz.2).trans flow
    have ne : p i ≠ p (i + 1) := fun eq =>
      (Nat.ne_of_lt (Nat.lt_succ_self _)) (simple (le_of_lt hi) (Nat.succ_le_of_lt hi) eq)
    rw [C.tilt_flow_eq_of_loss_le loss ne (down i hi)]
    apply (le_div_iff₀ zPos).mpr
    exact (mul_le_of_le_one_right bPos.le zLe).trans
      (mul_le_mul lower (Real.exp_le_exp.mpr (neg_le_neg (bounded i hi)))
        (Real.exp_pos _).le (C.flow_nonneg _ _))
  have lower := (C.tilt loss).inv_sum_inv_le_capacity_of_path p outside ends simple (fun _ => b)
    (fun _ _ => bPos) edges
  change b / n ≤ (C.tilt loss).capacity {p 0} B
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv, inv_inv,
    mul_comm (b : ℝ), div_eq_mul_inv] using lower

end Hstar.Diffusion.GrammarWeights
