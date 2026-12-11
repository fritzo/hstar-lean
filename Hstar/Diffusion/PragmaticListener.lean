module

public import Hstar.Diffusion.PragmaticScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity.Finset

/-!
# Rational Speech Acts on finite supports

The listener update is a speaker row normalization followed by Bayesian
column normalization. At rationality one it agrees with positive
matrix scaling. At rationality two, a two-by-two example has two distinct
signaling limits from positive literal matrices and a third, mixed fixed point.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Hstar.Diffusion.PragmaticScaling

variable {W U : Type*} [Fintype W] [Fintype U]

/-- Speaker weights raise the listener probability to the rationality
parameter. Utterance weights include the cost discount. -/
noncomputable def speaker (rationality : ℝ) (utterance : U → ℝ) (L : W → U → ℝ) (w : W) (u : U) : ℝ :=
  (utterance u * L w u ^ rationality) / (∑ v, utterance v * L w v ^ rationality)

/-- Update each listener column using the world prior and the speaker row. -/
noncomputable def listenerStep (rationality : ℝ) (prior : W → ℝ) (utterance : U → ℝ)
    (L : W → U → ℝ) (w : W) (u : U) : ℝ :=
  (prior w * speaker rationality utterance L w u) /
    (∑ z, prior z * speaker rationality utterance L z u)

/-- The listener represented by the world log multipliers of the likelihood matrix. -/
noncomputable def scaledListener (A : W → U → ℝ) (x : W → ℝ) (w : W) (u : U) : ℝ :=
  (A w u * Real.exp (x w)) / (∑ z, A z u * Real.exp (x z))

omit [Fintype U] in
private theorem scaledListener_shift (A : W → U → ℝ) (x : W → ℝ) (c : ℝ) :
    scaledListener A (fun w => x w - c) = scaledListener A x := by
  funext w u
  simp only [scaledListener, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div,
    div_div_div_cancel_right₀ (Real.exp_pos c).ne']

variable [Nonempty W] [Nonempty U]

/-- One actual listener step at rationality one equals one scaling step. -/
theorem listenerStep_one (A : W → U → ℝ) (prior : W → ℝ) (utterance : U → ℝ)
    (reference : W) (positive : ∀ w u, 0 < A w u) (priorPos : ∀ w, 0 < prior w)
    (utterancePos : ∀ u, 0 < utterance u) (x : W → ℝ) :
    listenerStep 1 prior utterance (scaledListener A x) =
      scaledListener A (update A prior utterance reference x) := by
  change _ = scaledListener A (fun w => rawUpdate A prior utterance x w -
    rawUpdate A prior utterance x reference)
  rw [scaledListener_shift]
  let col (u : U) := ∑ z, A z u * Real.exp (x z)
  have colPos (u : U) : 0 < col u := Finset.sum_pos
    (fun z _ => mul_pos (positive z u) (Real.exp_pos _)) Finset.univ_nonempty
  let v (u : U) := utterance u / col u
  have vPos (u : U) : 0 < v u := div_pos (utterancePos u) (colPos u)
  let row (w : W) := ∑ u, A w u * v u
  have rowPos (w : W) : 0 < row w := Finset.sum_pos
    (fun u _ => mul_pos (positive w u) (vPos u)) Finset.univ_nonempty
  have expCol (u : U) :
      Real.exp (Real.log (utterance u) - logSum (fun u w => A w u) x u) = v u := by
    rw [Real.exp_sub, Real.exp_log (utterancePos u), logSum, Real.exp_log (colPos u)]
  have expRow (w : W) : Real.exp (rawUpdate A prior utterance x w) = prior w / row w := by
    rw [rawUpdate, Real.exp_sub, Real.exp_log (priorPos w), logSum]
    simp_rw [expCol]
    rw [Real.exp_log (rowPos w)]
  have speakerFormula (w : W) (u : U) :
      speaker 1 utterance (scaledListener A x) w u = A w u * v u / row w := by
    simp only [speaker, scaledListener, Real.rpow_one]
    have point (u : U) :
        utterance u * (A w u * Real.exp (x w) / col u) = A w u * v u * Real.exp (x w) := by
      dsimp only [v]
      ring
    change (utterance u * (A w u * Real.exp (x w) / col u)) /
      (∑ j, utterance j * (A w j * Real.exp (x w) / col j)) = _
    simp_rw [point]
    rw [← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_pos (x w)).ne'
  funext w u
  rw [listenerStep]
  simp_rw [speakerFormula]
  rw [scaledListener]
  simp_rw [expRow]
  have factor (z : W) : prior z * (A z u * v u / row z) = (A z u * (prior z / row z)) * v u := by ring
  simp_rw [factor]
  rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ (vPos u).ne'

omit [Fintype U] [Nonempty U] in
private theorem scaledListener_continuous (A : W → U → ℝ) (positive : ∀ w u, 0 < A w u) :
    Continuous (scaledListener A) := by
  refine continuous_pi fun w => continuous_pi fun u => ?_
  unfold scaledListener
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact (Finset.sum_pos (fun z _ => mul_pos (positive z u) (Real.exp_pos _)) Finset.univ_nonempty).ne'

/-- Within the positive scaling family of any fixed likelihood, rationality
one has a unique listener fixed point. Iteration from every point in that
family converges to it. The literal listener uses the log world prior. -/
theorem listener_one_existsUnique_converges (A : W → U → ℝ) (prior : W → ℝ) (utterance : U → ℝ)
    (reference : W) (positive : ∀ w u, 0 < A w u) (priorPos : ∀ w, 0 < prior w)
    (utterancePos : ∀ u, 0 < utterance u) :
    ∃ L, (∃ x, L = scaledListener A x) ∧ Function.IsFixedPt (listenerStep 1 prior utterance) L ∧
      (∀ y, Function.IsFixedPt (listenerStep 1 prior utterance) (scaledListener A y) →
        scaledListener A y = L) ∧
      ∀ y, Tendsto (fun n => (listenerStep 1 prior utterance)^[n] (scaledListener A y)) atTop (𝓝 L) := by
  obtain ⟨x, fix, _, lim⟩ := scaling_existsUnique_converges A prior utterance reference positive
  have commute : Function.Semiconj (scaledListener A) (update A prior utterance reference)
      (listenerStep 1 prior utterance) := fun y => (listenerStep_one A prior utterance reference
        positive priorPos utterancePos y).symm
  have conv (y : W → ℝ) : Tendsto (fun n => (listenerStep 1 prior utterance)^[n] (scaledListener A y))
      atTop (𝓝 (scaledListener A x)) := by
    have h := ((scaledListener_continuous A positive).tendsto x).comp (lim y)
    exact h.congr fun n => (commute.iterate_right n) y
  refine ⟨scaledListener A x, ⟨x, rfl⟩, ?_, fun y hy => ?_, conv⟩
  · exact (commute x).symm.trans (congrArg (scaledListener A) fix.eq)
  · apply tendsto_nhds_unique _ (conv y)
    exact tendsto_const_nhds.congr fun n => (hy.iterate n).eq.symm

/-- At rationality above one every strictly positive fixed listener is
uninformative: each column is the normalized world prior. Thus distinct
signaling conventions in the example occur on the boundary. -/
theorem positive_fixed_listener_eq_prior {r : ℝ} (hr : 1 < r)
    {prior : W → ℝ} {utterance : U → ℝ} {L : W → U → ℝ}
    (priorPos : ∀ w, 0 < prior w) (utterancePos : ∀ u, 0 < utterance u)
    (pos : ∀ w u, 0 < L w u) (normalized : ∀ u, ∑ w, L w u = 1)
    (fixed : Function.IsFixedPt (listenerStep r prior utterance) L) :
    ∀ w u, L w u = prior w / ∑ z, prior z := by
  let row (w : W) := ∑ u, utterance u * L w u ^ r
  let col (u : U) := ∑ w, prior w * speaker r utterance L w u
  have rowPos (w : W) : 0 < row w := Finset.sum_pos
    (fun u _ => mul_pos (utterancePos u) (Real.rpow_pos_of_pos (pos w u) r)) Finset.univ_nonempty
  have speakerPos (w : W) (u : U) : 0 < speaker r utterance L w u :=
    div_pos (mul_pos (utterancePos u) (Real.rpow_pos_of_pos (pos w u) r)) (rowPos w)
  have colPos (u : U) : 0 < col u := Finset.sum_pos
    (fun w _ => mul_pos (priorPos w) (speakerPos w u)) Finset.univ_nonempty
  have eq (w : W) (u : U) :
      L w u ^ (r - 1) = row w / prior w * (col u / utterance u) := by
    have f := congrFun (congrFun fixed.eq w) u
    change (prior w * (utterance u * L w u ^ r / row w)) / col u = L w u at f
    have cleared : prior w * utterance u * L w u ^ r = L w u * row w * col u := by
      calc
        _ = (prior w * (utterance u * L w u ^ r / row w) / col u) * (col u * row w) := by
          field_simp [(rowPos w).ne', (colPos u).ne']
        _ = _ := by rw [f]; ring
    rw [Real.rpow_sub (pos w u), Real.rpow_one, div_mul_div_comm, div_eq_div_iff
      (pos w u).ne' (mul_pos (priorPos w) (utterancePos u)).ne']
    linear_combination cleared
  let a (w : W) := (row w / prior w) ^ ((r - 1)⁻¹ : ℝ)
  let b (u : U) := (col u / utterance u) ^ ((r - 1)⁻¹ : ℝ)
  have aPos (w : W) : 0 < a w := Real.rpow_pos_of_pos (div_pos (rowPos w) (priorPos w)) _
  have sumPos : 0 < ∑ w, a w := Finset.sum_pos (fun w _ => aPos w) Finset.univ_nonempty
  have factors (w : W) (u : U) : L w u = a w * b u := by
    dsimp only [a, b]
    rw [← Real.mul_rpow (div_nonneg (rowPos w).le (priorPos w).le)
      (div_nonneg (colPos u).le (utterancePos u).le), ← eq, ← Real.rpow_mul (pos w u).le,
      mul_inv_cancel₀ (sub_pos.mpr hr).ne', Real.rpow_one]
  have constant (u : U) : b u = (∑ w, a w)⁻¹ := by
    have h := normalized u
    simp_rw [factors, ← Finset.sum_mul] at h
    exact eq_inv_of_mul_eq_one_right h
  have independent (w : W) (u v : U) : L w u = L w v := by
    rw [factors w u, factors w v, constant u, constant v]
  have uSum : 0 < ∑ u, utterance u := Finset.sum_pos (fun u _ => utterancePos u) Finset.univ_nonempty
  have speakerForm (w : W) (u : U) : speaker r utterance L w u = utterance u / ∑ v, utterance v := by
    unfold speaker
    have den : (∑ v, utterance v * L w v ^ r) = ∑ v, utterance v * L w u ^ r :=
      Finset.sum_congr rfl fun v _ => by rw [independent w v u]
    rw [den, ← Finset.sum_mul, mul_div_mul_right _ _ (Real.rpow_pos_of_pos (pos w u) r).ne']
  intro w u
  rw [← congrFun (congrFun fixed.eq w) u, listenerStep]
  simp_rw [speakerForm]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (div_pos (utterancePos u) uSum).ne']

/-- A symmetric two-world listener. The diagonal probability is `p`. -/
noncomputable def twoWorld (p : ℝ) (w u : Bool) : ℝ := if w = u then p else 1 - p

private theorem twoWorld_injective : Function.Injective twoWorld := by
  intro x y h
  simpa [twoWorld] using congrFun (congrFun h false) false

/-- The two-by-two family reduces to a scalar map at any positive rationality. -/
theorem twoWorld_step {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    listenerStep r (fun _ => 1) (fun _ => 1) (twoWorld p) =
      twoWorld (p ^ r / (p ^ r + (1 - p) ^ r)) := by
  have a := Real.rpow_nonneg hp.1 r
  have b := Real.rpow_nonneg (sub_nonneg.mpr hp.2) r
  have pos : 0 < p ^ r + (1 - p) ^ r := by
    by_cases h : p = 0
    · simp [h, Real.zero_rpow hr.ne']
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (lt_of_le_of_ne hp.1 (Ne.symm h)) r) b
  have rowSum : (p ^ r / (p ^ r + (1 - p) ^ r)) + ((1 - p) ^ r / (p ^ r + (1 - p) ^ r)) = 1 := by
    rw [← add_div, div_self pos.ne']
  have opposite : 1 - p ^ r / (p ^ r + (1 - p) ^ r) = (1 - p) ^ r / (p ^ r + (1 - p) ^ r) := by
    linarith only [rowSum]
  funext w u
  cases w <;> cases u <;>
    simp only [listenerStep, speaker, twoWorld, Fintype.sum_bool, one_mul, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, opposite] <;>
    simp only [add_comm ((1 - p) ^ r) (p ^ r), add_comm (((1 - p) ^ r) / (p ^ r + (1 - p) ^ r))
      (p ^ r / (p ^ r + (1 - p) ^ r)), rowSum, div_one]

/-- The two pure signaling conventions and the mixed listener are distinct
fixed points for every positive rationality, including one on the full
listener simplex. -/
theorem twoWorld_fixed_points {r : ℝ} (hr : 0 < r) :
    let F := listenerStep r (fun _ => 1) (fun _ => 1)
    Function.IsFixedPt F (twoWorld 0) ∧ Function.IsFixedPt F (twoWorld (1 / 2)) ∧
      Function.IsFixedPt F (twoWorld 1) ∧ twoWorld 0 ≠ twoWorld (1 / 2) ∧
      twoWorld (1 / 2) ≠ twoWorld 1 ∧ twoWorld 0 ≠ twoWorld 1 := by
  have middle : 0 < (1 / 2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have h : (1 / 2 : ℝ) ^ r / ((1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ r) = 1 / 2 := by
    field_simp [middle.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change listenerStep r _ _ (twoWorld 0) = _
    rw [twoWorld_step hr (by constructor <;> norm_num)]
    simp [Real.zero_rpow hr.ne']
  · change listenerStep r _ _ (twoWorld (1 / 2)) = _
    rw [twoWorld_step hr (by constructor <;> norm_num)]
    norm_num [h]
  · change listenerStep r _ _ (twoWorld 1) = _
    rw [twoWorld_step hr (by constructor <;> norm_num)]
    simp [Real.zero_rpow hr.ne']
  all_goals intro eq; have eq' := twoWorld_injective eq; norm_num at eq'

/-- A listener with exactly three supported edges. Its bipartite support
is connected through the first world and the second utterance. -/
noncomputable def threeEdges (p : ℝ) (w u : Bool) : ℝ :=
  if u then (if w then 1 - p else p) else (if w then 0 else 1)

/-- Connected support alone does not give an interior fixed point of the
rationality-one iteration. The positive edge between the first world and
the second utterance strictly decreases. -/
theorem connected_support_step_decreases {p : ℝ} (hp : 0 < p) (hle : p < 1) :
    listenerStep 1 (fun _ => 1) (fun _ => 1) (threeEdges p) =
      threeEdges (p / (1 + 2 * p)) ∧ p / (1 + 2 * p) < p := by
  have plus : 0 < 1 + p := by positivity
  have twice : 0 < 1 + 2 * p := by positivity
  refine ⟨?_, (div_lt_iff₀ twice).mpr ?_⟩
  · funext w u
    cases w <;> cases u <;>
      simp [listenerStep, speaker, threeEdges, Real.rpow_one] <;>
      field_simp [plus.ne', twice.ne', (sub_pos.mpr hle).ne'] <;> ring
  · nlinarith [sq_pos_of_pos hp]

/-- In the connected three-edge example, the supported mixed edge has
probability tending to zero at rationality one. -/
theorem connected_support_loses_edge {p : ℝ} (hp : 0 < p) (hle : p < 1) :
    Tendsto (fun n =>
      (listenerStep 1 (fun _ => 1) (fun _ => 1))^[n] (threeEdges p) false true) atTop (𝓝 0) := by
  let F := listenerStep 1 (fun _ : Bool => 1) (fun _ : Bool => 1)
  let value (n : ℕ) := p / (1 + (2 * p) * (n : ℝ))
  have denGe (n : ℕ) : 1 ≤ 1 + (2 * p) * (n : ℝ) := by
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have denPos (n : ℕ) : 0 < 1 + (2 * p) * (n : ℝ) := zero_lt_one.trans_le (denGe n)
  have range (n : ℕ) : 0 < value n ∧ value n < 1 := by
    exact ⟨div_pos hp (denPos n), (div_lt_one (denPos n)).mpr (hle.trans_le (denGe n))⟩
  have next (n : ℕ) : value n / (1 + 2 * value n) = value (n + 1) := by
    let d : ℝ := 1 + (2 * p) * (n : ℝ)
    have hd : d ≠ 0 := (denPos n).ne'
    change (p / d) / (1 + 2 * (p / d)) = _
    have denEq : 1 + 2 * (p / d) = (d + 2 * p) / d := by field_simp [hd]
    rw [denEq, div_div_div_cancel_right₀ hd]
    dsimp only [value, d]
    rw [Nat.cast_succ]
    congr 1
    ring
  have orbit (n : ℕ) : F^[n] (threeEdges p) = threeEdges (value n) := by
    induction n with
    | zero => simp [value]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← next]
      exact (connected_support_step_decreases (range n).1 (range n).2).1
  have denLim : Tendsto (fun n : ℕ => 1 + (2 * p) * (n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * p))
    intro n
    rw [mul_comm (n : ℝ)]
    exact le_add_of_nonneg_left zero_le_one
  have lim : Tendsto value atTop (𝓝 0) := tendsto_const_nhds.div_atTop denLim
  exact lim.congr fun n => by rw [orbit]; rfl

private noncomputable def oddsToProbability (t : ℝ) : ℝ := t / (1 + t)

private theorem oddsToProbability_range {t : ℝ} (ht : 0 ≤ t) :
    oddsToProbability t ∈ Set.Icc (0 : ℝ) 1 := by
  have den : 0 < 1 + t := by positivity
  exact ⟨div_nonneg ht den.le, (div_le_one den).mpr (by linarith)⟩

private theorem twoWorld_step_odds {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    listenerStep r (fun _ => 1) (fun _ => 1) (twoWorld (oddsToProbability t)) =
      twoWorld (oddsToProbability (t ^ r)) := by
  rw [twoWorld_step hr (oddsToProbability_range ht)]
  congr 1
  have den : 0 < 1 + t := by positivity
  have powDen : 0 < (1 + t) ^ r := Real.rpow_pos_of_pos den _
  have sub : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp [den.ne']; ring
  unfold oddsToProbability
  rw [sub, Real.div_rpow ht den.le, Real.div_rpow zero_le_one den.le, Real.one_rpow, ← add_div,
    div_div_div_cancel_right₀ powDen.ne', add_comm]

private theorem twoWorld_step_complement {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    listenerStep r (fun _ => 1) (fun _ => 1) (twoWorld (1 - p)) =
      twoWorld (1 - p ^ r / (p ^ r + (1 - p) ^ r)) := by
  have den : 0 < p ^ r + (1 - p) ^ r := by
    by_cases eq : p = 0
    · simp [eq, Real.zero_rpow hr.ne']
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (lt_of_le_of_ne hp.1 (Ne.symm eq)) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2) _)
  rw [twoWorld_step hr ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩]
  congr 1
  rw [show 1 - (1 - p) = p by ring, add_comm ((1 - p) ^ r)]
  field_simp [den.ne']
  ring

private theorem twoWorld_continuous : Continuous twoWorld := by
  refine continuous_pi fun w => continuous_pi fun u => ?_
  by_cases h : w = u <;> simp only [twoWorld, h, ite_true, ite_false] <;> fun_prop

/-- Above rationality one, two strictly positive initial listeners select
opposite conventions. The diagonal probabilities are `t / (1 + t)` and
its complement, for any strictly positive initial odds `t` below one. -/
theorem signaling_basins {r t : ℝ} (hr : 1 < r) (ht : 0 < t) (hlt : t < 1) :
    let F := listenerStep r (fun _ => 1) (fun _ => 1)
    Tendsto (fun n => F^[n] (twoWorld (t / (1 + t)))) atTop (𝓝 (twoWorld 0)) ∧
      Tendsto (fun n => F^[n] (twoWorld (1 - t / (1 + t)))) atTop (𝓝 (twoWorld 1)) := by
  let F := listenerStep r (fun _ : Bool => 1) (fun _ : Bool => 1)
  let odds (n : ℕ) := t ^ (r ^ n : ℝ)
  have rPos : 0 < r := zero_lt_one.trans hr
  have oddsNonneg (n : ℕ) : 0 ≤ odds n := Real.rpow_nonneg ht.le _
  have oddsZero : odds 0 = t := by simp [odds]
  have oddsNext (n : ℕ) : odds (n + 1) = odds n ^ r := by
    dsimp only [odds]
    rw [pow_succ, Real.rpow_mul ht.le]
  have convergeOdds : Tendsto odds atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one t (neg_one_lt_zero.trans ht) hlt).comp
      (tendsto_pow_atTop_atTop_of_one_lt hr)
  have weightLimit : Tendsto (fun n => oddsToProbability (odds n)) atTop (𝓝 0) := by
    have lim := convergeOdds.div (convergeOdds.const_add 1) (by norm_num : 1 + (0 : ℝ) ≠ 0)
    rw [add_zero, zero_div] at lim
    exact lim.congr fun _ => rfl
  have orbit (n : ℕ) : F^[n] (twoWorld (oddsToProbability t)) =
      twoWorld (oddsToProbability (odds n)) := by
    induction n with
    | zero => simp [oddsZero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, oddsNext]
      exact twoWorld_step_odds rPos (oddsNonneg n)
  have flippedOrbit (n : ℕ) : F^[n] (twoWorld (1 - oddsToProbability t)) =
      twoWorld (1 - oddsToProbability (odds n)) := by
    induction n with
    | zero => simp [oddsZero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, oddsNext]
      change listenerStep r (fun _ => 1) (fun _ => 1) _ = _
      rw [twoWorld_step_complement rPos (oddsToProbability_range (oddsNonneg n))]
      have step := twoWorld_step_odds rPos (oddsNonneg n)
      rw [twoWorld_step rPos (oddsToProbability_range (oddsNonneg n))] at step
      rw [twoWorld_injective step]
  change Tendsto (fun n => F^[n] (twoWorld (oddsToProbability t))) atTop _ ∧
    Tendsto (fun n => F^[n] (twoWorld (1 - oddsToProbability t))) atTop _
  constructor
  · exact ((twoWorld_continuous.tendsto 0).comp weightLimit).congr (fun n => (orbit n).symm)
  · have limit := (twoWorld_continuous.tendsto 1).comp
        (by simpa only [sub_zero] using weightLimit.const_sub 1)
    exact limit.congr (fun n => (flippedOrbit n).symm)

end Hstar.Diffusion.PragmaticScaling
