module

public import Hstar.Angelic.Rollout
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Decision cross-entropy and restart complexity

A successful path carries one conditional probability per choice. The
negative log of its mass is the sum of the individual surprises, in natural
logarithm units. A bound from one successful path is an upper bound on
restart cost. A lower bound can use the same expression when success
requires that path.
-/

@[expose] public section

namespace Hstar.Angelic

/-- Cross-entropy against a specified sequence of choices, given the oracle's
conditional probability for each chosen edge. -/
noncomputable def crossEntropy (ps : List ℝ) : ℝ := (ps.map fun p => Real.log p⁻¹).sum

theorem prod_eq_exp_neg_crossEntropy (ps : List ℝ) (hp : ∀ p ∈ ps, 0 < p) :
    ps.prod = Real.exp (-crossEntropy ps) := by
  induction ps with
  | nil => simp [crossEntropy]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    simp only [crossEntropy, Real.log_inv] at ht
    simp only [crossEntropy, List.map_cons, List.sum_cons, List.prod_cons, neg_add_rev,
      Real.exp_add, Real.log_inv, neg_neg, Real.exp_log h]
    rw [← ht, mul_comm]

/-- Forced steps have probability one and disappear from the cross-entropy. -/
theorem pathMass_eq_exp (ds : List (Bool × ℝ)) (h : ∀ a ∈ ds, 0 < a.2) :
    pathMass ds = Real.exp (-crossEntropy (ds.map Prod.snd)) := by
  apply prod_eq_exp_neg_crossEntropy
  simpa only [List.forall_mem_map] using h

/-- Independent identical trials with success probability `p` have mean
attempt count `1 / p`, counting the successful attempt. -/
theorem expectedAttempts_eq_inv {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (∑' n : Nat, (1 - p) ^ n) = p⁻¹ := by
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hp') (by linarith), sub_sub_cancel]

private theorem pow_length_le_prod (ps : List ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ p ∈ ps, a ≤ p) : a ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact mul_le_mul (hp p (by simp)) (ih fun r hr => hp r (List.mem_cons_of_mem _ hr))
      (pow_nonneg ha _) (ha.trans (hp p (by simp)))

private theorem exp_neg_two_mul_le_one_sub {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) :
    Real.exp (-(2 * δ)) ≤ 1 - δ := by
  have hpos : 0 < 1 - δ := by linarith
  have hdiv : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hδ (show 0 ≤ 1 - 2 * δ by linarith)]
  have hlog := (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans hdiv
  rw [Real.log_inv] at hlog
  rw [← Real.exp_log hpos, Real.exp_le_exp]
  linarith

/-- If each routine decision has error at most `δ ≤ 1/2` and each surprise
has probability at least `p₀`, the reciprocal of the winning path mass is
at most `exp(2 * δ * routine.length) / p₀ ^ surprise.length`. -/
theorem surprise_attempts_le (routine surprise : List ℝ) {δ p₀ p : ℝ}
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hp₀ : 0 < p₀)
    (hr : ∀ r ∈ routine, 1 - δ ≤ r) (hs : ∀ s ∈ surprise, p₀ ≤ s)
    (hp : routine.prod * surprise.prod ≤ p) :
    p⁻¹ ≤ Real.exp (2 * δ * routine.length) / p₀ ^ surprise.length := by
  have hb := exp_neg_two_mul_le_one_sub hδ hhalf
  have hpow := pow_length_le_prod routine (Real.exp_pos (-(2 * δ))).le
    (fun r hr' => hb.trans (hr r hr'))
  rw [← Real.exp_nat_mul] at hpow
  have hlow : Real.exp (-(2 * δ * routine.length)) * p₀ ^ surprise.length ≤ p := by
    rw [show -(2 * δ * routine.length) = routine.length * -(2 * δ) by ring]
    exact (mul_le_mul hpow (pow_length_le_prod surprise hp₀.le hs) (by positivity)
      ((Real.exp_pos _).le.trans hpow)).trans hp
  have hpos : 0 < Real.exp (-(2 * δ * routine.length)) * p₀ ^ surprise.length :=
    mul_pos (Real.exp_pos _) (pow_pos hp₀ _)
  calc
    p⁻¹ ≤ (Real.exp (-(2 * δ * routine.length)) * p₀ ^ surprise.length)⁻¹ :=
      inv_anti₀ hpos hlow
    _ = _ := by rw [mul_inv, ← Real.exp_neg, neg_neg, div_eq_mul_inv]

/-- Constant lower error along a mandatory path implies an exponential
attempt bound. The premise `p ≤ ps.prod` identifies the path as necessary
for success (or as an upper bound on all success mass). -/
theorem attempts_ge_of_mandatory_path (ps : List ℝ) {δ p : ℝ}
    (hp : 0 < p) (hpath : p ≤ ps.prod)
    (h : ∀ a ∈ ps, 0 ≤ a ∧ a ≤ 1 - δ) :
    ((1 - δ) ^ ps.length)⁻¹ ≤ p⁻¹ := by
  apply inv_anti₀ hp
  apply hpath.trans
  clear hpath hp
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    apply mul_le_mul (h a (by simp)).2 (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    · exact List.prod_nonneg (fun b hb => (h b (List.mem_cons_of_mem _ hb)).1)
    · exact (h a (by simp)).1.trans (h a (by simp)).2

/-- For a fixed per-attempt charge and a specified successful path, a fall
in cross-entropy by `gain` multiplies the work of restarting until that
path is taken by `exp(-gain)`. This also compares upper bounds for reaching
any successful path under the two frozen oracles. -/
theorem pathWork_after_gain (charge before after gain : ℝ) (h : gain = before - after) :
    charge * Real.exp after = Real.exp (-gain) * (charge * Real.exp before) := by
  rw [mul_left_comm, ← Real.exp_add, h]
  congr 2
  ring

end Hstar.Angelic
