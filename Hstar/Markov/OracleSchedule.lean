module

import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Costed oracle calls and periodic motion

A renewal model measures work in units of one local step. A block costs m
local steps plus one oracle call. A separate cycle calculation compares
directed motion with its symmetric nearest-neighbor walk.
-/

@[expose] public section

namespace Hstar.OracleSchedule

/-- Expected work of geometric renewal blocks, charging a full block at
each failed or successful trial. -/
noncomputable def renewalWork (m : ℕ) (cost success : ℝ) : ℝ :=
  ∑' k : ℕ, (m + cost) * (1 - success) ^ k

theorem renewalWork_eq (m : ℕ) (cost : ℝ) {success : ℝ} (pos : 0 < success) (leOne : success ≤ 1) :
    renewalWork m cost success = (m + cost) / success := by
  rw [renewalWork, tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr leOne) (sub_lt_self _ pos),
    sub_sub_cancel, div_eq_mul_inv]

/-- Success after at least one independent opportunity of probability one
half in a block. It is observed only when the oracle is called. -/
noncomputable def blockSuccess (m : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ m

/-- At oracle cost two, two local steps per call uniquely minimize charged
work. A schedule that never calls cannot report a success in this model. -/
theorem two_unique_minimizer (m : ℕ) (positive : 0 < m) (ne : m ≠ 2) :
    renewalWork 2 2 (blockSuccess 2) < renewalWork m 2 (blockSuccess m) := by
  have pos (k : ℕ) (hk : 0 < k) : 0 < blockSuccess k :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne')
  have leOne (k : ℕ) : blockSuccess k ≤ 1 := sub_le_self _ (pow_nonneg (by norm_num) _)
  rw [renewalWork_eq _ _ (pos 2 (by decide)) (leOne 2), renewalWork_eq _ _ (pos m positive) (leOne m)]
  by_cases h₁ : m = 1
  · subst m
    norm_num [blockSuccess]
  · by_cases h₃ : m = 3
    · subst m
      norm_num [blockSuccess]
    · have hm : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
      calc
        _ < (m : ℝ) + 2 := by norm_num [blockSuccess]; linarith
        _ ≤ _ := (le_div_iff₀ (pos m positive)).mpr
          (mul_le_of_le_one_right (by positivity) (leOne m))

/-- The exact threshold for preferring two steps to one in the same model. -/
theorem two_beats_one_iff (cost : ℝ) :
    renewalWork 2 cost (blockSuccess 2) < renewalWork 1 cost (blockSuccess 1) ↔ 1 < cost := by
  rw [renewalWork_eq _ _ (by norm_num [blockSuccess]) (by norm_num [blockSuccess]),
    renewalWork_eq _ _ (by norm_num [blockSuccess]) (by norm_num [blockSuccess])]
  norm_num [blockSuccess]
  constructor <;> intro h <;> linarith

/-- The expansion exposes a portal at state one. Compression at the portal
returns it to the same class's representative zero. State two is the goal. -/
def portalCompress (x : ℕ) : ℕ := if 2 ≤ x then 2 else 0

def portalCycle (m x : ℕ) : ℕ := portalCompress (x + m)

/-- Soundness of the projection does not guarantee a class transition law
independent of representative. The two representatives zero and one have
the same class and different next classes after one expansive step. -/
theorem portalCompress_sound_and_classLaw_fails :
    (∀ x, 2 ≤ portalCompress x ↔ 2 ≤ x) ∧
      portalCompress 0 = portalCompress 1 ∧ portalCycle 1 0 ≠ portalCycle 1 1 := by
  refine ⟨fun x => ?_, by decide, by decide⟩
  by_cases hx : 2 ≤ x <;> simp [portalCompress, hx]

theorem portalCycle_reset_and_cross :
    (∀ k, (portalCycle 1)^[k] 0 = 0) ∧ portalCycle 2 0 = 2 := by
  refine ⟨?_, by decide⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; decide

/-- First-step hitting equation for the symmetric walk on a cycle cut at its
target. Indices zero and N are the same target. -/
def IsSymmetricCycleHitting (N : ℕ) (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ h N = 0 ∧ ∀ i, i + 1 < N → h (i + 1) = 1 + (h i + h (i + 2)) / 2

/-- Symmetric nearest-neighbor motion on a cycle has mean hitting time
i times N minus i at distance i from the target in one direction. -/
theorem symmetricCycle_hitting_eq {N : ℕ} (positive : 0 < N) {h : ℕ → ℝ}
    (solution : IsSymmetricCycleHitting N h) {i : ℕ} (hi : i ≤ N) :
    h i = (i : ℝ) * ((N : ℝ) - i) := by
  let d (k : ℕ) := h k - (k : ℝ) * ((N : ℝ) - k)
  have hz : d 0 = 0 := by simp [d, solution.1]
  have hN : d N = 0 := by simp [d, solution.2.1]
  have line (k : ℕ) (hk : k ≤ N) : d k = (k : ℝ) * d 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · simp [hz]
      rcases k with _ | k
      · norm_num
      have recur := solution.2.2 k (by omega)
      have prev := ih (k + 1) (by omega) (by omega)
      have prev' := ih k (by omega) (by omega)
      simp only [d, Nat.cast_add, Nat.cast_one] at prev prev' ⊢
      nlinarith only [recur, prev, prev']
  have slope : d 1 = 0 :=
    (mul_eq_zero.mp ((line N le_rfl).symm.trans hN)).resolve_left (by exact_mod_cast positive.ne')
  have tail := line i hi
  rw [slope, mul_zero] at tail
  exact sub_eq_zero.mp tail

/-- The directed decreasing cycle has a linear hitting time. -/
theorem directedCycle_hitting_eq {h : ℕ → ℝ} (zero : h 0 = 0)
    (step : ∀ i, h (i + 1) = 1 + h i) (i : ℕ) : h i = i := by
  induction i with
  | zero => simpa using zero
  | succ i ih => rw [step, ih, Nat.cast_succ, add_comm]

/-- At the midpoint of a cycle of length two times n, the symmetrized
mean hitting time is n squared and the directed mean is n. -/
theorem cycle_midpoint_separation (n : ℕ) (positive : 0 < n) {directed symmetric : ℕ → ℝ}
    (dZero : directed 0 = 0) (dStep : ∀ i, directed (i + 1) = 1 + directed i)
    (sHit : IsSymmetricCycleHitting (2 * n) symmetric) :
    directed n = n ∧ symmetric n = (n : ℝ) ^ 2 := by
  refine ⟨directedCycle_hitting_eq dZero dStep n, ?_⟩
  rw [symmetricCycle_hitting_eq (by omega) sHit (i := n) (by omega)]
  push_cast
  ring

end Hstar.OracleSchedule
