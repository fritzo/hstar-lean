module

public import Hstar.Angelic.Rollout
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Universal restarts with dyadic cutoffs

Phase `j` tries cutoff `2^i` independently `2^(j-i)` times for each
`i ≤ j`, stopping upon acceptance. The expected charge below conservatively
reserves the entire phase budget on entry. The schedule needs no instance
parameters. The argument is a phased version of the universal restart
construction of Luby, Sinclair, and Zuckerman.
-/

@[expose] public section

namespace Hstar.Angelic

open Finset
open scoped ENNReal

/-- Trials at each cutoff in phase `j`, in increasing cutoff order. -/
def phaseCutoffs (j : Nat) : List Nat :=
  (List.range (j + 1)).flatMap fun i => List.replicate (2 ^ (j - i)) (2 ^ i)

/-- Failure probability of a full phase. The function `P` is success by
a cutoff under the same oracle on each independently reset trial. -/
def phaseFailure (P : Nat → ℝ) (j : Nat) : ℝ :=
  ∏ i ∈ range (j + 1), (1 - P (2 ^ i)) ^ (2 ^ (j - i) : Nat)

/-- The probability of reaching phase `j`. -/
def phaseSurvival (P : Nat → ℝ) (j : Nat) : ℝ :=
  ∏ i ∈ range j, phaseFailure P i

/-- Expected reserved work, allowing infinite expectation. Each reached
phase reserves `(j+1) * 2^j` inspections. Actual inspection work is at most
the reserved work since unused fuel and trials can be skipped. -/
noncomputable def restartWork (P : Nat → ℝ) : ℝ≥0∞ :=
  ∑' j : Nat, ENNReal.ofReal (((j : ℝ) + 1) * 2 ^ j * phaseSurvival P j)

/-- Unconditional work in one phase, with per-trial mean cost `C`.
A trial is reached only if the preceding trials failed. -/
def phaseSpent (P C : Nat → ℝ) : List Nat → ℝ
  | [] => 0
  | c :: cs => C c + (1 - P c) * phaseSpent P C cs

/-- Expected inspection work for independent trials, with success probability
`P c` and unconditional mean cost `C c` at cutoff `c`. -/
noncomputable def actualRestartWork (P C : Nat → ℝ) : ℝ≥0∞ :=
  ∑' j : Nat, ENNReal.ofReal (phaseSpent P C (phaseCutoffs j) * phaseSurvival P j)

theorem phaseCutoffs_sum (j : Nat) : (phaseCutoffs j).sum = (j + 1) * 2 ^ j := by
  have hsum (f : Nat → Nat) (n : Nat) :
      ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.sum_range_succ, sum_range_succ, ih]
  simp only [phaseCutoffs, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, List.sum_replicate_nat, hsum]
  calc
    _ = ∑ i ∈ range (j + 1), 2 ^ j := by
      apply sum_congr rfl
      intro i hi
      rw [← pow_add, Nat.sub_add_cancel (by simpa [mem_range] using hi)]
    _ = _ := by simp

theorem phaseFailure_eq_prod (P : Nat → ℝ) (j : Nat) :
    phaseFailure P j = ((phaseCutoffs j).map fun c => 1 - P c).prod := by
  have hprod (f : Nat → ℝ) (n : Nat) :
      ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.prod_range_succ, prod_range_succ, ih]
  simp only [phaseFailure, phaseCutoffs, List.map_flatten, List.map_replicate,
    List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def, List.prod_replicate, hprod]

private theorem phaseFailure_bounds {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    (j : Nat) : 0 ≤ phaseFailure P j ∧ phaseFailure P j ≤ 1 := by
  refine ⟨prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (hP _).2) _, ?_⟩
  exact prod_le_one₀ (fun i _ => pow_nonneg (sub_nonneg.mpr (hP (2 ^ i)).2) _)
    (fun i _ => pow_le_one₀ (sub_nonneg.mpr (hP _).2) (by linarith [(hP (2 ^ i)).1]))

private theorem phaseSurvival_bounds {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    (j : Nat) : 0 ≤ phaseSurvival P j ∧ phaseSurvival P j ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (phaseFailure_bounds hP _).1,
    prod_le_one₀ (fun _ _ => (phaseFailure_bounds hP _).1)
      (fun _ _ => (phaseFailure_bounds hP _).2)⟩

theorem actualRestartWork_le {P C : Nat → ℝ} (hP : ∀ c, 0 ≤ P c ∧ P c ≤ 1)
    (hC : ∀ c, C c ≤ c) : actualRestartWork P C ≤ restartWork P := by
  have hspent (cs : List Nat) : phaseSpent P C cs ≤ cs.sum := by
    induction cs with
    | nil => simp [phaseSpent]
    | cons c cs ih =>
      simp only [phaseSpent, List.sum_cons, Nat.cast_add]
      apply add_le_add (hC c)
      exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hP c).2)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith [(hP c).1]))
  apply ENNReal.tsum_le_tsum
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (phaseSurvival_bounds hP j).1
  simpa [phaseCutoffs_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    using hspent (phaseCutoffs j)

private theorem failure_pow_le_inv {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : Nat) :
    (1 - p) ^ n ≤ (1 + n * p)⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1 - p) ^ n * (1 + p) ^ n :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n)
        (pow_nonneg (sub_nonneg.mpr hp') _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hp') (by positivity)) (by nlinarith)

private theorem phaseFailure_le_eighth {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    {i j k : Nat} {p : ℝ} (hp : 0 ≤ p) (hpi : p ≤ P (2 ^ i))
    (hpk : 8 ≤ (2 : ℝ) ^ k * p) (hij : i + k ≤ j) :
    phaseFailure P j ≤ 1 / 8 := by
  have hi : i ∈ range (j + 1) := mem_range.mpr (by omega)
  have hprod : phaseFailure P j ≤ (1 - P (2 ^ i)) ^ (2 ^ (j - i) : Nat) := by
    rw [phaseFailure, ← prod_erase_mul _ _ hi]
    apply mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr (hP _).2) _)
    exact prod_le_one₀ (fun a _ => pow_nonneg (sub_nonneg.mpr (hP (2 ^ a)).2) _)
      (fun a _ => pow_le_one₀ (sub_nonneg.mpr (hP _).2) (by linarith [(hP (2 ^ a)).1]))
  have hp' := hpi.trans (hP _).2
  have hlarge : 8 ≤ (2 : ℝ) ^ (j - i) * p :=
    hpk.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hp)
  apply hprod.trans
  calc
    _ ≤ (1 - p) ^ (2 ^ (j - i) : Nat) :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hP _).2) (sub_le_sub_left hpi 1) _
    _ ≤ (1 + (2 : ℝ) ^ (j - i) * p)⁻¹ := by
      exact_mod_cast failure_pow_le_inv hp hp' (2 ^ (j - i))
    _ ≤ 1 / 8 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

private theorem phaseSurvival_tail {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    {b : Nat} (h : ∀ j ≥ b, phaseFailure P j ≤ 1 / 8) (r : Nat) :
    phaseSurvival P (b + r) ≤ (1 / 8 : ℝ) ^ r := by
  induction r with
  | zero => simpa using (phaseSurvival_bounds hP b).2
  | succ r ih =>
    rw [Nat.add_succ, phaseSurvival, prod_range_succ, ← phaseSurvival, pow_succ]
    exact mul_le_mul ih (h _ (by omega)) (phaseFailure_bounds hP _).1 (by positivity)

private theorem sum_pow_two_le (n : Nat) : (∑ j ∈ range n, (2 : ℝ) ^ j) ≤ 2 ^ n := by
  have := geom_sum_mul (2 : ℝ) n
  norm_num at this
  linarith

private theorem succ_le_two_pow (n : Nat) : (n : ℝ) + 1 ≤ 2 ^ n := by
  simpa [add_comm (1 : ℝ) (n : ℝ), show (1 : ℝ) + 1 = 2 by norm_num]
    using (one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) n)

private theorem restartWork_le_of_phase {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    {b : Nat} (h : ∀ j ≥ b, phaseFailure P j ≤ 1 / 8) :
    restartWork P ≤ ENNReal.ofReal (3 * ((b : ℝ) + 1) * 2 ^ b) := by
  let work (j : Nat) := ((j : ℝ) + 1) * 2 ^ j * phaseSurvival P j
  let cost : ℝ := ((b : ℝ) + 1) * 2 ^ b
  have hnonneg (j : Nat) : 0 ≤ work j := by
    dsimp [work]
    exact mul_nonneg (by positivity) (phaseSurvival_bounds hP j).1
  have hprefix (n : Nat) (hn : n ≤ b) : ∑ j ∈ range n, work j ≤ cost := by
    calc
      _ ≤ ∑ j ∈ range n, ((b : ℝ) + 1) * 2 ^ j := by
        apply sum_le_sum
        intro j hj
        have hj' : (j : ℝ) ≤ b := by exact_mod_cast (mem_range.mp hj).le.trans hn
        exact (mul_le_of_le_one_right (by positivity) (phaseSurvival_bounds hP j).2).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ cost := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_pow_two_le n).trans
          (pow_le_pow_right₀ (by norm_num) hn)) (by positivity)
  have htail (r : Nat) : work (b + r) ≤ cost * (1 / 2 : ℝ) ^ r := by
    have hcount : (↑(b + r) : ℝ) + 1 ≤ ((b : ℝ) + 1) * 2 ^ r := by
      rw [Nat.cast_add]
      calc
        _ ≤ ((b : ℝ) + 1) * ((r : ℝ) + 1) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (succ_le_two_pow r) (by positivity)
    calc
      _ ≤ (((b : ℝ) + 1) * 2 ^ r) * 2 ^ (b + r) * (1 / 8 : ℝ) ^ r :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcount (by positivity))
          (phaseSurvival_tail hP h r) (phaseSurvival_bounds hP _).1 (by positivity)
      _ = _ := by
        dsimp [cost]
        rw [pow_add]
        have he : (2 : ℝ) ^ r * 2 ^ r * (1 / 8 : ℝ) ^ r = (1 / 2 : ℝ) ^ r := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        rw [← he]
        ring
  have hgeom (n : Nat) : (∑ j ∈ range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have he := geom_sum_mul_neg (1 / 2 : ℝ) n
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  rw [restartWork, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg j)]
  apply ENNReal.ofReal_le_ofReal
  change (∑ j ∈ range n, work j) ≤ 3 * _ * _
  by_cases hn : n ≤ b
  · have hc : 0 ≤ cost := by dsimp [cost]; positivity
    have := hprefix n hn
    change _ ≤ 3 * ((b : ℝ) + 1) * 2 ^ b
    dsimp [cost] at *
    linarith
  · have he : n = b + (n - b) := by omega
    conv_lhs => rw [he, sum_range_add]
    have hs : (∑ j ∈ range (n - b), work (b + j)) ≤ cost * 2 := by
      calc
        _ ≤ ∑ j ∈ range (n - b), cost * (1 / 2 : ℝ) ^ j := sum_le_sum fun j _ => htail j
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hgeom _) (by dsimp [cost]; positivity)
    have := hprefix b le_rfl
    dsimp [cost] at *
    linarith

private theorem dyadic_upper {x : ℝ} (h : 1 ≤ x) :
    ∃ i : Nat, x ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i ≤ 2 * x := by
  obtain ⟨i, hlo, hhi⟩ := exists_nat_pow_near h (show (1 : ℝ) < 2 by norm_num)
  exact ⟨i + 1, hhi.le, by rw [pow_succ']; linarith⟩

/-- A universal phased schedule uses at most `3 B (1 + log₂ B)` expected
reserved inspections, where `B = 32 T / p`. The witness `T` is a sufficient
cutoff and `p` is any positive success lower bound valid from `T` onward. -/
theorem restartWork_le {P : Nat → ℝ} (hP : ∀ n, 0 ≤ P n ∧ P n ≤ 1)
    {T : Nat} (hT : 0 < T) {p : ℝ} (hp : 0 < p) (hpath : ∀ n ≥ T, p ≤ P n) :
    restartWork P ≤ ENNReal.ofReal
      (3 * (32 * T / p) * (1 + Real.log (32 * T / p) / Real.log 2)) := by
  have hp' := (hpath T le_rfl).trans (hP T).2
  obtain ⟨i, hi, hi'⟩ := dyadic_upper (x := (T : ℝ)) (by exact_mod_cast hT)
  obtain ⟨k, hk, hk'⟩ := dyadic_upper (x := 8 / p) (by rw [le_div_iff₀ hp]; linarith)
  have hT' : T ≤ 2 ^ i := by exact_mod_cast hi
  have h8 : 8 ≤ (2 : ℝ) ^ k * p := (div_le_iff₀ hp).mp hk
  have hwork := restartWork_le_of_phase hP
    (fun j hj => phaseFailure_le_eighth hP hp.le (hpath (2 ^ i) hT') h8 hj)
  apply hwork.trans
  apply ENNReal.ofReal_le_ofReal
  have hB : (2 : ℝ) ^ (i + k) ≤ 32 * T / p := by
    rw [pow_add]
    calc
      _ ≤ (2 * T) * (2 * (8 / p)) :=
        mul_le_mul hi' hk' (by positivity) (by positivity)
      _ = _ := by ring
  have hBpos : 0 < 32 * (T : ℝ) / p := by positivity
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ (i + k) by positivity) hB
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' := (le_div_iff₀ hlog2).mpr hlog
  calc
    _ = 3 * (2 : ℝ) ^ (i + k) * (1 + (↑(i + k) : ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) (by linarith)
      · positivity
      · positivity

/-- Instantiation for a finite winning path, with fresh rollout randomness
on each attempt and the same initial state and oracle. -/
theorem Winning.restartWork_le {σ : Type*} {step : σ → Step σ} {q : Oracle σ}
    {x : σ} {T : Nat} {ds : List (Bool × ℝ)} (h : Winning step q x T ds)
    (hp : 0 < pathMass ds) :
    restartWork (fun n => success step q n x) ≤ ENNReal.ofReal
      (3 * (32 * T / pathMass ds) * (1 + Real.log (32 * T / pathMass ds) / Real.log 2)) :=
  Hstar.Angelic.restartWork_le (fun n => success_bounds step q n x) (by cases h <;> omega) hp
    (fun _ hn => h.mass_le_success hn)

end Hstar.Angelic
