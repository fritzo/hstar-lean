module

public import Hstar.Angelic.Head
public import Hstar.Angelic.Restart
import Mathlib.Tactic.Positivity.Finset

/-!
# Runtime with divergent branches

The probability of still running after a given number of head inspections is
a tail probability. Its sum is expected work and can be infinite. An
explicit head loop realizes the divergence boundary in closed code.
-/

@[expose] public section

namespace Hstar.Angelic

open Finset Observation
open scoped ENNReal

variable {σ : Type*}

/-- The probability that the next inspection is still needed, after `n`
inspections have been performed in an unbounded rollout. -/
def active (step : σ → Step σ) (q : Oracle σ) : Nat → σ → ℝ
  | 0, _ => 1
  | n + 1, x =>
    match step x with
    | .accept | .reject => 0
    | .forced y => active step q n y
    | .branch l r => q.left x * active step q n l + (1 - q.left x) * active step q n r

theorem active_bounds (step : σ → Step σ) (q : Oracle σ) (n : Nat) (x : σ) :
    0 ≤ active step q n x ∧ active step q n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [active]
  | succ n ih =>
    rw [active]
    split
    · simp
    · simp
    · exact ih _
    · rename_i l r _
      have hl := q.nonneg x
      have hr := sub_nonneg.mpr (q.le_one x)
      refine ⟨add_nonneg (mul_nonneg hl (ih l).1) (mul_nonneg hr (ih r).1), ?_⟩
      calc
        _ ≤ q.left x * 1 + (1 - q.left x) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih l).2 hl)
            (mul_le_mul_of_nonneg_left (ih r).2 hr)
        _ = 1 := by ring

/-- Expected work with no cutoff, in head inspections. -/
noncomputable def runWork (step : σ → Step σ) (q : Oracle σ) (x : σ) : ℝ≥0∞ :=
  ∑' n : Nat, ENNReal.ofReal (active step q n x)

/-- Expected work actually spent in a trial with a finite cutoff. -/
def cappedWork (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) (x : σ) : ℝ :=
  ∑ n ∈ range fuel, active step q n x

theorem cappedWork_le_fuel (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) (x : σ) :
    cappedWork step q fuel x ≤ fuel := by
  calc
    _ ≤ ∑ _n ∈ range fuel, (1 : ℝ) := sum_le_sum fun n _ => (active_bounds step q n x).2
    _ = _ := by simp

/-- Expected actual work of independent phased restarts, bounded in terms
of a single winning path with cost `T` and positive probability. -/
theorem Winning.actualRestartWork_le {step : σ → Step σ} {q : Oracle σ}
    {x : σ} {T : Nat} {ds : List (Bool × ℝ)} (h : Winning step q x T ds)
    (hp : 0 < pathMass ds) :
    actualRestartWork (fun n => success step q n x) (fun n => cappedWork step q n x) ≤
      ENNReal.ofReal
        (3 * (32 * T / pathMass ds) * (1 + Real.log (32 * T / pathMass ds) / Real.log 2)) :=
  (Angelic.actualRestartWork_le (fun n => success_bounds step q n x)
    (fun n => cappedWork_le_fuel step q n x)).trans (h.restartWork_le hp)

/-- At attempt `n`, pure doubling runs one trial with cutoff `2^n`.
The expectation charges actual inspection work, stopping after the first
successful trial. -/
noncomputable def doublingWork (step : σ → Step σ) (q : Oracle σ) (x : σ) : ℝ≥0∞ :=
  ∑' n : Nat, ENNReal.ofReal
    ((∏ j ∈ range n, (1 - success step q (2 ^ j) x)) * cappedWork step q (2 ^ n) x)

theorem runWork_eq_top_of_active_ge {step : σ → Step σ} {q : Oracle σ} {x : σ} {η : ℝ}
    (hη : 0 < η) (h : ∀ n, η ≤ active step q n x) :
    runWork step q x = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' _ : Nat, ENNReal.ofReal η :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp [hη])).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (h n)

theorem doublingWork_eq_top_of_active_ge {step : σ → Step σ} {q : Oracle σ} {x : σ}
    {η : ℝ} (hη : 0 < η) (ha : ∀ n, η ≤ active step q n x)
    (hp : ∀ n, success step q n x ≤ 1 / 2) :
    doublingWork step q x = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' _ : Nat, ENNReal.ofReal η :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp [hη])).symm
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply ENNReal.ofReal_le_ofReal
      have hs : (1 / 2 : ℝ) ^ n ≤ ∏ j ∈ range n, (1 - success step q (2 ^ j) x) := by
        calc
          _ = ∏ _j ∈ range n, (1 / 2 : ℝ) := by simp
          _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num)
            (fun j _ => by linarith [hp (2 ^ j)])
      have hc : (2 : ℝ) ^ n * η ≤ cappedWork step q (2 ^ n) x := by
        calc
          _ = ∑ _j ∈ range (2 ^ n), η := by simp [nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun j _ => ha j
      calc
        η = (1 / 2 : ℝ) ^ n * (2 ^ n * η) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul hs hc (by positivity) ((by positivity : 0 ≤ (1 / 2 : ℝ) ^ n).trans hs)

/-- The copy combinator applied twice to itself. Each head cycle consists
of two applications being pushed onto the stack and one copy contraction. -/
def loopCode : Code := .app (.app .copy .copy) .copy

private def LoopAt (args : List Code) (c : Config) : Prop :=
  c = (loopCode, args) ∨ c = (.app .copy .copy, .copy :: args) ∨
    c = (.copy, .copy :: .copy :: args)

private theorem loopStep {args : List Code} {c : Config} (hc : LoopAt args c) :
    ∃ y, headStep c = .forced y ∧ LoopAt args y := by
  rcases hc with h | h | h <;> subst c
  · exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, rfl, Or.inl rfl⟩

private theorem loop_probabilities (q : Oracle Config) (n : Nat) {args : List Code}
    {c : Config} (hc : LoopAt args c) :
    success headStep q n c = 0 ∧ active headStep q n c = 1 := by
  induction n generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hl⟩ := loopStep hc
    simpa only [success, active, hy] using ih hl

/-- A constant oracle with left probability `η`. -/
def constantOracle (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1) : Oracle Config :=
  ⟨fun _ => η, fun _ => hη, fun _ => hη'⟩

theorem loopCode_bottom : Behavior.ofCode loopCode = ⊥ := by
  apply Behavior.sound
  apply (equiv_bot_iff _).mpr
  rintro ⟨n, hn⟩
  obtain ⟨fuel, hw⟩ := hn.bounded
  let q := constantOracle (1 / 2) (by norm_num) (by norm_num)
  have h := (success_pos_iff_within q (fun _ => by constructor <;> norm_num [q, constantOracle])
    fuel (loopCode, List.replicate n .top)).mpr ⟨fuel, le_rfl, hw⟩
  exact (not_lt_of_ge (loop_probabilities q fuel (Or.inl rfl)).1.le) h

/-- The left branch loops and the right branch immediately accepts. -/
def divergenceExample : Config := (Code.join loopCode .top, [])

theorem divergenceExample_success (q : Oracle Config) (n : Nat) :
    success headStep q (n + 4) divergenceExample = 1 - q.left (.j, [loopCode, .top]) := by
  change q.left (.j, [loopCode, .top]) * success headStep q (n + 1) (loopCode, []) +
    (1 - q.left (.j, [loopCode, .top])) * 1 = _
  rw [(loop_probabilities q _ (Or.inl rfl)).1, mul_zero, zero_add, mul_one]

private theorem divergenceExample_active (q : Oracle Config) (n : Nat) :
    q.left (.j, [loopCode, .top]) ≤ active headStep q n divergenceExample := by
  match n with
  | 0 | 1 | 2 => exact q.le_one _
  | n + 3 =>
    change _ ≤ q.left (.j, [loopCode, .top]) * active headStep q n (loopCode, []) +
      (1 - q.left (.j, [loopCode, .top])) * active headStep q n (.top, [])
    rw [(loop_probabilities q _ (Or.inl rfl)).2, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (q.le_one _)) (active_bounds _ _ _ _).1)

/-- Even arbitrarily accurate guidance has infinite unbounded expected
runtime if it assigns positive probability to this divergent bottom branch.
Acceptance by inspection four has probability `1 - η`. -/
theorem divergence_cliff {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    let q := constantOracle η hη.le hη'
    success headStep q 4 divergenceExample = 1 - η ∧
      runWork headStep q divergenceExample = ∞ := by
  exact ⟨divergenceExample_success _ 0, runWork_eq_top_of_active_ge hη
    (divergenceExample_active (constantOracle η hη.le hη'))⟩

/-- With a fair oracle this same closed term has a successful path of cost
four, but pure doubling spends infinitely many inspections in expectation. -/
theorem doubling_diverges :
    let q := constantOracle (1 / 2) (by norm_num) (by norm_num)
    success headStep q 4 divergenceExample = 1 / 2 ∧
      doublingWork headStep q divergenceExample = ∞ := by
  dsimp only
  refine ⟨by rw [divergenceExample_success _ 0]; norm_num [constantOracle],
    doublingWork_eq_top_of_active_ge (by norm_num : 0 < (1 / 2 : ℝ))
      (divergenceExample_active (constantOracle (1 / 2) (by norm_num) (by norm_num))) ?_⟩
  intro n
  match n with
  | 0 | 1 | 2 | 3 => norm_num [success, divergenceExample, Code.join, headStep]
  | n + 4 => rw [divergenceExample_success]; norm_num [constantOracle]

end Hstar.Angelic
