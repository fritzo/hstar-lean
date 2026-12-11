module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Finite angelic rollouts

A machine can accept, reject, take a forced step, or offer two choices. An
oracle supplies the conditional probability of the left choice. Fuel counts
each inspection, including acceptance. At zero fuel the rollout times out.
-/

@[expose] public section

namespace Hstar.Angelic

/-- One head inspection of a machine with state type `σ`. -/
inductive Step (σ : Type*) where
  | accept
  | reject
  | forced (next : σ)
  | branch (left right : σ)

/-- A binary oracle. Its right probability is one minus its left probability. -/
structure Oracle (σ : Type*) where
  left : σ → ℝ
  nonneg : ∀ x, 0 ≤ left x
  le_one : ∀ x, left x ≤ 1

variable {σ : Type*}

/-- Every branch choice has strictly positive probability. -/
def Oracle.FullSupport (q : Oracle σ) : Prop := ∀ x, 0 < q.left x ∧ q.left x < 1

/-- The probability of acceptance by the given fuel deadline. Rejecting and
timing out both contribute zero to this probability. -/
def success (step : σ → Step σ) (q : Oracle σ) : Nat → σ → ℝ
  | 0, _ => 0
  | n + 1, x =>
    match step x with
    | .accept => 1
    | .reject => 0
    | .forced y => success step q n y
    | .branch l r => q.left x * success step q n l + (1 - q.left x) * success step q n r

theorem success_bounds (step : σ → Step σ) (q : Oracle σ) (n : Nat) (x : σ) :
    0 ≤ success step q n x ∧ success step q n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [success]
  | succ n ih =>
    rw [success]
    split
    · simp
    · simp
    · exact ih _
    · rename_i l r _
      have hl := q.nonneg x
      have hr := sub_nonneg.mpr (q.le_one x)
      exact ⟨add_nonneg (mul_nonneg hl (ih l).1) (mul_nonneg hr (ih r).1), by
        calc
          _ ≤ q.left x * 1 + (1 - q.left x) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (ih l).2 hl)
              (mul_le_mul_of_nonneg_left (ih r).2 hr)
          _ = 1 := by ring⟩

/-- A successful path with exact cost and its conditional decision
probabilities. The Boolean records the chosen edge (false is left).
Forced inspections contribute no decision. -/
inductive Winning (step : σ → Step σ) (q : Oracle σ) :
    σ → Nat → List (Bool × ℝ) → Prop where
  | accept {x : σ} (h : step x = .accept) : Winning step q x 1 []
  | forced {x y : σ} {n : Nat} {ds : List (Bool × ℝ)}
      (h : step x = .forced y) (tail : Winning step q y n ds) :
      Winning step q x (n + 1) ds
  | left {x l r : σ} {n : Nat} {ds : List (Bool × ℝ)}
      (h : step x = .branch l r) (tail : Winning step q l n ds) :
      Winning step q x (n + 1) ((false, q.left x) :: ds)
  | right {x l r : σ} {n : Nat} {ds : List (Bool × ℝ)}
      (h : step x = .branch l r) (tail : Winning step q r n ds) :
      Winning step q x (n + 1) ((true, 1 - q.left x) :: ds)

/-- The probability of following precisely the recorded decisions. -/
def pathMass (ds : List (Bool × ℝ)) : ℝ := (ds.map Prod.snd).prod

theorem Winning.mass_pos {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)} (h : Winning step q x n ds) :
    0 < pathMass ds := by
  induction h with
  | accept => simp [pathMass]
  | forced _ _ ih => exact ih
  | left h _ ih => exact mul_pos (hq _).1 ih
  | right h _ ih => exact mul_pos (sub_pos.mpr (hq _).2) ih

theorem Winning.mass_le_success {step : σ → Step σ} {q : Oracle σ} {x : σ} {n : Nat}
    {ds : List (Bool × ℝ)} (h : Winning step q x n ds) {fuel : Nat} (hf : n ≤ fuel) :
    pathMass ds ≤ success step q fuel x := by
  induction h generalizing fuel with
  | accept h =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [success, h, pathMass]
  | forced h _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel => simpa [success, h] using ih (Nat.le_of_succ_le_succ hf)
  | left h _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [success, h, pathMass, List.map_cons, List.prod_cons]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le_succ hf)) (q.nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (q.le_one _))
          (success_bounds step q _ _).1))
  | right h _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [success, h, pathMass, List.map_cons, List.prod_cons]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le_succ hf))
        (sub_nonneg.mpr (q.le_one _))).trans
        (le_add_of_nonneg_left (mul_nonneg (q.nonneg _) (success_bounds step q _ _).1))

theorem winning_of_success_pos (step : σ → Step σ) (q : Oracle σ) {fuel : Nat} {x : σ}
    (h : 0 < success step q fuel x) : ∃ n ≤ fuel, ∃ ds, Winning step q x n ds := by
  induction fuel generalizing x with
  | zero => simp [success] at h
  | succ fuel ih =>
    rw [success] at h
    cases hs : step x with
    | accept => exact ⟨1, by omega, [], .accept hs⟩
    | reject => simp [hs] at h
    | forced y =>
      rw [hs] at h
      obtain ⟨n, hn, ds, hds⟩ := ih h
      exact ⟨n + 1, Nat.succ_le_succ hn, ds, .forced hs hds⟩
    | branch l r =>
      rw [hs] at h
      by_cases hl : 0 < success step q fuel l
      · obtain ⟨n, hn, ds, hds⟩ := ih hl
        exact ⟨n + 1, Nat.succ_le_succ hn, _, .left hs hds⟩
      · have hr : 0 < success step q fuel r := by
          by_contra! hr
          exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (q.nonneg _) (le_of_not_gt hl))
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (q.le_one _)) hr))) h
        obtain ⟨n, hn, ds, hds⟩ := ih hr
        exact ⟨n + 1, Nat.succ_le_succ hn, _, .right hs hds⟩

theorem success_pos_iff (step : σ → Step σ) (q : Oracle σ) (hq : q.FullSupport)
    (fuel : Nat) (x : σ) :
    0 < success step q fuel x ↔ ∃ n ≤ fuel, ∃ ds, Winning step q x n ds :=
  ⟨winning_of_success_pos step q, fun ⟨_, hf, _, h⟩ =>
    (h.mass_pos hq).trans_le (h.mass_le_success hf)⟩

/-- The deadline-dependent Doob oracle. At a branch it conditions the original
choice on acceptance with the remaining fuel. Rows of zero success mass may
retain the original oracle. -/
noncomputable def doob (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) : Oracle σ where
  left x := match fuel, step x with
    | n + 1, .branch l _ =>
      if 0 < success step q (n + 1) x then
        q.left x * success step q n l / success step q (n + 1) x
      else q.left x
    | _, _ => q.left x
  nonneg x := by
    split
    · split
      · exact div_nonneg (mul_nonneg (q.nonneg _) (success_bounds step q _ _).1) (le_of_lt ‹_›)
      · exact q.nonneg _
    · exact q.nonneg _
  le_one x := by
    split
    · rename_i n l r h
      split
      · rw [div_le_iff₀ ‹0 < success step q (n + 1) x›, one_mul, success, h]
        exact le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (q.le_one _)) (success_bounds step q _ _).1)
      · exact q.le_one _
    · exact q.le_one _

/-- Rollout with a potentially different oracle at each fuel level. -/
def scheduledSuccess (step : σ → Step σ) (guide : Nat → Oracle σ) : Nat → σ → ℝ
  | 0, _ => 0
  | n + 1, x =>
    match step x with
    | .accept => 1
    | .reject => 0
    | .forced y => scheduledSuccess step guide n y
    | .branch l r => (guide (n + 1)).left x * scheduledSuccess step guide n l +
        (1 - (guide (n + 1)).left x) * scheduledSuccess step guide n r

/-- Exact conditioning attains success one by the deadline on every state
whose original probability of acceptance by that deadline is positive. -/
theorem scheduledSuccess_doob (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) (x : σ)
    (h : 0 < success step q fuel x) :
    scheduledSuccess step (doob step q) fuel x = 1 := by
  induction fuel generalizing x with
  | zero => simp [success] at h
  | succ n ih =>
    rw [scheduledSuccess]
    cases hs : step x with
    | accept => rfl
    | reject => simp [success, hs] at h
    | forced y => exact ih y (by simpa [success, hs] using h)
    | branch l r =>
      simp only [hs, doob, ite_eq_left h]
      have hsum := show success step q (n + 1) x =
          q.left x * success step q n l + (1 - q.left x) * success step q n r by
        simp [success, hs]
      by_cases hl : 0 < success step q n l
      · rw [ih l hl, mul_one]
        by_cases hr : 0 < success step q n r
        · rw [ih r hr, mul_one]
          ring
        · have hz := le_antisymm (le_of_not_gt hr) (success_bounds step q n r).1
          have he : q.left x * success step q n l = success step q (n + 1) x := by
            simp [hsum, hz]
          simp [he, ne_of_gt h]
      · have hz := le_antisymm (le_of_not_gt hl) (success_bounds step q n l).1
        have hr : 0 < success step q n r := by
          by_contra! hr
          rw [hsum, hz, mul_zero, zero_add] at h
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (q.le_one _)) hr)) h
        simp [hz, ih r hr]

end Hstar.Angelic
