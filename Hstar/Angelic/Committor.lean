module

public import Hstar.Angelic.Rollout
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Conditioning an unbounded rollout

The committor is the probability of eventual acceptance, defined as the
increasing limit of the finite-fuel success probabilities. It conditions the
oracle even when the ordinary rollout has positive probability of divergence.
-/

@[expose] public section

namespace Hstar.Angelic

open Filter
open scoped Topology

variable {σ : Type*}

theorem success_mono (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    Monotone (fun n => success step q n x) := by
  have h (n : Nat) (x : σ) : success step q n x ≤ success step q (n + 1) x := by
    induction n generalizing x with
    | zero => exact (success_bounds step q 1 x).1
    | succ n ih =>
      simp only [success]
      split
      · exact le_rfl
      · exact le_rfl
      · exact ih _
      · exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (q.nonneg _))
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (q.le_one _)))
  exact monotone_nat_of_le_succ fun n => h n x

/-- Eventual success probability. -/
noncomputable def committor (step : σ → Step σ) (q : Oracle σ) (x : σ) : ℝ :=
  ⨆ n, success step q n x

private theorem success_bdd (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    BddAbove (Set.range fun n => success step q n x) :=
  ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (success_bounds step q n x).2⟩

theorem success_le_committor (step : σ → Step σ) (q : Oracle σ) (n : Nat) (x : σ) :
    success step q n x ≤ committor step q x :=
  le_ciSup (success_bdd step q x) n

theorem committor_pos_iff (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    0 < committor step q x ↔ ∃ n, 0 < success step q n x := by
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (ciSup_le hn)) h
  · rintro ⟨n, hn⟩
    exact hn.trans_le (success_le_committor step q n x)

private theorem tendsto_success (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    Tendsto (fun n => success step q n x) atTop (𝓝 (committor step q x)) :=
  tendsto_atTop_ciSup (success_mono step q x) (success_bdd step q x)

/-- The committor satisfies the acceptance, rejection, and one-step
averaging equations for the original oracle. -/
theorem committor_eq (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    committor step q x =
      match step x with
      | .accept => 1
      | .reject => 0
      | .forced y => committor step q y
      | .branch l r => q.left x * committor step q l + (1 - q.left x) * committor step q r := by
  have hshift := (tendsto_success step q x).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hshift
  cases hs : step x with
  | accept => simp [Function.comp_def, success, hs]
  | reject => simp [Function.comp_def, success, hs]
  | forced y => simpa [Function.comp_def, success, hs] using tendsto_success step q y
  | branch l r =>
    have h := ((tendsto_const_nhds (x := q.left x)).mul (tendsto_success step q l)).add
      ((tendsto_const_nhds (x := 1 - q.left x)).mul (tendsto_success step q r))
    exact h.congr (fun n => by simp [success, hs])

private theorem committor_nonneg (step : σ → Step σ) (q : Oracle σ) (x : σ) :
    0 ≤ committor step q x :=
  success_le_committor step q 0 x

/-- The stationary Doob oracle conditioned on eventual acceptance. -/
noncomputable def committorDoob (step : σ → Step σ) (q : Oracle σ) : Oracle σ where
  left x := match step x with
    | .branch l _ =>
      if 0 < committor step q x then q.left x * committor step q l / committor step q x
      else q.left x
    | _ => q.left x
  nonneg x := by
    split
    · split
      · exact div_nonneg (mul_nonneg (q.nonneg _) (committor_nonneg step q _)) ‹0 < committor step q x›.le
      · exact q.nonneg _
    · exact q.nonneg _
  le_one x := by
    split
    · rename_i l r hs
      split
      · have hx : 0 < committor step q x := ‹_›
        rw [div_le_iff₀ hx, one_mul, committor_eq step q x, hs]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (q.le_one _))
          (committor_nonneg step q _))
      · exact q.le_one _
    · exact q.le_one _

theorem committor_mul_success_doob (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) (x : σ) :
    committor step q x * success step (committorDoob step q) fuel x =
      success step q fuel x := by
  induction fuel generalizing x with
  | zero => simp [success]
  | succ n ih =>
    have hx := committor_eq step q x
    simp only [success]
    cases hs : step x with
    | accept => simp [hx.trans (by rw [hs])]
    | reject => simp
    | forced y =>
      rw [hs] at hx
      simp only [hx, ih]
    | branch l r =>
      by_cases hp : 0 < committor step q x
      · have hn := ne_of_gt hp
        simp only [hs] at hx
        have he : committor step q x *
            (1 - q.left x * committor step q l / committor step q x) =
            (1 - q.left x) * committor step q r := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hn, hx, add_sub_cancel_left]
        have hrow : (committorDoob step q).left x =
            q.left x * committor step q l / committor step q x := by
          simp only [committorDoob, hs, ite_eq_left hp]
        simp only [hrow, mul_add, ← mul_assoc, he]
        rw [mul_div_cancel₀ _ hn, mul_assoc, mul_assoc, ih, ih]
      · have hz := le_antisymm (le_of_not_gt hp) (committor_nonneg step q x)
        have hw : success step q (n + 1) x = 0 :=
          le_antisymm ((success_le_committor step q _ _).trans_eq hz) (success_bounds step q _ _).1
        rw [success, hs] at hw
        simp [hz, hw]

/-- Starting wherever the original committor is positive, the exact
stationary Doob oracle accepts eventually with probability one. -/
theorem committor_doob_eq_one (step : σ → Step σ) (q : Oracle σ) (x : σ)
    (h : 0 < committor step q x) : committor step (committorDoob step q) x = 1 := by
  have ht := (tendsto_const_nhds (x := committor step q x)).mul
    (tendsto_success step (committorDoob step q) x)
  have he := tendsto_nhds_unique (ht.congr (committor_mul_success_doob step q · x))
    (tendsto_success step q x)
  exact (mul_left_cancel₀ h.ne' (he.trans (mul_one _).symm))

end Hstar.Angelic
