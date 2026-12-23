module

public import Hstar.EGraph.Subterm
import Hstar.Diffusion.Quadratic.Mass

/-!
# Linear depth discovery and its work cost above the branching threshold
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Hstar.Diffusion.Quadratic

variable {A : Type} (G : Grammar A Unit) (dict : A → Term) (a : Term × Term)

theorem amplify (n : Nat) :
    G.p * ((1 - omission G dict a n) * (2 - (1 - omission G dict a n))) ≤
      1 - omission G dict a (n + 1) := by
  have hr := recurrence G dict a n
  dsimp only at hr
  have hh := mul_le_mul_of_nonneg_left (omission_bounds G dict a 0).2
    (sub_nonneg.mpr G.valid.2)
  have h := mul_nonneg G.valid.1 (mul_nonneg
    ((evolve G (programs dict) n).mass_nonneg a.1)
    ((evolve G (programs dict) n).mass_nonneg a.2))
  linarith

variable {G dict a} {b α : ℝ}

theorem Floor.amplified (h : Floor G dict b) (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (hg : 1 ≤ G.p * (2 - α)) {k : Nat} (size : choices (.app a.1 a.2) ≤ k) (m : Nat) :
    min ((G.p * (2 - α)) ^ m * b ^ k) α ≤ 1 - omission G dict a (k + m) := by
  induction m with
  | zero =>
    rw [pow_zero, one_mul, Nat.add_zero, le_sub_comm]
    have hh : a ∈ ({a} : Work) := Finset.mem_singleton_self _
    have he := miss_le G dict {a} id (le_refl k) hh
    have hid : Prod.map (id : Term → Term) (id : Term → Term) = id := rfl
    simp only [miss, keys, hid, Finset.image_id, id_eq, requests, Finset.mem_inter, hh,
      true_and] at he
    exact he.trans (sub_le_sub_left ((min_le_left _ _).trans (h.bound a size)) _)
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    refine le_trans ?_ (amplify G dict a (k + m))
    let x := 1 - omission G dict a (k + m)
    have hx : x ≤ 1 := sub_le_self _ (omission_bounds G dict a _).1
    have hx0 : 0 ≤ x := sub_nonneg.mpr (omission_bounds G dict a _).2
    by_cases he : α ≤ x
    · refine le_trans (min_le_right _ _) ?_
      have ha' : α ≤ G.p * (α * (2 - α)) := by nlinarith [mul_le_mul_of_nonneg_right hg ha.1]
      exact ha'.trans (mul_le_mul_of_nonneg_left
        (show α * (2 - α) ≤ x * (2 - x) by nlinarith [ha.2]) G.valid.1)
    · have hm := (min_le_iff.mp ih).resolve_right he
      refine le_trans (min_le_left _ _) ((mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ G.p * (2 - α))).trans ?_)
      rw [mul_assoc, mul_comm (2 - α)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (le_of_not_ge he) _) hx0) G.valid.1

theorem Floor.linear_depth (h : Floor G dict b) (ha : α ∈ Set.Icc (0 : ℝ) 1)
    (hg : 1 < G.p * (2 - α)) :
    ∃ d : Nat, ∀ k : Nat, ∀ w : Work,
      (∀ a ∈ w, choices (.app a.1 a.2) ≤ k) → ∀ n : Nat,
      incomplete G dict w (k + d * k) n ≤ w.card * (1 - α)^n := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (1 / b) hg
  have h1 := (div_lt_iff₀ h.pos).mp hd
  refine ⟨d, fun k w size n => incomplete_of_miss w n ?_⟩
  intro a ha'
  have h2 := h.amplified ha hg.le (size a ha') (d * k)
  rw [pow_mul, ← mul_pow, min_eq_right (ha.2.trans (one_le_pow₀ h1.le)), le_sub_comm] at h2
  simp only [miss, requests, Finset.mem_inter, ha', true_and]
  exact h2

theorem Floor.supercritical (h : Floor G dict b) (hp : 1 < 2 * G.p) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ d : Nat, ∀ k : Nat, ∀ w : Work,
      (∀ a ∈ w, choices (.app a.1 a.2) ≤ k) → ∀ n : Nat,
      incomplete G dict w (k + d * k) n ≤ w.card * (1 - α)^n := by
  refine ⟨G.p - 1/2, by linarith, by linarith [G.valid.2], h.linear_depth
    ⟨by linarith, by linarith [G.valid.2]⟩ ?_⟩
  nlinarith [G.valid.2]

theorem work_lower (G : Grammar A Unit) (dict : A → Term) (k : Nat) :
    (2 * G.p)^k * G.generators.expect (fun i => leaves (dict i)) ≤
      (evolve G (programs dict) k).expect leaves := by
  have h0 : 0 ≤ G.generators.expect (fun i => leaves (dict i)) := by
    refine (G.generators.expect_const 0).symm.le.trans (G.generators.mono ?_)
    intro i
    unfold leaves
    positivity
  induction k with
  | zero => simp [evolve, reset, Law.expect_map, programs]
  | succ k ih =>
    simp only [evolve, expect_step, programs, leaves_app, Law.expect_add, Law.expect_const]
    unfold programs at ih
    rw [pow_succ', mul_assoc]
    refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) h0) ?_
    linarith [mul_le_mul_of_nonneg_left ih G.valid.1]

end Hstar.EGraph.Occupancy
