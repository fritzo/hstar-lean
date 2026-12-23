module

public import Hstar.EGraph.GrammarStorage
import Hstar.Diffusion.Quadratic.Mass

/-!
# Subterm discovery at the binary branching threshold
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Hstar.Diffusion.Quadratic

variable {A : Type}

theorem choices_pos (t : Term) : 0 < choices t := by cases t <;> simp [choices]

theorem sub_smaller {a : Term × Term} {t : Term} (h : a ∈ applications t) :
    choices a.1 < choices t ∧ choices a.2 < choices t := by
  induction t with
  | s | k | j => simp [applications] at h
  | app f x hf hx =>
    rw [choices]
    simp only [applications, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · simp only
      omega
    · have := hf h
      omega
    · have := hx h
      omega

def avoids (a : Term × Term) (t : Term) : ℝ :=
  if a ∈ applications t then 0 else 1

theorem avoids_app (a : Term × Term) (x y : Term) :
    avoids a (.app x y) + atom a.1 x * atom a.2 y = avoids a x * avoids a y := by
  by_cases he : a = (x,y)
  · subst a
    have hx : (x,y) ∉ applications x := fun h => (lt_irrefl _) (sub_smaller h).1
    have hy : (x,y) ∉ applications y := fun h => (lt_irrefl _) (sub_smaller h).2
    simp [avoids, applications, hx, hy, atom]
  · have hn : ¬ (x = a.1 ∧ y = a.2) := fun h => he (Prod.ext h.1.symm h.2.symm)
    simp only [avoids, applications, Finset.mem_insert, he, false_or, Finset.mem_union, atom]
    split_ifs <;> first | norm_num; done | grind

private theorem scale (p : Law Term) (f : Term → ℝ) (c : ℝ) :
    p.expect (fun x => c * f x) = c * p.expect f := by
  obtain ⟨s, hs⟩ := p.finite_sum
  rw [hs s (by rfl), hs s (by rfl), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_avoid (p : Law Term) (a : Term × Term) :
    p.expect (fun x => p.expect fun y => avoids a (.app x y)) + p.mass a.1 * p.mass a.2 =
      (p.expect (avoids a)) ^ 2 := by
  have h (x : Term) : p.expect (fun y => avoids a (.app x y)) + atom a.1 x * p.mass a.2 =
      avoids a x * p.expect (avoids a) := by
    change _ + _ * p.expect (atom a.2) = _
    rw [← scale, ← scale, ← Law.expect_add]
    simp only [avoids_app]
  rw [sq, mul_comm (p.mass _)]
  change _ + _ * p.expect (atom a.1) = _
  rw [← scale, ← Law.expect_add]
  simp_rw [mul_comm (p.mass a.2), h, mul_comm (avoids a _)]
  rw [scale]

variable (G : Grammar A Unit) (dict : A → Term) (a : Term × Term)

def omission (n : Nat) := (evolve G (programs dict) n).expect (avoids a)

theorem recurrence (n : Nat) :
    let p := evolve G (programs dict) n
    omission G dict a (n + 1) + G.p * (p.mass a.1 * p.mass a.2) =
      (1 - G.p) * omission G dict a 0 + G.p * omission G dict a n ^ 2 := by
  dsimp only [omission]
  simp only [evolve, expect_step]
  change (1 - G.p) * _ + G.p * G.operations.expect (fun _ =>
    (evolve G (programs dict) n).expect fun x =>
      (evolve G (programs dict) n).expect fun y => avoids a (.app x y)) + _ = _
  rw [Law.expect_const, add_assoc, ← mul_add, pair_avoid]
  rfl

theorem omission_bounds (n : Nat) : omission G dict a n ∈ Set.Icc (0 : ℝ) 1 :=
  miss_bounds (evolve G (programs dict) n) applications a

theorem growth (hp : 1 ≤ 2 * G.p) {n : Nat} {c : ℝ}
    (hc : c ≤ G.p * ((evolve G (programs dict) n).mass a.1 *
      (evolve G (programs dict) n).mass a.2)) :
    1 - omission G dict a n + c - (1 - omission G dict a n)^2 / 2 ≤
      1 - omission G dict a (n + 1) := by
  have h := omission_bounds G dict a n
  have hb : 0 ≤ 1 - omission G dict a n ^ 2 := by nlinarith [h.1, h.2]
  have hh := mul_le_mul_of_nonneg_left (omission_bounds G dict a 0).2
    (sub_nonneg.mpr G.valid.2)
  have hr := recurrence G dict a n
  dsimp only at hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hb]

variable {G dict a} {b : ℝ}

theorem Floor.mass (h : Floor G dict b) {t : Term} {n : Nat} (ht : choices t ≤ n) :
    b ^ choices t ≤ (evolve G (programs dict) n).mass t :=
  ((h.tree t).trans (cut_increasing G (programs dict) (atom_nonneg _) ht)).trans
    (cut_le G (programs dict) n (atom_nonneg _))

theorem Floor.joint (h : Floor G dict b) {k n : Nat}
    (size : choices (.app a.1 a.2) ≤ k) (hn : k ≤ n) :
    b ^ k ≤ G.p * ((evolve G (programs dict) n).mass a.1 *
      (evolve G (programs dict) n).mass a.2) := by
  refine (pow_le_pow_of_le_one h.pos.le h.le_one size).trans ?_
  rw [choices, pow_succ, pow_add, mul_comm]
  rw [choices] at size
  have hb := h.pos
  exact mul_le_mul h.app (mul_le_mul (h.mass (by omega)) (h.mass (by omega))
    (by positivity) (Law.mass_nonneg _ _)) (by positivity) G.valid.1

theorem Floor.discovery (h : Floor G dict b) (hp : 1 ≤ 2 * G.p) {k : Nat}
    (size : choices (.app a.1 a.2) ≤ k) (m : Nat) :
    min (m * b ^ k / 2) (Real.sqrt (b ^ k)) ≤ 1 - omission G dict a (k + m) := by
  have hb := h.pos
  have hc : 0 ≤ b ^ k := by positivity
  have hs := Real.sq_sqrt hc
  induction m with
  | zero =>
    refine le_trans (min_le_left _ _) ?_
    simp [sub_nonneg.mpr (omission_bounds G dict a k).2]
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    refine le_trans ?_ (growth G dict a hp (h.joint size (Nat.le_add_right k m)))
    have ho := omission_bounds G dict a (k + m)
    by_cases he : Real.sqrt (b ^ k) ≤ 1 - omission G dict a (k + m)
    · refine le_trans (min_le_right _ _) ?_
      nlinarith [ho.1, Real.sqrt_nonneg (b ^ k)]
    · have hm := (min_le_iff.mp ih).resolve_right he
      refine le_trans (min_le_left _ _) ?_
      nlinarith [ho.2, Real.sqrt_nonneg (b ^ k)]

theorem Floor.critical_coverage (h : Floor G dict b) (hp : 1 ≤ 2 * G.p)
    {w : Work} {k m : Nat} (size : ∀ a ∈ w, choices (.app a.1 a.2) ≤ k)
    (deep : 2 ≤ m * Real.sqrt (b ^ k)) (n : Nat) :
    incomplete G dict w (k + m) n ≤
      (w.card : ℝ) * Real.exp (-(n * Real.sqrt (b ^ k))) := by
  have hb := h.pos
  have hc : 0 ≤ b ^ k := by positivity
  have hs := Real.sq_sqrt hc
  have he : Real.sqrt (b ^ k) ≤ m * b ^ k / 2 := by
    have hm := mul_le_mul_of_nonneg_right deep (Real.sqrt_nonneg (b ^ k))
    rw [mul_assoc, ← sq, hs] at hm
    linarith
  let p := evolve G (programs dict) (k + m)
  have hm : ∀ a ∈ w, miss p (requests w) a ≤ 1 - Real.sqrt (b ^ k) := by
    intro a ha
    have hd := h.discovery hp (size a ha) m
    rw [min_eq_right he, le_sub_comm] at hd
    simp only [miss, requests, Finset.mem_inter, ha, true_and]
    exact hd
  refine (incomplete_of_miss w n hm).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← mul_neg, Real.exp_nat_mul]
  have h1 := pow_le_one₀ hb.le h.le_one (n := k)
  exact pow_le_pow_left₀ (by nlinarith [Real.sqrt_nonneg (b ^ k)])
    (by linarith [Real.add_one_le_exp (-Real.sqrt (b ^ k))]) _

/-- Expanded leaf count includes the cost of unfolding dictionary names. -/
def leaves (t : Term) : ℝ := ((choices t : ℝ) + 1) / 2

theorem leaves_app (f x : Term) : leaves (.app f x) = leaves f + leaves x := by
  simp only [leaves, choices, Nat.cast_add, Nat.cast_one]
  ring

theorem critical_work (G : Grammar A Unit) (dict : A → Term) (hp : 2 * G.p = 1) (k : Nat) :
    (evolve G (programs dict) k).expect leaves =
      (1 + (k : ℝ) / 2) * G.generators.expect (fun i => leaves (dict i)) := by
  induction k with
  | zero => simp [evolve, reset, Law.expect_map, programs]
  | succ k ih =>
    simp only [evolve, expect_step, programs, leaves_app, Law.expect_add, Law.expect_const,
      Nat.cast_succ]
    unfold programs at ih
    rw [ih, show G.p = 1 / 2 by linarith]
    ring

end Hstar.EGraph.Occupancy
