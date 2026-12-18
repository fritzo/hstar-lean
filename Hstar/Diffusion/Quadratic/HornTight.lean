module

public import Hstar.Diffusion.Quadratic.EGraphCertificate
import Hstar.Diffusion.Quadratic.Mass

/-!
# Uniform expected minimum size and tightness from a Horn table
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X E ι : Type}

theorem Law.scale (u : Law X) (c : ℝ) (f : X → ℝ) :
    u.expect (fun x => c * f x) = c * u.expect f := by
  obtain ⟨s, hs⟩ := u.finite_sum
  simp only [hs s (by rfl), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Law.swap (u : Law X) (v : Law B) (f : X → B → ℝ) :
    u.expect (fun x => v.expect (f x)) = v.expect (fun y => u.expect fun x => f x y) := by
  obtain ⟨s, hs⟩ := u.finite_sum
  obtain ⟨t, ht⟩ := v.finite_sum
  simp_rw [hs s (by rfl), ht t (by rfl), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace HornTable

variable [Fintype E] [Fintype ι] [Nonempty ι] {G : Grammar A B} {M : Algebra A B X}
  {EG : EGraph M E} {cls : X → ι} {N : ℕ}

open Classical in
private theorem charge (u : Law X) (G : Grammar A B) (f : B → X → X → ℝ) (s : X → ℝ) :
    G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y => s x * f b x y) =
      u.expect (fun x => s x * (G.p * G.operations.expect fun b => u.expect (f b x))) := by
  simp only [Law.scale]
  rw [Law.swap G.operations u, ← Law.scale]
  congr 1
  funext x
  rw [Law.scale, mul_left_comm]

/-- Uniform bound on expected shortest expression size. -/
theorem boundedSize (T : HornTable G M EG cls N) (hg : Generated M)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j, T.weightedRate (EG.iter G N) w j ≤ r * w j) :
    ∃ C : ℝ, ∀ n, (evolve G M n).expect (fun x => (minSize M hg x : ℝ)) ≤ C := by
  classical
  let d := minSize M hg
  let s : X → ℝ := fun x => d x
  let W : ℕ → ℝ := fun n => (evolve G M n).expect fun x => s x * w (cls x)
  let : Nonempty X := by
    obtain ⟨t, ht⟩ := (reset G M).total
    obtain ⟨x, _⟩ := Finset.nonempty_of_ne_empty (s := t) (by
      intro he
      have := ht t (by rfl)
      simp [he] at this)
    exact ⟨x⟩
  let a := Function.invFun cls
  obtain ⟨k, hk⟩ := ((Set.finite_range (d ∘ a)).union (Set.finite_range (d ∘ EG.val))).bddAbove
  have da : ∀ x, d (a (cls x)) ≤ k := fun x => hk (.inl ⟨_, rfl⟩)
  have de : ∀ e, d (EG.val e) ≤ k := fun e => hk (.inr ⟨_, rfl⟩)
  have ca : ∀ x, cls (a (cls x)) = cls x := fun x =>
    Function.invFun_eq ⟨x, rfl⟩
  have dop (b : B) (x y : X) : d (M.op b x y) ≤ d x + d y :=
    (mem_ball_iff M hg _ _).mp ⟨_, le_rfl, .op b (Nat.find_spec (hg x)) (Nat.find_spec (hg y))⟩
  have small (b : B) (x y : X) (h : ¬ (T.keepL b x y ∧ T.keepR b x y)) :
      d (M.op b x y) ≤ k + k := by
    by_cases hl : T.keepL b x y
    · obtain ⟨e, he, _, rfl⟩ := not_not.mp (show ¬ T.keepR b x y from fun h' => h ⟨hl, h'⟩)
      rw [← T.eqR b _ e he y (T.memR b _ e he y rfl) _ (T.memR b _ e he _ (ca y))]
      exact (dop _ _ _).trans (Nat.add_le_add (de e) (da y))
    · obtain ⟨e, he, _, rfl⟩ := not_not.mp hl
      rw [← T.eqL b _ e he x (T.memL b _ e he x rfl) _ (T.memL b _ e he _ (ca x))]
      exact (dop _ _ _).trans (Nat.add_le_add (da x) (de e))
  let C := ((k : ℝ) + k + 1) * Finset.univ.sup' Finset.univ_nonempty w
  have cost (x : X) (h : d x ≤ k + k + 1) : s x * w (cls x) ≤ C :=
    (mul_le_mul_of_nonneg_right (show s x ≤ (k : ℝ) + k + 1 by unfold s; exact_mod_cast h)
      (hw _).le).trans (mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ _))
        (by positivity))
  have hstep : ∀ n ≥ N, W (n + 1) ≤ C + r * W n := by
    intro n hn
    let u := evolve G M n
    let L := fun b x y => if T.keepL b x y then w (cls (M.op b x y)) else 0
    let R := fun b y x => if T.keepR b x y then w (cls (M.op b x y)) else 0
    obtain ⟨hl, hr⟩ := T.survival G.valid.1 w hw n hn
    have h : W (n+1) ≤ (1-G.p)*C + G.p * G.operations.expect (fun b =>
        u.expect fun x => u.expect fun y => C + (s x * L b x y + s y * R b y x)) := by
      unfold W
      rw [evolve, expect_step]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.valid.2)
        exact (Law.mono _ (fun a => cost (M.gen a) ((mem_ball_iff M hg _ _).mp
          ⟨1, by omega, .gen a⟩))).trans_eq (Law.expect_const _ _)
      apply mul_le_mul_of_nonneg_left _ G.valid.1
      apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
      have sx : 0 ≤ s x := Nat.cast_nonneg _
      have sy : 0 ≤ s y := Nat.cast_nonneg _
      by_cases hxy : T.keepL b x y ∧ T.keepR b x y
      · simp only [L, R, hxy.1, hxy.2, ↓reduceIte, ← add_mul]
        have hc : 0 ≤ C := mul_nonneg (by positivity)
          ((hw (cls x)).le.trans (Finset.le_sup' w (Finset.mem_univ _)))
        exact le_add_of_nonneg_of_le hc (mul_le_mul_of_nonneg_right
          (show s (M.op b x y) ≤ s x + s y by unfold s; exact_mod_cast dop b x y) (hw _).le)
      · apply le_add_of_le_of_nonneg (cost _ (Nat.le_succ_of_le (small b x y hxy)))
        exact add_nonneg (mul_nonneg sx (by unfold L; split <;> first | exact (hw _).le | exact le_rfl))
          (mul_nonneg sy (by unfold R; split <;> first | exact (hw _).le | exact le_rfl))
    have swapR (b : B) : u.expect (fun x => u.expect fun y => s y * R b y x) =
        u.expect (fun y => u.expect fun x => s y * R b y x) := Law.swap u u _
    simp only [Law.expect_add, Law.expect_const, swapR] at h
    rw [mul_add, mul_add G.p, charge u G L s, charge u G R s, ← Law.expect_add] at h
    rw [← add_assoc, show (1-G.p)*C + G.p*C = C by ring] at h
    refine h.trans (add_le_add le_rfl ?_)
    unfold W
    rw [← Law.scale]
    apply Law.mono
    intro x
    rw [← mul_add, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (hl _ x rfl) (hr _ x rfl)).trans (hspec _)) (Nat.cast_nonneg _)
  let B0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ W
  let Bw : ℝ := max B0 (C / (1 - r))
  have hBw_inv : C ≤ Bw * (1 - r) :=
    (div_le_iff₀ (sub_pos.mpr hr1)).mp (le_max_right _ _)
  have hW_ge : ∀ k, W (N + k) ≤ Bw := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans (le_max_left _ _)
    | succ k ih =>
      rw [← Nat.add_assoc]
      have hs := hstep (N + k) (Nat.le_add_right N k)
      linarith [mul_le_mul_of_nonneg_left ih hr0]
  have hW_all : ∀ n, W n ≤ Bw := by
    intro n
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      exact hW_ge k
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ => hw i
  refine ⟨Bw / wmin, fun n => ?_⟩
  rw [le_div_iff₀ hwmin_pos, mul_comm, ← Law.scale]
  refine le_trans (Law.mono _ ?_) (hW_all n)
  intro x
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ _)) (Nat.cast_nonneg _)

theorem tight (T : HornTable G M EG cls N) (hg : Generated M)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j, T.weightedRate (EG.iter G N) w j ≤ r * w j) :
    Tight G M := by
  classical
  obtain ⟨C, hC⟩ := T.boundedSize hg w hw hr0 hr1 hspec
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 C / ε)
  have h := (div_lt_iff₀ hε).mp hk
  refine ⟨k, fun n => ?_⟩
  let u := evolve G M n
  have hm : (k : ℝ) ≤ (k : ℝ) * u.prob (ball M k) + C := by
    apply le_trans _ (add_le_add le_rfl (hC n))
    unfold Law.prob
    rw [← Law.scale, ← Law.expect_add]
    exact (u.expect_const k).symm.le.trans (u.mono fun x => by
      split
      · simp
      · next hx =>
        rw [mem_ball_iff M hg] at hx
        simp only [mul_zero, zero_add]
        exact_mod_cast le_of_not_ge hx)
  have hk' : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  apply le_of_mul_le_mul_left _ hk'
  change _ ≤ (k : ℝ) * u.prob _
  linarith [le_max_right (0 : ℝ) C]

end HornTable

end Hstar.Diffusion.Quadratic
