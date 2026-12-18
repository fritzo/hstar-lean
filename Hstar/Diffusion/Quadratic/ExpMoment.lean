module

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hstar.Diffusion.Quadratic.Mass
public import Hstar.Diffusion.Quadratic.PredicateLimit
import Hstar.Diffusion.Quadratic.HornTight

/-!
# Exponential moments and exponential tails from subcritical certificates

Lifts the linear expected-size recurrence of `HornTight` and the predicate
erasure certificate of `PredicateLimit` to exponential generating functions
`E[s ^ minSize x]` for `s > 1`. Every certified subcritical grammar therefore
admits a uniform exponential tail bound `P(minSize x ≥ k) ≤ C * s^(-k)` and a
strictly positive linear scale-cost lower bound on complexity shells.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

section Helpers

variable {A B X : Type}

/-- Every element in the finite support of `evolve G M n` has bounded `minSize` over `n ≤ N`. -/
private theorem exists_max_minSize_le (G : Grammar A B) (M : Algebra A B X)
    (hg : Generated M) (N : ℕ) :
    ∃ D : ℕ, ∀ n ≤ N,
      (evolve G M n).expect (fun x => (minSize M hg x : ℝ)) ≥ 0 ∧
      ∀ s : ℝ, 1 ≤ s →
        (evolve G M n).expect (fun x => s ^ (minSize M hg x) - 1) ≤ s ^ D - 1 := by
  classical
  have hex : ∀ n, ∃ Dn : ℕ, ∀ s : ℝ, 1 ≤ s →
      (evolve G M n).expect (fun x => s ^ (minSize M hg x) - 1) ≤ s ^ Dn - 1 := by
    intro n
    obtain ⟨S, hS⟩ := (evolve G M n).finite_sum
    refine ⟨S.sup (minSize M hg), fun s hs => ?_⟩
    rw [hS S (by rfl)]
    calc
      ∑ x ∈ S, (evolve G M n).mass x * (s ^ minSize M hg x - 1)
        ≤ ∑ x ∈ S, (evolve G M n).mass x * (s ^ (S.sup (minSize M hg)) - 1) := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ ((evolve G M n).mass_nonneg x)
          exact sub_le_sub_right (pow_le_pow_right₀ hs (Finset.le_sup hx)) 1
      _ = (∑ x ∈ S, (evolve G M n).mass x) * (s ^ (S.sup (minSize M hg)) - 1) := by
          rw [Finset.sum_mul]
      _ = s ^ (S.sup (minSize M hg)) - 1 := by
          have h1 := (evolve G M n).expect_const 1
          rw [hS S (by rfl)] at h1
          simp only [mul_one] at h1
          rw [h1, one_mul]
  choose Df hDf using hex
  refine ⟨(Finset.range (N + 1)).sup Df, fun n hn => ⟨?_, fun s hs => ?_⟩⟩
  · rw [← (evolve G M n).expect_const 0]
    exact Law.mono _ fun x => Nat.cast_nonneg _
  · exact (hDf n s hs).trans (sub_le_sub_right
      (pow_le_pow_right₀ hs (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))) 1)

/-- For any `K : ℕ` and `ε > 0`, there exists `s > 1` with `s ^ K - 1 ≤ ε`. -/
private theorem exists_gt_one_pow_sub_one_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 1 < s ∧ s ^ K - 1 ≤ ε := by
  have ht : Tendsto (fun s : ℝ => s ^ K - 1) (𝓝 1) (𝓝 (1 ^ K - 1)) :=
    (continuous_pow K).continuousAt.sub continuousAt_const
  simp only [one_pow, sub_self] at ht
  have hev := (tendsto_order.mp ht).2 ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨1 + δ / 2, by linarith, (hball ?_).le⟩
  rw [Real.dist_eq]
  simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
  linarith

/-- Quadratic step preservation: if `0 ≤ y ≤ y_*`, `0 ≤ η`, `0 ≤ α < 1`, `0 ≤ β`, and
`η + α * y_* + β * y_* ^ 2 ≤ y_*`, then `η + α * y + β * y ^ 2 ≤ y_*`. -/
private theorem quad_invariant {η α β y y_star : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hy0 : 0 ≤ y) (hy : y ≤ y_star)
    (hstar : η + α * y_star + β * y_star ^ 2 ≤ y_star) :
    η + α * y + β * y ^ 2 ≤ y_star := by
  have h1 : α * y ≤ α * y_star := mul_le_mul_of_nonneg_left hy hα
  have h2 : β * y ^ 2 ≤ β * y_star ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hy) hβ
  linarith

/-- Markov's inequality turns a uniform exponential moment bound into an exponential tail bound. -/
theorem prob_minSize_ge_le_of_expMoment {G : Grammar A B} {M : Algebra A B X}
    (hg : Generated M) {s C : ℝ} (hs : 1 < s)
    (hmom : ∀ n, (evolve G M n).expect (fun x => s ^ (minSize M hg x)) ≤ C) (n k : ℕ) :
    (evolve G M n).prob {x | k ≤ minSize M hg x} ≤ C / s ^ k := by
  classical
  have hsk : 0 < s ^ k := pow_pos (by linarith) k
  unfold Law.prob
  rw [le_div_iff₀ hsk, mul_comm, ← Law.scale]
  refine le_trans (Law.mono _ fun x => ?_) (hmom n)
  by_cases hx : k ≤ minSize M hg x
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_one]
    exact pow_le_pow_right₀ hs.le hx
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
    exact pow_nonneg (by linarith) _

end Helpers

namespace HornTable

variable {A B X E ι : Type} [Fintype E] [Fintype ι] [Nonempty ι]
  {G : Grammar A B} {M : Algebra A B X} {EG : EGraph M E} {cls : X → ι} {N : ℕ}

open Classical in
private theorem charge_exp (u : Law X) (G : Grammar A B) (f : B → X → X → ℝ) (g : X → ℝ) :
    G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y => g x * f b x y) =
      u.expect (fun x => g x * (G.p * G.operations.expect fun b => u.expect (f b x))) := by
  simp only [Law.scale]
  rw [Law.swap G.operations u, ← Law.scale]
  congr 1
  funext x
  rw [Law.scale, mul_left_comm]

/-- A subcritical `HornTable` certificate (`r < 1`) yields a uniform exponential moment
`sup_n E[s ^ minSize x] < ∞` for some `s > 1`. -/
theorem expMoment (T : HornTable G M EG cls N) (hg : Generated M)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j, T.weightedRate (EG.iter G N) w j ≤ r * w j) :
    ∃ s : ℝ, 1 < s ∧ ∃ C : ℝ, ∀ n,
      (evolve G M n).expect (fun x => s ^ (minSize M hg x)) ≤ C := by
  classical
  let d := minSize M hg
  let : Nonempty X := by
    obtain ⟨t, ht⟩ := (reset G M).total
    obtain ⟨x, _⟩ := Finset.nonempty_of_ne_empty (s := t) (by
      intro he; have := ht t (by rfl); simp [he] at this)
    exact ⟨x⟩
  let a := Function.invFun cls
  obtain ⟨k, hk⟩ := ((Set.finite_range (d ∘ a)).union (Set.finite_range (d ∘ EG.val))).bddAbove
  have da : ∀ x, d (a (cls x)) ≤ k := fun x => hk (.inl ⟨_, rfl⟩)
  have de : ∀ e, d (EG.val e) ≤ k := fun e => hk (.inr ⟨_, rfl⟩)
  have ca : ∀ x, cls (a (cls x)) = cls x := fun x => Function.invFun_eq ⟨x, rfl⟩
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
  let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ => hw i
  have hwmax_pos : 0 < wmax := hwmin_pos.trans_le ((Finset.inf'_le w (Finset.mem_univ (Classical.arbitrary ι))).trans
    (Finset.le_sup' w (Finset.mem_univ _)))
  let β : ℝ := G.p * (wmax / wmin ^ 2)
  have hβ0 : 0 ≤ β := mul_nonneg G.valid.1 (div_nonneg hwmax_pos.le (sq_nonneg _))
  obtain ⟨D, hD⟩ := exists_max_minSize_le G M hg N
  let K : ℕ := max (k + k + 1) D
  let y_star : ℝ := (1 - r) / (2 * (β + 1))
  have hy_star_pos : 0 < y_star := div_pos (sub_pos.mpr hr1) (by linarith)
  have hε_pos : 0 < min (y_star / wmax) ((1 - r) * y_star / (2 * wmax)) := by positivity
  obtain ⟨s, hs1, hs_le⟩ := exists_gt_one_pow_sub_one_le K hε_pos
  have hs0 : 0 ≤ s := by linarith
  let g : X → ℝ := fun x => s ^ d x - 1
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.mpr (one_le_pow₀ hs1.le)
  let Y : ℕ → ℝ := fun n => (evolve G M n).expect fun x => g x * w (cls x)
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by
    unfold Y
    rw [← (evolve G M n).expect_const 0]
    exact Law.mono _ fun x => mul_nonneg (hg0 x) (hw _).le
  let η : ℝ := (s ^ K - 1) * wmax
  have hη_le1 : η ≤ y_star := by
    have h1 := hs_le.trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 hwmax_pos.le).trans_eq (div_mul_cancel₀ _ hwmax_pos.ne')
  have hη_le2 : η ≤ (1 - r) * y_star / 2 := by
    have h2 := hs_le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right h2 hwmax_pos.le).trans_eq (by field_simp [hwmax_pos.ne'])
  have hcost (x : X) (hx : d x ≤ K) : g x * w (cls x) ≤ η :=
    mul_le_mul (sub_le_sub_right (pow_le_pow_right₀ hs1.le hx) 1)
      (Finset.le_sup' w (Finset.mem_univ _)) (hw _).le (sub_nonneg.mpr (one_le_pow₀ hs1.le))
  have hstep : ∀ n ≥ N, Y (n + 1) ≤ η + r * Y n + β * (Y n) ^ 2 := by
    intro n hn
    let u := evolve G M n
    let L := fun b x y => if T.keepL b x y then w (cls (M.op b x y)) else 0
    let R := fun b y x => if T.keepR b x y then w (cls (M.op b x y)) else 0
    obtain ⟨hl, hr⟩ := T.survival G.valid.1 w hw n hn
    have h : Y (n + 1) ≤ (1 - G.p) * η + G.p * G.operations.expect (fun b =>
        u.expect fun x => u.expect fun y =>
          η + (g x * L b x y + g y * R b y x) +
            (wmax / wmin ^ 2) * ((g x * w (cls x)) * (g y * w (cls y)))) := by
      unfold Y
      rw [evolve, expect_step]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.valid.2)
        exact (Law.mono _ fun a => hcost (M.gen a) (((mem_ball_iff M hg _ _).mp
          ⟨1, le_rfl, .gen a⟩).trans (le_trans (by omega) (le_max_left _ _)))).trans_eq
          (Law.expect_const _ _)
      apply mul_le_mul_of_nonneg_left _ G.valid.1
      apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
      have hη0 : 0 ≤ η := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hs1.le)) hwmax_pos.le
      have hquad0 : 0 ≤ (wmax / wmin ^ 2) * ((g x * w (cls x)) * (g y * w (cls y))) :=
        mul_nonneg (div_nonneg hwmax_pos.le (sq_nonneg _))
          (mul_nonneg (mul_nonneg (hg0 x) (hw _).le) (mul_nonneg (hg0 y) (hw _).le))
      by_cases hxy : T.keepL b x y ∧ T.keepR b x y
      · simp only [L, R, hxy.1, hxy.2, ↓reduceIte]
        have hpow : g (M.op b x y) ≤ g x + g y + g x * g y := by
          unfold g
          have h1 : s ^ d (M.op b x y) ≤ s ^ (d x + d y) := pow_le_pow_right₀ hs1.le (dop b x y)
          rw [pow_add] at h1
          nlinarith
        have hw_op : w (cls (M.op b x y)) ≤ wmax := Finset.le_sup' w (Finset.mem_univ _)
        have hwx : wmin ≤ w (cls x) := Finset.inf'_le w (Finset.mem_univ _)
        have hwy : wmin ≤ w (cls y) := Finset.inf'_le w (Finset.mem_univ _)
        have hquad_le : g x * g y * w (cls (M.op b x y)) ≤
            (wmax / wmin ^ 2) * ((g x * w (cls x)) * (g y * w (cls y))) := by
          have hmul : wmin ^ 2 * (g x * g y * w (cls (M.op b x y))) ≤
              wmax * ((g x * w (cls x)) * (g y * w (cls y))) := by
            have h1 : wmin ^ 2 ≤ w (cls x) * w (cls y) := by
              rw [sq]; exact mul_le_mul hwx hwy hwmin_pos.le (hw _).le
            have h2 : g x * g y * wmin ^ 2 ≤ g x * g y * (w (cls x) * w (cls y)) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg0 x) (hg0 y))
            have h3 : g x * g y * wmin ^ 2 * w (cls (M.op b x y)) ≤
                g x * g y * (w (cls x) * w (cls y)) * wmax :=
              mul_le_mul h2 hw_op (hw _).le (mul_nonneg (mul_nonneg (hg0 x) (hg0 y)) (mul_nonneg (hw _).le (hw _).le))
            linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hwmin_pos 2)]
          linarith
        have hmul_op := mul_le_mul_of_nonneg_right hpow (hw (cls (M.op b x y))).le
        linarith
      · have hsm : g (M.op b x y) * w (cls (M.op b x y)) ≤ η :=
          hcost _ ((small b x y hxy).trans (le_trans (by omega) (le_max_left _ _)))
        have hLR0 : 0 ≤ g x * L b x y + g y * R b y x :=
          add_nonneg (mul_nonneg (hg0 x) (by unfold L; split <;> first | exact (hw _).le | exact le_rfl))
            (mul_nonneg (hg0 y) (by unfold R; split <;> first | exact (hw _).le | exact le_rfl))
        linarith
    have swapR (b : B) : u.expect (fun x => u.expect fun y => g y * R b y x) =
        u.expect (fun y => u.expect fun x => g y * R b y x) := Law.swap u u _
    have hprod : u.expect (fun x => u.expect fun y =>
        (wmax / wmin ^ 2) * ((g x * w (cls x)) * (g y * w (cls y)))) =
        (wmax / wmin ^ 2) * (Y n) ^ 2 := by
      simp only [Law.scale, sq]
      congr 1
      change u.expect (fun x => (g x * w (cls x)) * Y n) = Y n * Y n
      simp_rw [mul_comm (g _ * w (cls _)) (Y n)]
      rw [Law.scale]
    simp only [Law.expect_add, Law.expect_const, swapR] at h
    rw [hprod] at h
    rw [mul_add, mul_add, mul_add G.p, charge_exp u G L g, charge_exp u G R g, ← Law.expect_add] at h
    have hlin : u.expect (fun x => g x * (G.p * G.operations.expect fun b => u.expect (L b x)) +
        g x * (G.p * G.operations.expect fun b => u.expect (R b x))) ≤ r * Y n := by
      unfold Y
      rw [← Law.scale]
      apply Law.mono; intro x
      rw [← mul_add, mul_left_comm r]
      exact mul_le_mul_of_nonneg_left ((add_le_add (hl _ x rfl) (hr _ x rfl)).trans (hspec _)) (hg0 x)
    have h1 : (1 - G.p) * η + G.p * η = η := by ring
    have h2 : G.p * (wmax / wmin ^ 2 * Y n ^ 2) = β * (Y n) ^ 2 := by dsimp [β]; ring
    linarith
  have hY_le_N : ∀ n ≤ N, Y n ≤ y_star := by
    intro n hn
    unfold Y
    calc
      (evolve G M n).expect (fun x => g x * w (cls x))
        ≤ (evolve G M n).expect (fun x => g x * wmax) :=
          Law.mono _ fun x => mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ _)) (hg0 x)
      _ = wmax * (evolve G M n).expect g := by
          simp_rw [mul_comm (g _) wmax]; exact Law.scale _ _ _
      _ ≤ wmax * (s ^ D - 1) := mul_le_mul_of_nonneg_left ((hD n hn).2 s hs1.le) hwmax_pos.le
      _ ≤ wmax * (s ^ K - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ hs1.le (le_max_right _ _)) 1) hwmax_pos.le
      _ = η := mul_comm _ _
      _ ≤ y_star := hη_le1
  have hstar_inv : η + r * y_star + β * y_star ^ 2 ≤ y_star := by
    have hβy : β * y_star ≤ (1 - r) / 2 := by
      dsimp [y_star]
      have hpos : (0 : ℝ) < β + 1 := by linarith
      have hlt : β / (β + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      calc
        β * ((1 - r) / (2 * (β + 1))) = (β / (β + 1)) * ((1 - r) / 2) := by
          field_simp [hpos.ne']
        _ ≤ 1 * ((1 - r) / 2) := mul_le_mul_of_nonneg_right hlt (by linarith)
        _ = (1 - r) / 2 := one_mul _
    have hsq : β * y_star ^ 2 ≤ (1 - r) * y_star / 2 := by
      calc
        β * y_star ^ 2 = (β * y_star) * y_star := by ring
        _ ≤ ((1 - r) / 2) * y_star := mul_le_mul_of_nonneg_right hβy hy_star_pos.le
        _ = (1 - r) * y_star / 2 := by ring
    linarith
  have hY_all : ∀ n, Y n ≤ y_star := by
    intro n
    by_cases hn : n ≤ N
    · exact hY_le_N n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      clear hn
      induction m with
      | zero => simpa using hY_le_N N le_rfl
      | succ m ih =>
        rw [← Nat.add_assoc]
        exact (hstep (N + m) (Nat.le_add_right N m)).trans
          (quad_invariant hr0 hβ0 (hY0 _) ih hstar_inv)
  refine ⟨s, hs1, 1 + y_star / wmin, fun n => ?_⟩
  have hg_bound : (evolve G M n).expect g ≤ y_star / wmin := by
    rw [le_div_iff₀ hwmin_pos, mul_comm, ← Law.scale]
    refine le_trans (Law.mono _ fun x => ?_) (hY_all n)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ _)) (hg0 x)
  have hsplit : (evolve G M n).expect (fun x => s ^ d x) =
      1 + (evolve G M n).expect g := by
    have h : (fun x => s ^ d x) = fun x => 1 + g x := funext fun x => by dsimp [g]; ring
    rw [h, Law.expect_add, Law.expect_const]
  linarith

end HornTable

namespace PredicateTable

variable {A B X I : Type} {M : Algebra A B X} {T : PredicateTable M I}
  {G : Grammar A B} {l r : B → I} {v : I → ℝ} {N : ℕ}

/-- A subcritical predicate-erasure certificate (`rate G l r v < 1`) yields a uniform
exponential moment `sup_n E[s ^ minSize x] < ∞` for some `s > 1` on any generated algebra. -/
theorem Erasers.expMoment [Finite B] (e : T.Erasers l r) (h : T.Floors G N v)
    (hg : Generated M) (hs : rate G l r v < 1) :
    ∃ s : ℝ, 1 < s ∧ ∃ C : ℝ, ∀ n,
      (evolve G M n).expect (fun x => s ^ (minSize M hg x)) ≤ C := by
  classical
  let d := minSize M hg
  obtain ⟨g₀⟩ := G.generators.nonempty
  have dg₀ : d (M.gen g₀) ≤ 1 := (mem_ball_iff M hg _ _).mp ⟨1, le_rfl, .gen g₀⟩
  have dop (b : B) (x y : X) : d (M.op b x y) ≤ d x + d y :=
    (mem_ball_iff M hg _ _).mp ⟨_, le_rfl, .op b (Nat.find_spec (hg x)) (Nat.find_spec (hg y))⟩
  -- For each `b`, when both sides erase, the output is a single constant of bounded size.
  let cSize : B → ℕ := fun b =>
    if hxy : (∃ x, x ∈ T.event (l b)) ∧ (∃ y, y ∈ T.event (r b)) then
      d (M.op b hxy.1.choose hxy.2.choose)
    else 1
  have hcSize : ∀ b x y, x ∈ T.event (l b) → y ∈ T.event (r b) → d (M.op b x y) ≤ cSize b := by
    intro b x y hx hy
    have hxy : (∃ x', x' ∈ T.event (l b)) ∧ (∃ y', y' ∈ T.event (r b)) := ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hdef : cSize b = d (M.op b hxy.1.choose hxy.2.choose) := by
      dsimp [cSize]
      split
      · rfl
      · next h' => exact (h' hxy).elim
    rw [hdef]
    have heq : M.op b x y = M.op b hxy.1.choose hxy.2.choose :=
      (e.left b x hx y hxy.2.choose).trans
        (e.right b hxy.2.choose hxy.2.choose_spec x hxy.1.choose)
    rw [heq]
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range cSize).bddAbove
  obtain ⟨D, hD⟩ := exists_max_minSize_le G M hg N
  let K : ℕ := max (max K₀ 1) D
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  let ρ := rate G l r v
  have hρ0 : 0 ≤ ρ := h.rate_nonneg l r
  have hρ1 : ρ < 1 := hs
  let α : ℝ := (1 + ρ) / 2
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  let y_star : ℝ := (1 - α) / (2 * (G.p + 1))
  have hy_star_pos : 0 < y_star := div_pos (sub_pos.mpr hα1) (by linarith [G.valid.1])
  have hε_pos : 0 < min y_star ((1 - α) * y_star / 2) := by positivity
  obtain ⟨s₀, hs₀1, hs₀_le⟩ := exists_gt_one_pow_sub_one_le K hε_pos
  -- Also ensure `s * ρ ≤ α`.
  let s : ℝ := if ρ = 0 then s₀ else min s₀ (α / ρ)
  have hs1 : 1 < s := by
    dsimp [s]
    split
    · exact hs₀1
    · next hρne =>
      have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρne)
      exact lt_min hs₀1 ((one_lt_div hρ_pos).mpr (by dsimp [α]; linarith))
  have hs_le_s₀ : s ≤ s₀ := by
    dsimp [s]; split
    · exact le_rfl
    · exact min_le_left _ _
  have hsρ_le : s * ρ ≤ α := by
    dsimp [s]; split
    · next hρ0' => simp [hρ0', hα0]
    · next hρne =>
      have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρne)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ0).trans_eq (div_mul_cancel₀ _ hρne)
  have hs_pow_le : s ^ K - 1 ≤ min y_star ((1 - α) * y_star / 2) :=
    (sub_le_sub_right (pow_le_pow_left₀ (by linarith) hs_le_s₀ K) 1).trans hs₀_le
  let g : X → ℝ := fun x => s ^ d x - 1
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.mpr (one_le_pow₀ hs1.le)
  let Y : ℕ → ℝ := fun n => (evolve G M n).expect g
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by
    unfold Y; rw [← (evolve G M n).expect_const 0]; exact Law.mono _ hg0
  let η : ℝ := s ^ K - 1
  have hη0 : 0 ≤ η := sub_nonneg.mpr (one_le_pow₀ hs1.le)
  have hstep : ∀ n ≥ N, Y (n + 1) ≤ η + α * Y n + G.p * (Y n) ^ 2 := by
    intro n hn
    let u := evolve G M n
    have hpoint : ∀ b x y,
        g (M.op b x y) ≤
          η + s * (if y ∉ T.event (r b) then g x else 0) +
              s * (if x ∉ T.event (l b) then g y else 0) + g x * g y := by
      intro b x y
      have hs0 : 0 ≤ s := by linarith
      have hgx := hg0 x
      have hgy := hg0 y
      by_cases hx : x ∈ T.event (l b)
      · by_cases hy : y ∈ T.event (r b)
        · have hle : d (M.op b x y) ≤ K :=
            (hcSize b x y hx hy).trans ((hK₀ ⟨b, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)))
          have hg_le : g (M.op b x y) ≤ η := sub_le_sub_right (pow_le_pow_right₀ hs1.le hle) 1
          simp only [hx, hy, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
          nlinarith
        · have heq : M.op b x y = M.op b x (M.gen g₀) := e.left b x hx y (M.gen g₀)
          have hle : d (M.op b x y) ≤ d x + 1 := by
            rw [heq]; exact (dop b x (M.gen g₀)).trans (Nat.add_le_add_left dg₀ _)
          have hpow : g (M.op b x y) ≤ (s - 1) + s * g x := by
            unfold g
            have h1 : s ^ d (M.op b x y) ≤ s ^ (d x + 1) := pow_le_pow_right₀ hs1.le hle
            rw [pow_succ] at h1
            linarith
          have hs_le_η : s - 1 ≤ η := by
            dsimp [η]
            have : s ^ 1 ≤ s ^ K := pow_le_pow_right₀ hs1.le hK1
            rw [pow_one] at this; linarith
          simp only [hx, hy, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
          nlinarith
      · by_cases hy : y ∈ T.event (r b)
        · have heq : M.op b x y = M.op b (M.gen g₀) y := e.right b y hy x (M.gen g₀)
          have hle : d (M.op b x y) ≤ d y + 1 := by
            rw [heq]; have := dop b (M.gen g₀) y; omega
          have hpow : g (M.op b x y) ≤ (s - 1) + s * g y := by
            unfold g
            have h1 : s ^ d (M.op b x y) ≤ s ^ (d y + 1) := pow_le_pow_right₀ hs1.le hle
            rw [pow_succ] at h1
            linarith
          have hs_le_η : s - 1 ≤ η := by
            dsimp [η]
            have : s ^ 1 ≤ s ^ K := pow_le_pow_right₀ hs1.le hK1
            rw [pow_one] at this; linarith
          simp only [hx, hy, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
          nlinarith
        · have hpow : g (M.op b x y) ≤ g x + g y + g x * g y := by
            unfold g
            have h1 : s ^ d (M.op b x y) ≤ s ^ (d x + d y) := pow_le_pow_right₀ hs1.le (dop b x y)
            rw [pow_add] at h1
            nlinarith
          simp only [hx, hy, not_false_eq_true, ↓reduceIte]
          nlinarith
    have hmain : Y (n + 1) ≤ (1 - G.p) * η + G.p * G.operations.expect (fun b =>
        u.expect fun x => u.expect fun y =>
          η + s * (if y ∉ T.event (r b) then g x else 0) +
              s * (if x ∉ T.event (l b) then g y else 0) + g x * g y) := by
      unfold Y
      rw [evolve, expect_step]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.valid.2)
        refine (Law.mono _ fun a => ?_).trans_eq (Law.expect_const _ _)
        have h1 : d (M.gen a) ≤ K := ((mem_ball_iff M hg _ _).mp ⟨1, le_rfl, .gen a⟩).trans hK1
        exact sub_le_sub_right (pow_le_pow_right₀ hs1.le h1) 1
      apply mul_le_mul_of_nonneg_left _ G.valid.1
      exact Law.mono _ fun b => Law.mono _ fun x => Law.mono _ fun y => hpoint b x y
    have hL (b : B) : u.expect (fun x => u.expect fun y =>
        s * (if y ∉ T.event (r b) then g x else 0)) =
        s * u.prob {y | y ∉ T.event (r b)} * Y n := by
      have hinner : ∀ x, u.expect (fun y => s * (if y ∉ T.event (r b) then g x else 0)) =
          (s * g x) * u.prob {y | y ∉ T.event (r b)} := by
        intro x
        unfold Law.prob
        rw [← Law.scale]
        congr 1; funext y
        by_cases hy : y ∈ T.event (r b) <;> simp [hy]
      simp_rw [hinner, mul_comm (s * g _) (u.prob _), Law.scale]
      change u.prob {y | y ∉ T.event (r b)} * (s * Y n) = _
      ring
    have hR (b : B) : u.expect (fun x => u.expect fun y =>
        s * (if x ∉ T.event (l b) then g y else 0)) =
        s * u.prob {x | x ∉ T.event (l b)} * Y n := by
      have hinner : ∀ x, u.expect (fun y => s * (if x ∉ T.event (l b) then g y else 0)) =
          (if x ∉ T.event (l b) then s * Y n else 0) := by
        intro x
        by_cases hx : x ∈ T.event (l b)
        · simp [hx]
        · simp only [hx, not_false_eq_true, ↓reduceIte, Law.scale]; rfl
      simp_rw [hinner]
      unfold Law.prob
      rw [mul_right_comm, ← Law.scale u (s * Y n)]
      congr 1
      funext x
      by_cases hx : x ∈ T.event (l b) <;> simp [hx]
    have hP : u.expect (fun x => u.expect fun y => g x * g y) = (Y n) ^ 2 := by
      simp_rw [Law.scale]
      rw [sq, ← Law.scale]
      congr 1; funext x; ring
    simp only [Law.expect_add, Law.expect_const, hL, hR] at hmain
    rw [hP] at hmain
    have hsurv : G.p * (G.operations.expect (fun b => s * u.prob {y | y ∉ T.event (r b)} * Y n) +
        G.operations.expect (fun b => s * u.prob {x | x ∉ T.event (l b)} * Y n)) ≤
        α * Y n := by
      have h1 : G.operations.expect (fun b => s * u.prob {y | y ∉ T.event (r b)} * Y n) =
          s * Y n * G.operations.expect (fun b => u.prob {y | y ∉ T.event (r b)}) := by
        rw [← Law.scale]; congr 1; funext b; ring
      have h2 : G.operations.expect (fun b => s * u.prob {x | x ∉ T.event (l b)} * Y n) =
          s * Y n * G.operations.expect (fun b => u.prob {x | x ∉ T.event (l b)}) := by
        rw [← Law.scale]; congr 1; funext b; ring
      rw [h1, h2]
      have hsr := survival h r n hn
      have hsl := survival h l n hn
      have hrate : G.p * (G.operations.expect (fun b => u.prob {y | y ∉ T.event (r b)}) +
          G.operations.expect (fun b => u.prob {x | x ∉ T.event (l b)})) ≤ ρ := by
        dsimp [ρ, rate]
        exact mul_le_mul_of_nonneg_left (by linarith) G.valid.1
      have hcomb : G.p * (s * Y n * G.operations.expect (fun b => u.prob {y | y ∉ T.event (r b)}) +
          s * Y n * G.operations.expect (fun b => u.prob {x | x ∉ T.event (l b)})) =
          s * (G.p * (G.operations.expect (fun b => u.prob {y | y ∉ T.event (r b)}) +
            G.operations.expect (fun b => u.prob {x | x ∉ T.event (l b)}))) * Y n := by ring
      rw [hcomb]
      calc
        s * (G.p * (G.operations.expect (fun b => u.prob {y | y ∉ T.event (r b)}) +
            G.operations.expect (fun b => u.prob {x | x ∉ T.event (l b)}))) * Y n
          ≤ (s * ρ) * Y n := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrate (by linarith)) (hY0 n)
        _ ≤ α * Y n := mul_le_mul_of_nonneg_right hsρ_le (hY0 n)
    linarith
  have hY_le_N : ∀ n ≤ N, Y n ≤ y_star := by
    intro n hn
    calc
      Y n ≤ s ^ D - 1 := (hD n hn).2 s hs1.le
      _ ≤ s ^ K - 1 := sub_le_sub_right (pow_le_pow_right₀ hs1.le (le_max_right _ _)) 1
      _ ≤ y_star := hs_pow_le.trans (min_le_left _ _)
  have hstar_inv : η + α * y_star + G.p * y_star ^ 2 ≤ y_star := by
    have hη_le : η ≤ (1 - α) * y_star / 2 := hs_pow_le.trans (min_le_right _ _)
    have hpy : G.p * y_star ≤ (1 - α) / 2 := by
      dsimp [y_star]
      have hpos : (0 : ℝ) < G.p + 1 := by linarith [G.valid.1]
      have hlt : G.p / (G.p + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      calc
        G.p * ((1 - α) / (2 * (G.p + 1))) = (G.p / (G.p + 1)) * ((1 - α) / 2) := by
          field_simp [hpos.ne']
        _ ≤ 1 * ((1 - α) / 2) := mul_le_mul_of_nonneg_right hlt (by linarith)
        _ = (1 - α) / 2 := one_mul _
    have hsq : G.p * y_star ^ 2 ≤ (1 - α) * y_star / 2 := by
      calc
        G.p * y_star ^ 2 = (G.p * y_star) * y_star := by ring
        _ ≤ ((1 - α) / 2) * y_star := mul_le_mul_of_nonneg_right hpy hy_star_pos.le
        _ = (1 - α) * y_star / 2 := by ring
    linarith
  have hY_all : ∀ n, Y n ≤ y_star := by
    intro n
    by_cases hn : n ≤ N
    · exact hY_le_N n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      clear hn
      induction m with
      | zero => simpa using hY_le_N N le_rfl
      | succ m ih =>
        rw [← Nat.add_assoc]
        exact (hstep (N + m) (Nat.le_add_right N m)).trans
          (quad_invariant hα0 G.valid.1 (hY0 _) ih hstar_inv)
  refine ⟨s, hs1, 1 + y_star, fun n => ?_⟩
  have hsplit : (evolve G M n).expect (fun x => s ^ d x) = 1 + Y n := by
    have h : (fun x => s ^ d x) = fun x => 1 + g x := funext fun x => by dsimp [g]; ring
    rw [h, Law.expect_add, Law.expect_const]
  linarith [hY_all n]

end PredicateTable

end Hstar.Diffusion.Quadratic
