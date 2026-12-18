module

public import Hstar.Diffusion.Quadratic.Upper
public import Hstar.Diffusion.Quadratic.Growth
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# Left-erasing equations and universal entropy and tightness bounds
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

/-- For each binary operation, a set of left arguments that erase the right argument. -/
structure Erasing (M : Algebra A B X) where
  erases : B → Set X
  target : B → X → X
  eq_target : ∀ b x, x ∈ erases b → ∀ y, M.op b x y = target b x

namespace Erasing

variable {M : Algebra A B X} (K : Erasing M) (G : Grammar A B)

/-- Probability that the sampled operation and left argument erase the right argument. -/
def prob (u : Law X) : ℝ :=
  G.operations.expect fun b => u.prob (K.erases b)

theorem prob_bounds (u : Law X) : 0 ≤ K.prob G u ∧ K.prob G u ≤ 1 := by
  unfold prob
  constructor
  · rw [← G.operations.expect_const 0]
    exact G.operations.mono fun b => (u.prob_bounds (K.erases b)).1
  · rw [← G.operations.expect_const 1]
    exact G.operations.mono fun b => (u.prob_bounds (K.erases b)).2

private theorem expect_mul_right {Y : Type} (u : Law Y) (f : Y → ℝ) (c : ℝ) :
    u.expect (fun y => f y * c) = u.expect f * c := by
  obtain ⟨s, hs⟩ := u.finite_sum
  simp only [hs s (by rfl), Finset.sum_mul, mul_assoc]

private theorem expect_sub {Y : Type} (u : Law Y) (f g : Y → ℝ) :
    u.expect (fun y => f y - g y) = u.expect f - u.expect g := by
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (by rfl), hs s (by rfl), hs s (by rfl), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem mass_op_le (u : Law X) {b : B} {x : X} (hx : x ∈ K.erases b) (y : X) :
    G.p * (G.operations.mass b * u.mass x) ≤ (step G M u).mass (M.op b x y) := by
  classical
  unfold Law.mass
  rw [expect_step]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
    ((reset G M).mass_nonneg (M.op b x y))) (mul_le_mul_of_nonneg_left ?_ G.valid.1)
  have h1 : G.operations.mass b * u.mass x =
      G.operations.expect (fun c => u.expect fun z => u.expect fun _ =>
        if c = b ∧ z = x then 1 else 0) := by
    rw [← Law.expect_single]
    congr 1
    funext c
    by_cases hc : c = b
    · simp only [hc, true_and, ↓reduceIte]
      unfold Law.mass
      congr 1
      funext z
      by_cases hz : z = x <;> simp [hz, Law.expect_const]
    · simp [hc, Law.expect_const]
  change G.operations.mass b * u.mass x ≤ _
  rw [h1]
  apply Law.mono
  intro c
  apply Law.mono
  intro z
  apply Law.mono
  intro w
  split
  · next h =>
    rcases h with ⟨rfl, rfl⟩
    simp [K.eq_target c z hx]
  · split <;> simp

theorem entropy_step_le (u : Law X) (hp : 0 < G.p) (hl : G.p < 1) :
    entropy (step G M u) ≤ productionEntropy G + G.p * (2 - K.prob G u) * entropy u := by
  classical
  unfold entropy
  rw [expect_step]
  have ha := sub_pos.mpr hl
  calc
    _ ≤ (1 - G.p) * G.generators.expect (fun a =>
        -Real.log (1 - G.p) + -Real.log (G.generators.mass a)) +
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (-Real.log G.p + -Real.log (G.operations.mass b)) +
          (-Real.log (u.mass x) +
            if x ∈ K.erases b then 0 else -Real.log (u.mass y))) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ ha.le
        apply Law.mono_pos
        intro a h
        have hh := Real.log_le_log (mul_pos ha h) (mass_gen_le G M u a)
        rw [Real.log_mul ha.ne' h.ne'] at hh
        linarith
      · apply mul_le_mul_of_nonneg_left _ hp.le
        apply Law.mono_pos
        intro b hb
        apply Law.mono_pos
        intro x hx
        apply Law.mono_pos
        intro y hy
        by_cases he : x ∈ K.erases b
        · simp only [he, ↓reduceIte, add_zero]
          have hh := Real.log_le_log (mul_pos hp (mul_pos hb hx)) (K.mass_op_le G u he y)
          rw [Real.log_mul hp.ne' (mul_pos hb hx).ne', Real.log_mul hb.ne' hx.ne'] at hh
          linarith
        · simp only [he, ↓reduceIte]
          have hh := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hx hy)))
            (Hstar.Diffusion.Quadratic.mass_op_le G M u b x y)
          rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
            Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne'] at hh
          linarith
    _ = _ := by
      have hy : ∀ b : B,
          u.expect (fun x => u.expect fun y =>
            if x ∈ K.erases b then (0 : ℝ) else -Real.log (u.mass y)) =
          (1 - u.prob (K.erases b)) * entropy u := by
        intro b
        have hi : ∀ x,
            u.expect (fun y => if x ∈ K.erases b then (0 : ℝ) else -Real.log (u.mass y)) =
            (1 - if x ∈ K.erases b then (1 : ℝ) else 0) * entropy u := by
          intro x
          by_cases hx : x ∈ K.erases b
          · simp [hx, Law.expect_const]
          · simp [hx, entropy]
        simp only [hi, expect_mul_right, expect_sub, Law.expect_const]
        rfl
      have hb : G.operations.expect (fun b => (1 - u.prob (K.erases b)) * entropy u) =
          (1 - K.prob G u) * entropy u := by
        rw [expect_mul_right, expect_sub, Law.expect_const]
        rfl
      simp only [Law.expect_add, Law.expect_const, hy, hb]
      simp only [productionEntropy, entropy]
      ring

theorem boundedEntropy_of_eventually_lt (hp : 0 < G.p) (hl : G.p < 1)
    {m : ℝ} {N : ℕ} (hm : ∀ n ≥ N, m ≤ K.prob G (evolve G M n))
    (hpm : G.p * (2 - m) < 1) : BoundedEntropy G M := by
  let r := G.p * (2 - m)
  have h1r : 0 < 1 - r := sub_pos.mpr hpm
  let C0 := (Finset.range (N + 1)).sup' (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩)
    (fun n => entropy (evolve G M n))
  let C := max C0 (productionEntropy G / (1 - r))
  have hC : productionEntropy G ≤ C * (1 - r) :=
    (div_le_iff₀ h1r).mp (le_max_right _ _)
  have hge : ∀ k, entropy (evolve G M (N + k)) ≤ C := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact (Finset.le_sup' (f := fun n => entropy (evolve G M n))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans (le_max_left _ _)
    | succ k ih =>
      rw [← Nat.add_assoc, evolve]
      apply (K.entropy_step_le G _ hp hl).trans
      have hmk := hm (N + k) (Nat.le_add_right N k)
      have hent : 0 ≤ entropy (evolve G M (N + k)) := by
        unfold entropy
        rw [← (evolve G M (N + k)).expect_const 0]
        exact Law.mono _ fun x =>
          neg_nonneg.mpr (Real.log_nonpos ((evolve G M (N + k)).mass_nonneg x)
            ((evolve G M (N + k)).mass_le_one x))
      have h1 : G.p * (2 - K.prob G (evolve G M (N + k))) ≤ r :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      have h2 : G.p * (2 - K.prob G (evolve G M (N + k))) * entropy (evolve G M (N + k)) ≤
          r * entropy (evolve G M (N + k)) := mul_le_mul_of_nonneg_right h1 hent
      have hr : 0 ≤ r := by
        have hm1 : m ≤ 1 := (hm N le_rfl).trans (K.prob_bounds G _).2
        exact mul_nonneg hp.le (by linarith)
      linarith [mul_le_mul_of_nonneg_left ih hr]
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' (f := fun i => entropy (evolve G M i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    exact hge k

private theorem double_le_erasing (u : Law X) {r : ℕ}
    (he : ∀ b x, x ∈ K.erases b → x ∈ ball M r)
    (ht : ∀ b x, x ∈ K.erases b → K.target b x ∈ ball M (r + r + 1)) :
    1 - G.p + G.p * (K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r)) ≤
      (step G M u).prob (ball M (r + r + 1)) := by
  classical
  unfold Law.prob
  rw [expect_step]
  have hreset : G.generators.expect (fun a => if M.gen a ∈ ball M (r + r + 1) then (1 : ℝ) else 0) = 1 := by
    have h : ∀ a, M.gen a ∈ ball M (r + r + 1) := fun a => ⟨1, by omega, .gen a⟩
    simp [h, Law.expect_const]
  rw [hreset, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  have hlhs : K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r) =
      G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then 1 else 0) := by
    have hinner : ∀ b,
        u.expect (fun x => u.expect fun y =>
          if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then (1 : ℝ) else 0) =
        u.prob (K.erases b) + (u.prob (ball M r) - u.prob (K.erases b)) * u.prob (ball M r) := by
      intro b
      have hx : ∀ x,
          u.expect (fun y =>
            if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then (1 : ℝ) else 0) =
          (if x ∈ K.erases b then (1 : ℝ) else 0) +
          ((if x ∈ ball M r then (1 : ℝ) else 0) - (if x ∈ K.erases b then (1 : ℝ) else 0)) *
            u.prob (ball M r) := by
        intro x
        by_cases h1 : x ∈ K.erases b
        · simp [h1, he b x h1, Law.expect_const]
        · by_cases h2 : x ∈ ball M r
          · simp [h1, h2, Law.prob]
          · simp [h1, h2, Law.expect_const]
      simp only [hx, Law.expect_add, expect_mul_right, expect_sub]
      rfl
    simp only [hinner, Law.expect_add, expect_mul_right, expect_sub, Law.expect_const]
    rfl
  change K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r) ≤ _
  rw [hlhs]
  apply Law.mono
  intro b
  apply Law.mono
  intro x
  apply Law.mono
  intro y
  split
  · next h =>
    rcases h with h1 | ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩
    · rw [K.eq_target b x h1]
      simp [ht b x h1]
    · have hm : M.op b x y ∈ ball M (r + r + 1) := ⟨i + j, by omega, .op b hx hy⟩
      simp [hm]
  · split <;> simp

theorem tight_of_eventually_le {R : ℕ}
    (he : ∀ b x, x ∈ K.erases b → x ∈ ball M R)
    (ht : ∀ b x, x ∈ K.erases b → K.target b x ∈ ball M R)
    {m : ℝ} {N : ℕ} (hm : ∀ n ≥ N, m ≤ K.prob G (evolve G M n))
    (hpm : G.p * (2 - m) ≤ 1) : Tight G M := by
  by_cases hp0 : G.p = 0
  · exact tight_of_le G M (by linarith)
  have hp : 0 < G.p := lt_of_le_of_ne G.valid.1 (Ne.symm hp0)
  have hball : ∀ r s : ℕ, r ≤ s → ∀ x, x ∈ ball M r → x ∈ ball M s := by
    rintro r s hrs x ⟨i, hi, hx⟩
    exact ⟨i, hi.trans hrs, hx⟩
  intro ε hε
  by_contra! h
  have hinit : ∃ r0 ≥ R, ∀ n ≤ N, (evolve G M n).prob (ball M r0) = 1 := by
    have hsub : ∀ k, (evolve G M k).prob (ball M (2 ^ k)) = 1 := by
      intro k
      induction k with
      | zero =>
        unfold evolve Law.prob reset
        rw [Law.expect_map]
        have h1 : ∀ a, M.gen a ∈ ball M 1 := fun a => ⟨1, le_rfl, .gen a⟩
        simp [h1, Law.expect_const]
      | succ k ih =>
        apply le_antisymm ((evolve G M (k + 1)).prob_bounds _).2
        have h1 : 1 - G.p + G.p * ((evolve G M k).prob (ball M (2 ^ k))) ^ 2 ≤
            (evolve G M (k + 1)).prob (ball M (2 ^ (k + 1))) := by
          classical
          rw [evolve]
          unfold Law.prob
          rw [expect_step]
          have hr : G.generators.expect (fun a =>
              if M.gen a ∈ ball M (2 ^ (k + 1)) then (1 : ℝ) else 0) = 1 := by
            have ha : ∀ a, M.gen a ∈ ball M (2 ^ (k + 1)) := fun a =>
              ⟨1, Nat.one_le_two_pow, .gen a⟩
            simp [ha, Law.expect_const]
          rw [hr, mul_one]
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ G.valid.1
          change ((evolve G M k).prob (ball M (2 ^ k))) ^ 2 ≤ _
          rw [← (evolve G M k).both, ← G.operations.expect_const ((evolve G M k).expect _)]
          apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
          split
          · next hxy =>
            obtain ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩ := hxy
            have hm : M.op b x y ∈ ball M (2 ^ (k + 1)) :=
              ⟨i + j, by rw [Nat.pow_succ]; omega, .op b hx hy⟩
            simp [hm]
          · split <;> simp
        rw [ih] at h1
        linarith
    refine ⟨max R (2 ^ N), le_max_left _ _, fun n hn => ?_⟩
    apply le_antisymm ((evolve G M n).prob_bounds _).2
    rw [← hsub n]
    apply Law.mono
    intro x
    split
    · next hx =>
      have hle : 2 ^ n ≤ max R (2 ^ N) :=
        (Nat.pow_le_pow_right (by omega) hn).trans (le_max_right _ _)
      simp [hball (2 ^ n) (max R (2 ^ N)) hle x hx]
    · split <;> simp
  obtain ⟨r0, hr0, hcov⟩ := hinit
  let step_inc := G.p * ε ^ 2
  have hinc : 0 < step_inc := by positivity
  have aux : ∀ k : ℕ, ∃ r ≥ R, ∀ n, (k : ℝ) * step_inc ≤ (evolve G M n).prob (ball M r) := by
    intro k
    induction k with
    | zero =>
      exact ⟨r0, hr0, fun n => by simpa using ((evolve G M n).prob_bounds (ball M r0)).1⟩
    | succ k ih =>
      obtain ⟨r, hrR, hr⟩ := ih
      obtain ⟨j, hj⟩ := h r
      let t := (k : ℝ) * step_inc
      have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hinc.le
      have ht1 : t < 1 - ε := lt_of_le_of_lt (hr j) hj
      have hl : t + step_inc ≤ 1 - G.p + G.p * (m + (t - m) * t) := by
        have h1 : 0 ≤ (1 - t) * (1 - G.p * (2 - m)) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hpm)
        have h2 : ε ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
        have h3 : G.p * ε ^ 2 ≤ G.p * (1 - t) ^ 2 := mul_le_mul_of_nonneg_left h2 hp.le
        dsimp only [step_inc]
        nlinarith
      refine ⟨max r0 (r + r + 1), hr0.trans (le_max_left _ _), fun n => ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      by_cases hn : n ≤ N
      · have h1 : (evolve G M n).prob (ball M (max r0 (r + r + 1))) = 1 := by
          apply le_antisymm ((evolve G M n).prob_bounds _).2
          rw [← hcov n hn]
          apply Law.mono; intro x
          split
          · next hx => simp [hball r0 (max r0 (r + r + 1)) (le_max_left _ _) x hx]
          · split <;> simp
        rw [h1]
        have hle1 : t + step_inc ≤ 1 := by
          have hm1 : m ≤ 1 := (hm N le_rfl).trans (K.prob_bounds G _).2
          have h4 : m + (t - m) * t ≤ 1 := by
            nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 + t - m by linarith)]
          have h5 : 1 - G.p + G.p * (m + (t - m) * t) ≤ 1 := by
            nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
          exact hl.trans h5
        exact hle1
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hn' : N ≤ n' := by omega
        have hmn' := hm n' hn'
        have htn' := hr n'
        have htn'1 : (evolve G M n').prob (ball M r) ≤ 1 :=
          ((evolve G M n').prob_bounds _).2
        have hstep : 1 - G.p + G.p * (m + (t - m) * t) ≤
            (evolve G M (n' + 1)).prob (ball M (r + r + 1)) := by
          have hmono : m + (t - m) * t ≤
              K.prob G (evolve G M n') +
                ((evolve G M n').prob (ball M r) - K.prob G (evolve G M n')) *
                  (evolve G M n').prob (ball M r) := by
            have h1 : m * (1 - t) ≤ K.prob G (evolve G M n') * (1 - t) :=
              mul_le_mul_of_nonneg_right hmn' (by linarith)
            have h2 : K.prob G (evolve G M n') * (1 - t) + t ^ 2 ≤
                K.prob G (evolve G M n') * (1 - (evolve G M n').prob (ball M r)) +
                  ((evolve G M n').prob (ball M r)) ^ 2 := by
              have hq_le : K.prob G (evolve G M n') ≤ (evolve G M n').prob (ball M r) := by
                unfold prob
                rw [← G.operations.expect_const ((evolve G M n').prob (ball M r))]
                apply G.operations.mono; intro b
                apply Law.mono; intro x
                split
                · next hx => simp [hball R r hrR x (he b x hx)]
                · split <;> simp
              have hdiff : 0 ≤ (evolve G M n').prob (ball M r) - t := sub_nonneg.mpr htn'
              nlinarith [mul_nonneg hdiff (show 0 ≤ (evolve G M n').prob (ball M r) + t -
                K.prob G (evolve G M n') by linarith)]
            nlinarith
          have hdl := K.double_le_erasing G (evolve G M n')
            (fun b x hx => hball R r hrR x (he b x hx))
            (fun b x hx => hball R (r + r + 1) (by omega) _ (ht b x hx))
          rw [evolve]
          linarith [mul_le_mul_of_nonneg_left hmono hp.le]
        have hgrow : (evolve G M (n' + 1)).prob (ball M (r + r + 1)) ≤
            (evolve G M (n' + 1)).prob (ball M (max r0 (r + r + 1))) := by
          apply Law.mono; intro x
          split
          · next hx => simp [hball (r + r + 1) (max r0 (r + r + 1)) (le_max_right _ _) x hx]
          · split <;> simp
        exact hl.trans (hstep.trans hgrow)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / step_inc)
  obtain ⟨r, _, hr⟩ := aux k
  exact (not_lt_of_ge ((hr 0).trans ((evolve G M 0).prob_bounds _).2))
    ((div_lt_iff₀ hinc).mp hk)

end Erasing

end Hstar.Diffusion.Quadratic
