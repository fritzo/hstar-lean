module

public import Hstar.Diffusion.Quadratic.Threshold
import Hstar.Diffusion.Quadratic.Mass

/-!
# Confinement through the critical point and escape above it
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

variable (G : Grammar A B) (M : Algebra A B X)

namespace Law

theorem prob_bounds (u : Law X) (s : Set X) : 0 ≤ u.prob s ∧ u.prob s ≤ 1 := by
  unfold prob
  constructor
  · rw [← u.expect_const 0]
    exact u.mono fun _ => by split <;> simp
  · rw [← u.expect_const 1]
    exact u.mono fun _ => by split <;> simp

open Classical in
theorem both (u : Law X) (s : Set X) :
    u.expect (fun x => u.expect fun y => if x ∈ s ∧ y ∈ s then 1 else 0) = (u.prob s)^2 := by
  have he : ∀ x, u.expect (fun y => if x ∈ s ∧ y ∈ s then 1 else 0) =
      (if x ∈ s then 1 else 0) * u.prob s := by
    intro x
    by_cases h : x ∈ s <;> simp [h, prob]
  simp only [he, sq]
  obtain ⟨t, ht⟩ := u.finite_sum
  unfold prob
  rw [ht t (by rfl) (fun x => (if x ∈ s then 1 else 0) * _), ht t (by rfl)]
  simp only [Finset.sum_mul, mul_assoc]

end Law

private theorem reset_inside (r : ℕ) :
    (reset G M).prob (ball M (r + 1)) = 1 := by
  have h : ∀ a, M.gen a ∈ ball M (r + 1) := fun a => ⟨1, by omega, .gen a⟩
  simp [Law.prob, reset, Law.expect_map, h]

private theorem double_le (u : Law X) (r : ℕ) :
    1 - G.p + G.p * (u.prob (ball M r))^2 ≤ (step G M u).prob (ball M (r + r + 1)) := by
  classical
  unfold Law.prob
  rw [expect_step]
  have he := reset_inside G M (r + r)
  unfold Law.prob reset at he
  rw [Law.expect_map] at he
  rw [he, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  change (u.prob (ball M r))^2 ≤ _
  rw [← u.both, ← G.operations.expect_const (u.expect _)]
  apply Law.mono
  intro b
  apply Law.mono
  intro x
  apply Law.mono
  intro y
  split
  · next h =>
      obtain ⟨⟨i, hi, hx⟩, j, hj, hy⟩ := h
      have hm : M.op b x y ∈ ball M (r + r + 1) := ⟨i + j, by omega, .op b hx hy⟩
      simp [hm]
  · split <;> simp

theorem tight_of_le (hp : 2 * G.p ≤ 1) : Tight G M := by
  intro ε he
  by_contra! h
  have aux : ∀ k : ℕ, ∃ r : ℕ, ∀ n, k * (ε^2 / 2) ≤ (evolve G M n).prob (ball M r) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun n => by simpa using ((evolve G M n).prob_bounds (ball M 0)).1⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨j, hj⟩ := h r
      let t := (k : ℝ) * (ε^2 / 2)
      have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (by positivity)
      have ht' : t < 1 - ε := lt_of_le_of_lt (hr j) hj
      have h1 : t^2 ≤ 1 := by nlinarith
      have hl : t + ε^2 / 2 ≤ 1 - G.p + G.p * t^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h1),
          mul_nonneg (show 0 ≤ 1 - t - ε by linarith) (show 0 ≤ 1 - t + ε by linarith)]
      refine ⟨r + r + 1, fun n => ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      apply hl.trans
      cases n with
      | zero =>
        rw [evolve, reset_inside]
        linarith [mul_le_mul_of_nonneg_left h1 G.valid.1]
      | succ n =>
        rw [evolve]
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (hr n) 2)
          G.valid.1)).trans (double_le G M _ r)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε^2 / 2))
  obtain ⟨r, hr⟩ := aux k
  exact (not_lt_of_ge ((hr 0).trans ((evolve G M 0).prob_bounds _).2))
    ((div_lt_iff₀ (by positivity : 0 < ε^2 / 2)).mp hk)

variable {M}

private theorem children (E : Exterior M) {r : ℕ}
    (ho : ∀ x, x ∉ ball M r → E.outside x) (b : B) (x y : X)
    (h : M.op b x y ∈ ball M (r + 1)) : x ∈ ball M r ∧ y ∈ ball M r := by
  by_contra hn
  have he : E.outside x ∨ E.outside y := by
    by_cases hx : x ∈ ball M r
    · exact Or.inr (ho y fun hy => hn ⟨hx, hy⟩)
    exact Or.inl (ho x hx)
  obtain ⟨n, hn', hbuild⟩ := h
  generalize hz : M.op b x y = z at hbuild
  cases hbuild with
  | gen a => exact E.disjoint b x y he a hz.symm
  | @op c z w i j hi hj =>
    obtain ⟨_, rfl, rfl⟩ := E.decode b x y he c z w hz.symm
    have := hi.pos M
    have := hj.pos M
    exact hn ⟨⟨i, by omega, hi⟩, ⟨j, by omega, hj⟩⟩

private theorem step_upper (E : Exterior M) (u : Law X) {r : ℕ}
    (ho : ∀ x, x ∉ ball M r → E.outside x) :
    (step G M u).prob (ball M (r + 1)) ≤ 1 - G.p + G.p * (u.prob (ball M r))^2 := by
  classical
  unfold Law.prob
  rw [expect_step]
  have he := reset_inside G M r
  unfold Law.prob reset at he
  rw [Law.expect_map] at he
  rw [he, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  change _ ≤ (u.prob (ball M r))^2
  rw [← u.both, ← G.operations.expect_const (u.expect (fun x => u.expect fun y =>
    if x ∈ ball M r ∧ y ∈ ball M r then 1 else 0))]
  apply Law.mono
  intro b
  apply Law.mono
  intro x
  apply Law.mono
  intro y
  split
  · next h => simp [children E ho b x y h]
  · split <;> simp

theorem Exterior.not_tight (E : Exterior M) (h : Positive G) (hp : 1 < 2 * G.p)
    {R : ℕ} (ho : ∀ x, x ∉ ball M R → E.outside x)
    {a : X} {k : ℕ} (ha : a ∉ ball M R) (hk : Builds M a k) : ¬ Tight G M := by
  obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
  let d := min c (2 * G.p - 1)
  have hd : 0 < d := lt_min hc (by linarith)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by linarith [G.valid.2])
  have hball : ∀ r s : ℕ, r ≤ s → ∀ x, x ∈ ball M r → x ∈ ball M s := by
    rintro r s hrs x ⟨i, hi, hx⟩
    exact ⟨i, hi.trans hrs, hx⟩
  have bound : ∀ n : ℕ, (evolve G M (k + n)).prob (ball M (R + n)) ≤ 1 - d := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.add_zero]
      have hu : (evolve G M k).prob (ball M R) + (evolve G M k).mass a ≤ 1 := by
        unfold Law.prob Law.mass
        rw [← Law.expect_add, ← (evolve G M k).expect_const 1]
        apply Law.mono
        intro x
        by_cases hx : x = a
        · simp [hx, ha]
        · simp only [hx, ↓reduceIte, add_zero]
          split <;> simp
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ((min_le_left _ _).trans
        (hm k le_rfl))).trans hu)
    | succ n ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, evolve]
      apply (step_upper G E _ (fun x hx => ho x fun hx' =>
        hx (hball R (R + n) (by omega) x hx'))).trans
      have hs := pow_le_pow_left₀ ((evolve G M (k+n)).prob_bounds _).1 ih 2
      have hd2 : G.p * d ≤ 2 * G.p - 1 :=
        (mul_le_of_le_one_left hd.le G.valid.2).trans (min_le_right _ _)
      linarith [mul_le_mul_of_nonneg_left hs h.binary.le,
        mul_le_mul_of_nonneg_left hd2 hd.le]
  intro ht
  obtain ⟨r, hr⟩ := ht (d / 2) (by linarith)
  have hle : (evolve G M (k+r)).prob (ball M r) ≤
      (evolve G M (k+r)).prob (ball M (R+r)) := by
    apply Law.mono
    intro x
    split
    · next hx => simp [hball r (R+r) (by omega) x hx]
    · split <;> simp
  linarith [hr (k+r), bound r]

end Hstar.Diffusion.Quadratic
