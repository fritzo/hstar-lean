module

import Hstar.Diffusion.Quadratic.Mass
public import Hstar.Diffusion.Quadratic.Free

/-!
# Exact free-algebra entropy dynamics and mutual-information capacity

Proves that the universal entropy inequality `H_{n+1} ≤ C + 2p H_n` is an exact
equality on the free algebra, giving the closed-form three-phase growth
(bounded for `2p < 1`, linear `nC + H_0` at `2p = 1`, exponential for `2p > 1`).
Also proves the data-processing capacity bound `I(X; Y) ≤ H(X)` for every
finite observation channel, so any subcritical entropy certificate caps
learnable mutual information uniformly in time.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

section FreeEntropyExact

variable {A B : Type}

/-- On the free algebra, one step assigns exact mass `(1 - p) * ν(a)` to each generator. -/
theorem free_step_mass_gen (G : Grammar A B) (u : Law (Expr A B)) (a : A) :
    (step G (free A B) u).mass (.const a) = (1 - G.p) * G.generators.mass a := by
  classical
  unfold Law.mass
  rw [expect_step]
  have h0 : G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
      if (free A B).op b x y = Expr.const a then (1 : ℝ) else 0) = 0 := by
    have hz : ∀ b x y, (if (free A B).op b x y = Expr.const a then (1 : ℝ) else 0) = 0 := by
      intro b x y; simp [free]
    simp [hz]
  have h1 : G.generators.expect (fun a' =>
      if (free A B).gen a' = Expr.const a then (1 : ℝ) else 0) =
      G.generators.mass a := by
    unfold Law.mass; congr 1; funext a'; simp [free]
  simp only [h0, mul_zero, add_zero, h1]
  rfl

/-- On the free algebra, one step assigns exact mass `p * ρ(b) * u(x) * u(y)` to each node. -/
theorem free_step_mass_op (G : Grammar A B) (u : Law (Expr A B))
    (b : B) (x y : Expr A B) :
    (step G (free A B) u).mass (.node b x y) =
      G.p * (G.operations.mass b * (u.mass x * u.mass y)) :=
  (freeExterior A B).mass_op G u b x y (Or.inl trivial)

/-- Exact entropy recurrence on the free algebra: `H(step u) = C + 2p H(u)`. -/
theorem free_entropy_step_eq (G : Grammar A B) (u : Law (Expr A B))
    (hp : 0 < G.p) (hl : G.p < 1) :
    entropy (step G (free A B) u) = productionEntropy G + 2 * G.p * entropy u := by
  unfold entropy
  rw [expect_step]
  have ha := sub_pos.mpr hl
  have hgen : G.generators.expect (fun a => -Real.log ((step G (free A B) u).mass (.const a))) =
      -Real.log (1 - G.p) + entropy G.generators := by
    have heq_pt : ∀ a, 0 < G.generators.mass a →
        -Real.log ((step G (free A B) u).mass (.const a)) =
          -Real.log (1 - G.p) + -Real.log (G.generators.mass a) := by
      intro a hma
      rw [free_step_mass_gen, Real.log_mul ha.ne' hma.ne']
      ring
    have heq : G.generators.expect (fun a => -Real.log ((step G (free A B) u).mass (.const a))) =
        G.generators.expect (fun a => -Real.log (1 - G.p) + -Real.log (G.generators.mass a)) :=
      le_antisymm (Law.mono_pos _ fun a h => (heq_pt a h).le)
        (Law.mono_pos _ fun a h => (heq_pt a h).ge)
    rw [heq, Law.expect_add, Law.expect_const]
    rfl
  have hop : G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
      -Real.log ((step G (free A B) u).mass (.node b x y))) =
      (-Real.log G.p + entropy G.operations) + 2 * entropy u := by
    have heq_pt : ∀ b, 0 < G.operations.mass b → ∀ x, 0 < u.mass x → ∀ y, 0 < u.mass y →
        -Real.log ((step G (free A B) u).mass (.node b x y)) =
          (-Real.log G.p + -Real.log (G.operations.mass b)) +
          (-Real.log (u.mass x) + -Real.log (u.mass y)) := by
      intro b hb x hx y hy
      rw [free_step_mass_op,
        Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
        Real.log_mul hb.ne' (mul_pos hx hy).ne',
        Real.log_mul hx.ne' hy.ne']
      ring
    have heq : G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        -Real.log ((step G (free A B) u).mass (.node b x y))) =
        G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (-Real.log G.p + -Real.log (G.operations.mass b)) +
          (-Real.log (u.mass x) + -Real.log (u.mass y))) :=
      le_antisymm
        (Law.mono_pos _ fun b hb => Law.mono_pos _ fun x hx => Law.mono_pos _ fun y hy =>
          (heq_pt b hb x hx y hy).le)
        (Law.mono_pos _ fun b hb => Law.mono_pos _ fun x hx => Law.mono_pos _ fun y hy =>
          (heq_pt b hb x hx y hy).ge)
    rw [heq]
    simp only [Law.expect_add, Law.expect_const, entropy]
    ring
  change (1 - G.p) * G.generators.expect (fun a => -Real.log ((step G (free A B) u).mass (.const a))) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        -Real.log ((step G (free A B) u).mass (.node b x y))) =
      productionEntropy G + 2 * G.p * entropy u
  rw [hgen, hop]
  unfold productionEntropy
  ring

/-- Closed-form finite-time entropy on the free algebra. -/
theorem free_entropy_evolve_eq (G : Grammar A B) (hp : 0 < G.p) (hl : G.p < 1) (n : ℕ) :
    entropy (evolve G (free A B) n) =
      productionEntropy G * (∑ k ∈ Finset.range n, (2 * G.p) ^ k) +
      (2 * G.p) ^ n * entropy (reset G (free A B)) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve, free_entropy_step_eq G _ hp hl, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

/-- At criticality (`2 * G.p = 1`), free-algebra entropy grows linearly with exact slope `C`. -/
theorem free_entropy_critical_eq (G : Grammar A B) (hp : 2 * G.p = 1) (n : ℕ) :
    entropy (evolve G (free A B) n) =
      (n : ℝ) * productionEntropy G + entropy (reset G (free A B)) := by
  rw [free_entropy_evolve_eq G (by linarith) (by linarith) n, hp]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
  ring

/-- Below criticality (`2 * G.p < 1`), free-algebra entropy converges to `C / (1 - 2p)`. -/
theorem free_entropy_tendsto_of_lt (G : Grammar A B) (hp : 0 < G.p) (hl : 2 * G.p < 1) :
    Tendsto (fun n => entropy (evolve G (free A B) n)) atTop
      (𝓝 (productionEntropy G / (1 - 2 * G.p))) := by
  have h2p0 : 0 ≤ 2 * G.p := by linarith
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, (2 * G.p) ^ k) atTop
      (𝓝 ((1 - 2 * G.p)⁻¹)) :=
    (hasSum_geometric_of_lt_one h2p0 hl).tendsto_sum_nat
  have hpow : Tendsto (fun n => (2 * G.p) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h2p0 hl
  have hlim : Tendsto (fun n =>
      productionEntropy G * (∑ k ∈ Finset.range n, (2 * G.p) ^ k) +
      (2 * G.p) ^ n * entropy (reset G (free A B))) atTop
      (𝓝 (productionEntropy G * (1 - 2 * G.p)⁻¹ + 0 * entropy (reset G (free A B)))) :=
    (tendsto_const_nhds.mul hsum).add (hpow.mul tendsto_const_nhds)
  simp only [zero_mul, add_zero, ← div_eq_mul_inv] at hlim
  exact hlim.congr fun n => (free_entropy_evolve_eq G hp (by linarith) n).symm

end FreeEntropyExact

section MutualInformation

variable {X Y : Type} [Fintype Y]

/-- Marginal probability of observation `y` under prior `u` and channel `K`. -/
def marginal (u : Law X) (K : X → Y → ℝ) (y : Y) : ℝ :=
  u.expect (fun x => K x y)

/-- Conditional entropy `H(Y | X)` of channel `K` under prior `u`. -/
def condEntropy (u : Law X) (K : X → Y → ℝ) : ℝ :=
  u.expect (fun x => ∑ y : Y, K x y * -Real.log (K x y))

/-- Mutual information `I(X; Y) = H(Y) - H(Y | X)` for prior `u` and channel `K`. -/
def mutualInfo (u : Law X) (K : X → Y → ℝ) : ℝ :=
  (∑ y : Y, marginal u K y * -Real.log (marginal u K y)) - condEntropy u K

/-- Data-processing capacity bound: for every finite observation channel `K`,
the mutual information `I(X; Y)` is at most the prior Shannon entropy `H(X)`. -/
theorem mutualInfo_le_entropy (u : Law X) (K : X → Y → ℝ)
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y : Y, K x y = 1) :
    mutualInfo u K ≤ entropy u := by
  obtain ⟨S, hS⟩ := u.finite_sum
  have hmarg : ∀ y, marginal u K y = ∑ x ∈ S, u.mass x * K x y := fun y =>
    hS S (by rfl) (fun x => K x y)
  have hcond : condEntropy u K =
      ∑ x ∈ S, ∑ y : Y, u.mass x * K x y * -Real.log (K x y) := by
    unfold condEntropy
    rw [hS S (by rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hent : entropy u = ∑ x ∈ S, ∑ y : Y, u.mass x * K x y * -Real.log (u.mass x) := by
    unfold entropy
    rw [hS S (by rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      u.mass x * -Real.log (u.mass x)
        = (u.mass x * ∑ y : Y, K x y) * -Real.log (u.mass x) := by rw [hK1 x, mul_one]
      _ = ∑ y : Y, u.mass x * K x y * -Real.log (u.mass x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hHy : ∑ y : Y, marginal u K y * -Real.log (marginal u K y) =
      ∑ x ∈ S, ∑ y : Y, u.mass x * K x y * -Real.log (marginal u K y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hmarg y, Finset.sum_mul]
  unfold mutualInfo
  rw [hHy, hcond, hent, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hmx : u.mass x = 0
  · simp [hmx]
  · by_cases hKy : K x y = 0
    · simp [hKy]
    · have hmx_pos : 0 < u.mass x := lt_of_le_of_ne (u.mass_nonneg x) (Ne.symm hmx)
      have hKy_pos : 0 < K x y := lt_of_le_of_ne (hK0 x y) (Ne.symm hKy)
      have hjoint_pos : 0 < u.mass x * K x y := mul_pos hmx_pos hKy_pos
      have hjoint_le : u.mass x * K x y ≤ marginal u K y := by
        rw [hmarg y]
        exact Finset.single_le_sum (fun x' _ => mul_nonneg (u.mass_nonneg x') (hK0 x' y)) hx
      have hlog := Real.log_le_log hjoint_pos hjoint_le
      rw [Real.log_mul hmx_pos.ne' hKy_pos.ne'] at hlog
      have hstep : -Real.log (marginal u K y) - -Real.log (K x y) ≤ -Real.log (u.mass x) := by
        linarith
      have := mul_le_mul_of_nonneg_left hstep hjoint_pos.le
      linarith

/-- Any uniform entropy bound caps mutual information for every finite channel at every time. -/
theorem mutualInfo_evolve_le_of_boundedEntropy {A B : Type} {G : Grammar A B} {M : Algebra A B X}
    (hb : BoundedEntropy G M) :
    ∃ C : ℝ, ∀ (n : ℕ) (K : X → Y → ℝ),
      (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y : Y, K x y = 1) →
      mutualInfo (evolve G M n) K ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun n K hK0 hK1 => (mutualInfo_le_entropy _ K hK0 hK1).trans (hC n)⟩

/-- Quantitative capacity cap `max H_0 (C / (1 - 2p))` below equal binary and nullary weight. -/
theorem mutualInfo_evolve_le_of_lt {A B : Type} (G : Grammar A B) (M : Algebra A B X)
    (hp : 0 < G.p) (hl : 2 * G.p < 1) (n : ℕ) (K : X → Y → ℝ)
    (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y : Y, K x y = 1) :
    mutualInfo (evolve G M n) K ≤
      max (entropy (reset G M)) (productionEntropy G / (1 - 2 * G.p)) := by
  have hle : entropy (evolve G M n) ≤
      max (entropy (reset G M)) (productionEntropy G / (1 - 2 * G.p)) := by
    let C := max (entropy (reset G M)) (productionEntropy G / (1 - 2 * G.p))
    have hC : productionEntropy G ≤ C * (1 - 2 * G.p) :=
      (div_le_iff₀ (by linarith : 0 < 1 - 2 * G.p)).mp (le_max_right _ _)
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [evolve]
      exact (entropy_step_le G M _ hp (by linarith)).trans
        (by linarith [mul_le_mul_of_nonneg_left ih hp.le])
  exact (mutualInfo_le_entropy _ K hK0 hK1).trans hle

end MutualInformation

end Hstar.Diffusion.Quadratic
