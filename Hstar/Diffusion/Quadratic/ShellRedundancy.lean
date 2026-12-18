module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Hstar.Diffusion.Quadratic.Free
public import Hstar.Diffusion.Quadratic.Resolved
import Hstar.Diffusion.Quadratic.LimitEntropy

/-!
# Complexity-shell redundancy and free-algebra coding overhead

Decomposes the average excess code length on any finite complexity shell into
scale cost and conditional shape KL divergence, and evaluates the exact linear
rate `-log (4 * p * (1 - p))` on free binary grammars.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

section ShellDecomposition

variable {X : Type}

/-- Total mass assigned by `m` to a finite shell `S`. -/
def shellMass (m : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ S, m x

/-- Average negative log-probability (code length) on a finite shell `S`. -/
def shellAvgCodeLen (m : X → ℝ) (S : Finset X) : ℝ :=
  (∑ x ∈ S, -Real.log (m x)) / (S.card : ℝ)

/-- Conditional KL divergence from the uniform law on `S` to `m (· | S)`. -/
def shellShapeKL (m : X → ℝ) (S : Finset X) : ℝ :=
  (∑ x ∈ S, Real.log ((1 / (S.card : ℝ)) / (m x / shellMass m S))) / (S.card : ℝ)

theorem shellMass_pos {m : X → ℝ} {S : Finset X} (hS : S.Nonempty)
    (hm : ∀ x ∈ S, 0 < m x) : 0 < shellMass m S :=
  Finset.sum_pos hm hS

/-- Exact P1 shell redundancy decomposition:
average excess code length over `log |S|` equals scale cost plus shape KL. -/
theorem shell_redundancy_eq {m : X → ℝ} {S : Finset X} (hS : S.Nonempty)
    (hm : ∀ x ∈ S, 0 < m x) :
    shellAvgCodeLen m S - Real.log (S.card : ℝ) =
      -Real.log (shellMass m S) + shellShapeKL m S := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hM_pos : 0 < shellMass m S := shellMass_pos hS hm
  unfold shellAvgCodeLen shellShapeKL
  have hsum :
      ∑ x ∈ S, Real.log ((1 / (S.card : ℝ)) / (m x / shellMass m S)) =
        ∑ x ∈ S, (-Real.log (m x) - Real.log (S.card : ℝ) + Real.log (shellMass m S)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmx := hm x hx
    have h1 : (1 / (S.card : ℝ)) / (m x / shellMass m S) =
        shellMass m S / ((S.card : ℝ) * m x) := by
      field_simp [hcard_pos.ne', hmx.ne', hM_pos.ne']
    rw [h1, Real.log_div hM_pos.ne' (mul_pos hcard_pos hmx).ne',
      Real.log_mul hcard_pos.ne' hmx.ne']
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hcard_pos.ne']
  ring

/-- The conditional shape KL divergence on any finite shell is nonnegative. -/
theorem shellShapeKL_nonneg {m : X → ℝ} {S : Finset X} (hS : S.Nonempty)
    (hm : ∀ x ∈ S, 0 < m x) : 0 ≤ shellShapeKL m S := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hM_pos : 0 < shellMass m S := shellMass_pos hS hm
  unfold shellShapeKL
  apply div_nonneg _ hcard_pos.le
  have hterm : ∀ x ∈ S,
      1 - (S.card : ℝ) * (m x / shellMass m S) ≤
        Real.log ((1 / (S.card : ℝ)) / (m x / shellMass m S)) := by
    intro x hx
    have hmx := hm x hx
    have hq_pos : 0 < (S.card : ℝ) * (m x / shellMass m S) := by positivity
    have hinv : ((1 / (S.card : ℝ)) / (m x / shellMass m S)) =
        ((S.card : ℝ) * (m x / shellMass m S))⁻¹ := by
      field_simp [hcard_pos.ne', hmx.ne', hM_pos.ne']
    rw [hinv, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  calc
    (0 : ℝ) = (S.card : ℝ) - (S.card : ℝ) * (shellMass m S / shellMass m S) := by
      rw [div_self hM_pos.ne', mul_one, sub_self]
    _ = ∑ x ∈ S, (1 - (S.card : ℝ) * (m x / shellMass m S)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rfl
    _ ≤ ∑ x ∈ S, Real.log ((1 / (S.card : ℝ)) / (m x / shellMass m S)) :=
      Finset.sum_le_sum hterm

/-- Shell redundancy is always at least the scale cost `-log m(S)`. -/
theorem shell_redundancy_ge_scaleCost {m : X → ℝ} {S : Finset X} (hS : S.Nonempty)
    (hm : ∀ x ∈ S, 0 < m x) :
    -Real.log (shellMass m S) ≤ shellAvgCodeLen m S - Real.log (S.card : ℝ) := by
  rw [shell_redundancy_eq hS hm]
  linarith [shellShapeKL_nonneg hS hm]

/-- When `m` is constant on `S`, the shape KL vanishes identically. -/
theorem shellShapeKL_eq_zero_of_const {m : X → ℝ} {S : Finset X} (hS : S.Nonempty)
    {c : ℝ} (hc : 0 < c) (hconst : ∀ x ∈ S, m x = c) :
    shellShapeKL m S = 0 := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hM : shellMass m S = (S.card : ℝ) * c := by
    unfold shellMass
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  unfold shellShapeKL
  have hzero : ∑ x ∈ S, Real.log ((1 / (S.card : ℝ)) / (m x / shellMass m S)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hconst x hx, hM]
    have h1 : (1 / (S.card : ℝ)) / (c / ((S.card : ℝ) * c)) = 1 := by
      field_simp [hcard_pos.ne', hc.ne']
    rw [h1, Real.log_one]
  rw [hzero, zero_div]

end ShellDecomposition

section FreeAlgebra

variable {A B : Type}

/-- Exact product of PCFG production weights on a raw syntax tree. -/
def freeWeight (G : Grammar A B) : Expr A B → ℝ
  | .const a => (1 - G.p) * G.generators.mass a
  | .node b t u => G.p * G.operations.mass b * freeWeight G t * freeWeight G u

/-- Product of leaf and internal label probabilities, independent of `G.p`. -/
def labelWeight (G : Grammar A B) : Expr A B → ℝ
  | .const a => G.generators.mass a
  | .node b t u => G.operations.mass b * labelWeight G t * labelWeight G u

theorem freeWeight_eq_pow_mul_labelWeight (G : Grammar A B) (t : Expr A B) :
    freeWeight G t = G.p ^ (t.leaves - 1) * (1 - G.p) ^ t.leaves * labelWeight G t := by
  induction t with
  | const a =>
    simp [freeWeight, labelWeight, Expr.leaves]
  | node b t u iht ihu =>
    have ht : 1 ≤ t.leaves := (t.builds (free A B)).pos _
    have hu : 1 ≤ u.leaves := (u.builds (free A B)).pos _
    have hexp : t.leaves + u.leaves - 1 = (t.leaves - 1) + (u.leaves - 1) + 1 := by omega
    simp only [freeWeight, labelWeight, Expr.leaves, iht, ihu, hexp, pow_add, pow_one]
    ring

theorem labelWeight_pos {G : Grammar A B} (h : Positive G) (t : Expr A B) :
    0 < labelWeight G t := by
  induction t with
  | const a => exact h.gen a
  | node b _ _ iht ihu => exact mul_pos (mul_pos (h.op b) iht) ihu

theorem freeWeight_pos {G : Grammar A B} (h : Positive G) (t : Expr A B) :
    0 < freeWeight G t := by
  rw [freeWeight_eq_pow_mul_labelWeight]
  exact mul_pos (mul_pos (pow_pos h.binary _) (pow_pos (sub_pos.mpr h.nullary) _))
    (labelWeight_pos h t)

/-- On the free algebra, the limiting atom mass equals `freeWeight` for all `2 * G.p ≤ 1`. -/
theorem lowerMass_free_eq_freeWeight (G : Grammar A B) (hp : 2 * G.p ≤ 1) (t : Expr A B) :
    lowerMass G (free A B) t = freeWeight G t := by
  classical
  have hl := atomLimit_of_le G (free A B) hp
  induction t with
  | const a =>
    have hstep : ∀ n, (evolve G (free A B) (n + 1)).mass (.const a) =
        (1 - G.p) * G.generators.mass a := by
      intro n
      rw [evolve]
      unfold Law.mass
      rw [expect_step]
      have h0 : G.operations.expect (fun b => (evolve G (free A B) n).expect fun x =>
          (evolve G (free A B) n).expect fun y =>
            if (free A B).op b x y = Expr.const a then (1 : ℝ) else 0) = 0 := by
        have hzero : ∀ b x y, (if (free A B).op b x y = Expr.const a then (1 : ℝ) else 0) = 0 := by
          intro b x y; simp [free]
        simp [hzero]
      have h1 : G.generators.expect (fun a' =>
          if (free A B).gen a' = Expr.const a then (1 : ℝ) else 0) =
          G.generators.mass a := by
        unfold Law.mass
        congr 1; funext a'
        simp [free]
      simp only [h0, mul_zero, add_zero, h1]
      rfl
    have ht := (tendsto_add_atTop_iff_nat 1).mpr (hl (.const a))
    simp only [hstep] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  | node b t u iht ihu =>
    have h := (freeExterior A B).limit_op G hl b t u (Or.inl trivial)
    change lowerMass G (free A B) (.node b t u) =
      G.p * (G.operations.mass b * (lowerMass G (free A B) t * lowerMass G (free A B) u)) at h
    rw [h, iht, ihu, freeWeight]
    ring

/-- Exact log-ratio comparing the critical grammar (`p = 1/2`) to any grammar with
binary probability `p ∈ (0, 1)` and the same label distributions. -/
theorem freeWeight_log_ratio (G_crit G : Grammar A B)
    (hcrit : G_crit.p = 1 / 2)
    (hgen : G_crit.generators = G.generators)
    (hop : G_crit.operations = G.operations)
    (hpos : Positive G) (t : Expr A B) :
    Real.log (freeWeight G_crit t / freeWeight G t) =
      (t.leaves : ℝ) * (-Real.log (4 * G.p * (1 - G.p))) + Real.log (2 * G.p) := by
  have hl_eq : labelWeight G_crit t = labelWeight G t := by
    induction t with
    | const a => simp [labelWeight, hgen]
    | node b _ _ iht ihu => simp [labelWeight, hop, iht, ihu]
  have hlw_pos := labelWeight_pos hpos t
  have hp_pos : 0 < G.p := hpos.binary
  have h1p_pos : 0 < 1 - G.p := sub_pos.mpr hpos.nullary
  have h4p_pos : 0 < 4 * G.p * (1 - G.p) := by positivity
  have ht_pos : 1 ≤ t.leaves := (t.builds (free A B)).pos _
  have hratio : freeWeight G_crit t / freeWeight G t =
      (2 * G.p) / (4 * G.p * (1 - G.p)) ^ t.leaves := by
    rw [freeWeight_eq_pow_mul_labelWeight, freeWeight_eq_pow_mul_labelWeight, hl_eq, hcrit]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1]
    have hpow : G.p ^ t.leaves = G.p * G.p ^ (t.leaves - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ, mul_comm]
    have hpow2 : (1 / 2 : ℝ) ^ (t.leaves - 1) * (1 / 2 : ℝ) ^ t.leaves =
        2 * (1 / 4 : ℝ) ^ t.leaves := by
      have h2 : (1 / 2 : ℝ) ^ t.leaves = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (t.leaves - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ, mul_comm]
      have h4 : (1 / 4 : ℝ) ^ t.leaves = (1 / 2 : ℝ) ^ t.leaves * (1 / 2 : ℝ) ^ t.leaves := by
        rw [← mul_pow]; norm_num
      rw [h4, h2]; ring
    rw [hpow2, mul_pow, mul_pow, hpow]
    have h4n : (1 / 4 : ℝ) ^ t.leaves * (4 : ℝ) ^ t.leaves = 1 := by
      rw [← mul_pow]; norm_num
    rw [div_eq_div_iff (mul_pos (mul_pos (pow_pos hp_pos _) (pow_pos h1p_pos _)) hlw_pos).ne'
      (mul_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 4) _) (mul_pos hp_pos (pow_pos hp_pos _)))
        (pow_pos h1p_pos _)).ne']
    calc
      2 * (1 / 4 : ℝ) ^ t.leaves * labelWeight G t *
          ((4 : ℝ) ^ t.leaves * (G.p * G.p ^ (t.leaves - 1)) * (1 - G.p) ^ t.leaves)
        = 2 * G.p * (G.p ^ (t.leaves - 1) * (1 - G.p) ^ t.leaves * labelWeight G t) *
          ((1 / 4 : ℝ) ^ t.leaves * (4 : ℝ) ^ t.leaves) := by ring
      _ = 2 * G.p * (G.p ^ (t.leaves - 1) * (1 - G.p) ^ t.leaves * labelWeight G t) := by
          rw [h4n, mul_one]
  rw [hratio, Real.log_div (by positivity) (pow_pos h4p_pos _).ne', Real.log_pow]
  ring

/-- Excess linear rate `-log (4 * p * (1 - p))` at margin `ε = 1 - 2 * p` is at least `ε ^ 2`. -/
theorem neg_log_four_mul_p_ge_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - 2 * p) ^ 2 ≤ -Real.log (4 * p * (1 - p)) := by
  have h4p : 0 < 4 * p * (1 - p) := by positivity
  have hlog := Real.log_le_sub_one_of_pos h4p
  have hid : 1 - 4 * p * (1 - p) = (1 - 2 * p) ^ 2 := by ring
  linarith

/-- Chi–Geman MLE length-generalization tradeoff:
for a corpus of mean leaf count `L ≥ 2`, the MLE binary weight `p_hat = (L - 1) / (2L - 1)`
beats criticality by at most `1 / (2L - 1)` nats on a size-`L` training tree, while
losing at least `n / (2L - 1)^2 + log ((2L - 2) / (2L - 1))` nats on a size-`n` test tree. -/
theorem chiGeman_length_generalization {L : ℕ} (hL : 2 ≤ L) :
    let p_hat : ℝ := ((L : ℝ) - 1) / (2 * (L : ℝ) - 1)
    (0 < p_hat ∧ p_hat < 1 / 2) ∧
    (L : ℝ) * (-Real.log (4 * p_hat * (1 - p_hat))) + Real.log (2 * p_hat) ≥
      -(1 / (2 * (L : ℝ) - 1)) ∧
    ∀ n : ℕ,
      (n : ℝ) / (2 * (L : ℝ) - 1) ^ 2 + Real.log ((2 * (L : ℝ) - 2) / (2 * (L : ℝ) - 1)) ≤
        (n : ℝ) * (-Real.log (4 * p_hat * (1 - p_hat))) + Real.log (2 * p_hat) := by
  intro p_hat
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hden : 0 < 2 * (L : ℝ) - 1 := by linarith
  have hp0 : 0 < p_hat := div_pos (by linarith) hden
  have hp_half : p_hat < 1 / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hp1 : p_hat < 1 := hp_half.trans (by norm_num)
  have h1m2p : 1 - 2 * p_hat = 1 / (2 * (L : ℝ) - 1) := by
    dsimp [p_hat]
    rw [sub_eq_iff_eq_add]
    field_simp [hden.ne']
    ring
  have h2p : 2 * p_hat = (2 * (L : ℝ) - 2) / (2 * (L : ℝ) - 1) := by
    dsimp [p_hat]; ring
  refine ⟨⟨hp0, hp_half⟩, ?_, ?_⟩
  · have h1p : 1 - p_hat = (L : ℝ) / (2 * (L : ℝ) - 1) := by
      have : 1 - p_hat = (1 - 2 * p_hat) + p_hat := by ring
      rw [this, h1m2p]
      dsimp [p_hat]
      rw [← add_div]
      ring
    have h2p_pos : 0 < 2 * p_hat := by linarith
    have h21p_pos : 0 < 2 * (1 - p_hat) := by linarith
    have hlog1 : Real.log (2 * p_hat) ≤ 2 * p_hat - 1 :=
      Real.log_le_sub_one_of_pos h2p_pos
    have hlog2 : Real.log (2 * (1 - p_hat)) ≤ 2 * (1 - p_hat) - 1 :=
      Real.log_le_sub_one_of_pos h21p_pos
    have hsplit : (L : ℝ) * (-Real.log (4 * p_hat * (1 - p_hat))) + Real.log (2 * p_hat) =
        -((L : ℝ) - 1) * Real.log (2 * p_hat) - (L : ℝ) * Real.log (2 * (1 - p_hat)) := by
      have h4 : 4 * p_hat * (1 - p_hat) = (2 * p_hat) * (2 * (1 - p_hat)) := by ring
      rw [h4, Real.log_mul h2p_pos.ne' h21p_pos.ne']
      ring
    rw [hsplit]
    have hbound1 : ((L : ℝ) - 1) * Real.log (2 * p_hat) ≤ ((L : ℝ) - 1) * (2 * p_hat - 1) :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    have hbound2 : (L : ℝ) * Real.log (2 * (1 - p_hat)) ≤ (L : ℝ) * (2 * (1 - p_hat) - 1) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have halg : ((L : ℝ) - 1) * (2 * p_hat - 1) + (L : ℝ) * (2 * (1 - p_hat) - 1) =
        1 / (2 * (L : ℝ) - 1) := by
      have hsub1 : 2 * p_hat - 1 = -(1 / (2 * (L : ℝ) - 1)) := by linarith
      have hsub2 : 2 * (1 - p_hat) - 1 = 1 / (2 * (L : ℝ) - 1) := by linarith
      rw [hsub1, hsub2]
      ring
    linarith
  · intro n
    have hsq := neg_log_four_mul_p_ge_sq hp0 hp1
    rw [h1m2p, one_div, inv_pow] at hsq
    rw [h2p, div_eq_mul_inv]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [mul_le_mul_of_nonneg_left hsq hn]

end FreeAlgebra

section CatalanShell

private theorem catalan_pos' (n : ℕ) : 0 < catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [catalan_zero]
    | succ k =>
      rw [catalan_succ']
      exact Finset.sum_pos (fun ⟨i, j⟩ hij =>
        Nat.mul_pos (ih i (by have := Finset.mem_antidiagonal.mp hij; omega))
          (ih j (by have := Finset.mem_antidiagonal.mp hij; omega)))
        ⟨(0, k), Finset.mem_antidiagonal.mpr (zero_add k)⟩

open Classical in
/-- All binary trees on `Unit` generators and `Unit` binary op with exactly `n + 1` leaves. -/
def unitShell : ℕ → Finset (Expr Unit Unit)
  | 0 => {.const ()}
  | n + 1 =>
    (Finset.antidiagonal n).attach.biUnion fun ⟨⟨i, j⟩, hij⟩ =>
      have : i < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
      have : j < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
      (unitShell i ×ˢ unitShell j).image fun ⟨t, u⟩ => .node () t u

private theorem unitShell_zero : unitShell 0 = {.const ()} := by
  rw [unitShell]

open Classical in
private theorem unitShell_succ (n : ℕ) :
    unitShell (n + 1) =
      (Finset.antidiagonal n).biUnion fun ⟨i, j⟩ =>
        (unitShell i ×ˢ unitShell j).image fun ⟨t, u⟩ => .node () t u := by
  conv_lhs => rw [unitShell]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_antidiagonal, exists_prop]

theorem mem_unitShell_iff (n : ℕ) (t : Expr Unit Unit) :
    t ∈ unitShell n ↔ t.leaves = n + 1 := by
  classical
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      rw [unitShell_zero]
      cases t with
      | const u => cases u; simp [Expr.leaves]
      | node b t₁ t₂ =>
        have h1 : 1 ≤ t₁.leaves := (t₁.builds (free Unit Unit)).pos _
        have h2 : 1 ≤ t₂.leaves := (t₂.builds (free Unit Unit)).pos _
        simp only [Finset.mem_singleton, reduceCtorEq, Expr.leaves, false_iff]
        omega
    | succ k =>
      rw [unitShell_succ]
      cases t with
      | const u =>
        simp [Expr.leaves]
      | node b t₁ t₂ =>
        cases b
        simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
          Finset.mem_product, Prod.exists, Expr.leaves, Expr.node.injEq, true_and]
        constructor
        · rintro ⟨i, j, hij, a, b, ⟨ha, hb⟩, rfl, rfl⟩
          rw [(ih i (by omega) a).mp ha, (ih j (by omega) b).mp hb]
          omega
        · intro h
          have h1 : 1 ≤ t₁.leaves := (t₁.builds (free Unit Unit)).pos _
          have h2 : 1 ≤ t₂.leaves := (t₂.builds (free Unit Unit)).pos _
          refine ⟨t₁.leaves - 1, t₂.leaves - 1, by omega, t₁, t₂,
            ⟨(ih _ (by omega) t₁).mpr (by omega), (ih _ (by omega) t₂).mpr (by omega)⟩, rfl, rfl⟩

theorem unitShell_card (n : ℕ) : (unitShell n).card = catalan n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [unitShell_zero, catalan_zero]
    | succ k =>
      rw [unitShell_succ, Finset.card_biUnion]
      · rw [catalan_succ']
        refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
        have hmem := Finset.mem_antidiagonal.mp hij
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, ih i (by omega), ih j (by omega)]
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
          simp only [Expr.node.injEq, true_and] at heq
          exact Prod.ext heq.1 heq.2
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hx1 hx2
        obtain ⟨a₁, b₁, ⟨ha1, hb1⟩, rfl⟩ := hx1
        obtain ⟨a₂, b₂, ⟨ha2, hb2⟩, heq⟩ := hx2
        simp only [Expr.node.injEq, true_and] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hi : i₁ = i₂ := by
          have := (mem_unitShell_iff i₁ a₂).mp ha1
          have := (mem_unitShell_iff i₂ a₂).mp ha2
          omega
        have hj : j₁ = j₂ := by
          have := (mem_unitShell_iff j₁ b₂).mp hb1
          have := (mem_unitShell_iff j₂ b₂).mp hb2
          omega
        exact hne (Prod.ext hi hj)

theorem unitShell_nonempty (n : ℕ) : (unitShell n).Nonempty := by
  rw [← Finset.card_pos, unitShell_card]
  exact catalan_pos' n

private theorem unit_law_mass (u : Law Unit) : u.mass () = 1 := by
  obtain ⟨s, hs⟩ := u.total
  simpa using hs Finset.univ (fun x _ => Finset.mem_univ x)

/-- Exact Catalan shell mass on the free magma with one nullary and one binary symbol. -/
theorem free_unit_shellMass (G : Grammar Unit Unit) (n : ℕ) :
    shellMass (freeWeight G) (unitShell n) =
      (catalan n : ℝ) * G.p ^ n * (1 - G.p) ^ (n + 1) := by
  have hgen := unit_law_mass G.generators
  have hop := unit_law_mass G.operations
  have hlw : ∀ t : Expr Unit Unit, labelWeight G t = 1 := by
    intro t
    induction t with
    | const u => cases u; simpa [labelWeight] using hgen
    | node b _ _ iht ihu => cases b; simp [labelWeight, hop, iht, ihu]
  unfold shellMass
  have hconst : ∀ t ∈ unitShell n, freeWeight G t = G.p ^ n * (1 - G.p) ^ (n + 1) := by
    intro t ht
    rw [freeWeight_eq_pow_mul_labelWeight, hlw t, mul_one, (mem_unitShell_iff n t).mp ht]
    simp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, unitShell_card]
  ring

/-- Exact shell redundancy on the free magma: shape KL is zero, and the scale cost has
linear coefficient `-log (4 * p * (1 - p))`, which vanishes iff `p = 1/2`. -/
theorem free_unit_shell_redundancy (G : Grammar Unit Unit) (hp0 : 0 < G.p) (hp1 : G.p < 1)
    (n : ℕ) :
    shellAvgCodeLen (freeWeight G) (unitShell n) - Real.log ((unitShell n).card : ℝ) =
      -Real.log ((catalan n : ℝ) / (4 : ℝ) ^ n) - Real.log (1 - G.p) +
        (n : ℝ) * (-Real.log (4 * G.p * (1 - G.p))) := by
  have hgen := unit_law_mass G.generators
  have hop := unit_law_mass G.operations
  have hpos : Positive G := ⟨hp0, hp1, fun () => by linarith, fun () => by linarith⟩
  have hconst : ∀ t ∈ unitShell n, freeWeight G t = G.p ^ n * (1 - G.p) ^ (n + 1) := by
    intro t ht
    have hlw : labelWeight G t = 1 := by
      clear ht
      induction t with
      | const u => cases u; simpa [labelWeight] using hgen
      | node b _ _ iht ihu => cases b; simp [labelWeight, hop, iht, ihu]
    rw [freeWeight_eq_pow_mul_labelWeight, hlw, mul_one, (mem_unitShell_iff n t).mp ht]
    simp
  have hc_pos : 0 < G.p ^ n * (1 - G.p) ^ (n + 1) :=
    mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  rw [shell_redundancy_eq (unitShell_nonempty n) (fun t _ => freeWeight_pos hpos t),
    shellShapeKL_eq_zero_of_const (unitShell_nonempty n) hc_pos hconst, add_zero,
    free_unit_shellMass]
  have hcat_pos : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos' n)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  have h4p_pos : 0 < 4 * G.p * (1 - G.p) := by positivity
  have h1p_pos : 0 < 1 - G.p := sub_pos.mpr hp1
  have hfactor : (catalan n : ℝ) * G.p ^ n * (1 - G.p) ^ (n + 1) =
      ((catalan n : ℝ) / (4 : ℝ) ^ n) * (1 - G.p) * (4 * G.p * (1 - G.p)) ^ n := by
    rw [mul_pow, mul_pow, pow_succ]
    field_simp [h4_pos.ne']
  rw [hfactor, Real.log_mul (mul_pos (div_pos hcat_pos h4_pos) h1p_pos).ne'
      (pow_pos h4p_pos n).ne',
    Real.log_mul (div_pos hcat_pos h4_pos).ne' h1p_pos.ne', Real.log_pow]
  ring

end CatalanShell

end Hstar.Diffusion.Quadratic
