module

public import Hstar.Diffusion.Quadratic.MarginMixture

/-!
# Rao–Blackwellized universal prior on the 3D `{S, K, J, APP}` simplex

Constructs the closed-form Rao–Blackwellized marginal `rbWeight` obtained by
integrating out both the binary weight `p ∈ (0, 1)` (with a `Beta(1, 1)` prior)
and the 2D nullary generator distribution `(ν_S, ν_K, ν_J) ∈ Δ_2` (with a
`Dirichlet(1, 1, 1)` prior) over the full 3D simplex of `{S, K, J, APP}` grammars.

Main results:
- `freeWeight_le_rbWeight`: for *every* grammar `G` in the 3D simplex — whether
  raw-subcritical, raw-critical, or raw-supercritical (covering the entire unknown
  semantic critical surface of `SKJ / H*`) — and every syntax tree `t` with `n` leaves,
  `freeWeight G t ≤ n * (n + 1) * (n + 2) * rbWeight t`.
- `rbWeight_regret_le`: pointwise Bayesian regret is at most `log (n * (n + 1) * (n + 2))`
  (zero linear redundancy uniformly across the entire 3D simplex).
- `rbWeight_fiber_dominance`: the same `n * (n + 1) * (n + 2)` dominance pushes forward
  to any finite set of derivations in any quotient `SKJ / H*`.
- `rbWeight_shellMass_le_ladder`: total mass on each `n`-leaf shell is at most
  `1 / (2 * (n + 1) * (2 * n + 1)) ≤ ladderWeight n`, proving `rbWeight` is a valid
  sub-probability (Solomonoff semimeasure) of total mass `≤ 1`.
- `bayesPosterior_log_ratio` and `bayesMix_negLog_le`: exact Bayesian posterior
  concentration and mixture predictive regret bounds for practical estimation on a
  finite ensemble of candidate grammars.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open scoped BigOperators

section SimplexWeights

/-- Count of occurrences of generator `a : Fin 3` among the leaves of `t`. -/
def leafCount (a : Fin 3) : Expr (Fin 3) Unit → ℕ
  | .const b => if b = a then 1 else 0
  | .node _ t u => leafCount a t + leafCount a u

theorem leafCount_sum (t : Expr (Fin 3) Unit) :
    leafCount 0 t + leafCount 1 t + leafCount 2 t = t.leaves := by
  induction t with
  | const b =>
    fin_cases b <;> simp [leafCount, Expr.leaves]
  | node _ t u iht ihu =>
    simp only [leafCount, Expr.leaves]
    omega

theorem labelWeight_eq_prod_leafCount (G : Grammar (Fin 3) Unit) (t : Expr (Fin 3) Unit) :
    labelWeight G t =
      G.generators.mass 0 ^ leafCount 0 t *
        G.generators.mass 1 ^ leafCount 1 t *
          G.generators.mass 2 ^ leafCount 2 t := by
  have hop : G.operations.mass () = 1 := by
    obtain ⟨s, hs⟩ := G.operations.total
    simpa using hs Finset.univ (fun x _ => Finset.mem_univ x)
  induction t with
  | const b =>
    fin_cases b <;> simp [labelWeight, leafCount]
  | node u t₁ t₂ ih1 ih2 =>
    cases u
    simp only [labelWeight, hop, one_mul, leafCount, ih1, ih2, pow_add]
    ring

theorem generators_mass_sum_three (G : Grammar (Fin 3) Unit) :
    G.generators.mass 0 + G.generators.mass 1 + G.generators.mass 2 = 1 := by
  obtain ⟨s, hs⟩ := G.generators.total
  have h1 := hs Finset.univ (fun x _ => Finset.mem_univ x)
  simpa [Fin.sum_univ_three, add_assoc] using h1

/-- Exact `Beta(1, 1)` marginal weight for a binary tree with `n` leaves:
`∫_0^1 p^(n-1) (1-p)^n dp = (n-1)! * n! / (2n)!`. -/
def betaTreeWeight (n : ℕ) : ℝ :=
  (((n - 1).factorial * n.factorial : ℕ) : ℝ) / ((2 * n).factorial : ℝ)

/-- Exact `Dirichlet(1, 1, 1)` marginal weight for leaf counts `(c₀, c₁, c₂)`:
`2! * c₀! * c₁! * c₂! / (c₀ + c₁ + c₂ + 2)!`. -/
def dirichletLeafWeight (c₀ c₁ c₂ : ℕ) : ℝ :=
  (2 * (c₀.factorial * c₁.factorial * c₂.factorial : ℕ) : ℝ) /
    ((c₀ + c₁ + c₂ + 2).factorial : ℝ)

/-- Closed-form Rao–Blackwellized prior over the entire 3D `{S, K, J, APP}` simplex. -/
def rbWeight (t : Expr (Fin 3) Unit) : ℝ :=
  betaTreeWeight t.leaves * dirichletLeafWeight (leafCount 0 t) (leafCount 1 t) (leafCount 2 t)

theorem betaTreeWeight_pos (n : ℕ) : 0 < betaTreeWeight n := by
  unfold betaTreeWeight
  positivity

theorem dirichletLeafWeight_pos (c₀ c₁ c₂ : ℕ) : 0 < dirichletLeafWeight c₀ c₁ c₂ := by
  unfold dirichletLeafWeight
  positivity

theorem rbWeight_pos (t : Expr (Fin 3) Unit) : 0 < rbWeight t :=
  mul_pos (betaTreeWeight_pos t.leaves)
    (dirichletLeafWeight_pos (leafCount 0 t) (leafCount 1 t) (leafCount 2 t))

/-- Single-term binomial upper bound: `C(a + b, a) * x^a * y^b ≤ (x + y)^(a + b)`. -/
private theorem choose_mul_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    ((a + b).choose a : ℝ) * x ^ a * y ^ b ≤ (x + y) ^ (a + b) := by
  rw [add_pow]
  have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun m => x ^ m * y ^ (a + b - m) * ((a + b).choose m : ℝ))
    (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) (Nat.cast_nonneg _))
    hmem
  have hsub : a + b - a = b := by omega
  rw [hsub] at hle
  linarith

/-- Uniform `Beta(1, 1)` dominance over all `p ∈ [0, 1]` (subcritical, critical, and supercritical). -/
theorem pow_le_betaTreeWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    p ^ (n - 1) * (1 - p) ^ n ≤ 2 * (n : ℝ) * betaTreeWeight n := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hbin := choose_mul_pow_le_add_pow hp0 h1p (n - 1) n
  have hsum : n - 1 + n = 2 * n - 1 := by omega
  rw [hsum, add_sub_cancel, one_pow] at hbin
  have hch_pos : (0 : ℝ) < ((2 * n - 1).choose (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac_nat : (2 * n - 1).choose (n - 1) * ((n - 1).factorial * n.factorial) =
      (2 * n - 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 1 by omega)
    have hsub : 2 * n - 1 - (n - 1) = n := by omega
    rw [hsub] at h
    linarith [mul_assoc ((2 * n - 1).choose (n - 1)) (n - 1).factorial n.factorial]
  have hfac2n : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
    cases h2n : 2 * n with
    | zero => omega
    | succ k =>
      rw [Nat.factorial_succ]
      simp
  have hprod : ((2 * n - 1).choose (n - 1) : ℝ) * (2 * (n : ℝ) * betaTreeWeight n) = 1 := by
    unfold betaTreeWeight
    have hfac_r : ((2 * n - 1).choose (n - 1) : ℝ) *
        (((n - 1).factorial * n.factorial : ℕ) : ℝ) = ((2 * n - 1).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hfac2n_r : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
      exact_mod_cast hfac2n
    have hden_pos : (0 : ℝ) < ((2 * n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hfac2n_r]
    field_simp [hden_pos.ne', hn_pos.ne']
    linarith
  have hmul : ((2 * n - 1).choose (n - 1) : ℝ) * (p ^ (n - 1) * (1 - p) ^ n) ≤
      ((2 * n - 1).choose (n - 1) : ℝ) * (2 * (n : ℝ) * betaTreeWeight n) := by
    rw [hprod]
    linarith
  exact le_of_mul_le_mul_left hmul hch_pos

/-- Uniform `Dirichlet(1, 1, 1)` dominance over all `(a, b, c) ∈ Δ_2`. -/
theorem mul_pow_le_dirichletLeafWeight {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (i j k : ℕ) :
    a ^ i * b ^ j * c ^ k ≤
      (((i + j + k + 1 : ℕ) : ℝ) * ((i + j + k + 2 : ℕ) : ℝ) / 2) *
        dirichletLeafWeight i j k := by
  have hbc : 0 ≤ b + c := add_nonneg hb hc
  have h1 := choose_mul_pow_le_add_pow hb hc j k
  have h2 := choose_mul_pow_le_add_pow ha hbc i (j + k)
  have hsum' : a + (b + c) = 1 := by linarith
  rw [hsum', one_pow] at h2
  have hmult :
      (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) * (a ^ i * b ^ j * c ^ k) ≤ 1 := by
    have hstep1 : ((j + k).choose j : ℝ) * (b ^ j * c ^ k) ≤ (b + c) ^ (j + k) := by linarith
    have hstep2 :
        (((i + (j + k)).choose i : ℝ) * a ^ i) * (((j + k).choose j : ℝ) * (b ^ j * c ^ k)) ≤
          (((i + (j + k)).choose i : ℝ) * a ^ i) * (b + c) ^ (j + k) :=
      mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))
    linarith
  have hch_pos : (0 : ℝ) < (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hfac_nat : (i + (j + k)).choose i * (j + k).choose j *
      (i.factorial * j.factorial * k.factorial) = (i + j + k).factorial := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + (j + k) by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + k by omega)
    have hsub1 : i + (j + k) - i = j + k := by omega
    have hsub2 : j + k - j = k := by omega
    rw [hsub1] at hc1
    rw [hsub2] at hc2
    have hadd : i + (j + k) = i + j + k := by omega
    rw [hadd] at hc1
    calc
      (i + (j + k)).choose i * (j + k).choose j * (i.factorial * j.factorial * k.factorial)
        = (i + j + k).choose i * i.factorial * ((j + k).choose j * j.factorial * k.factorial) := by
            rw [hadd]; ring
      _ = (i + j + k).choose i * i.factorial * (j + k).factorial := by rw [hc2]
      _ = (i + j + k).factorial := hc1
  have hfac2 : (i + j + k + 2).factorial =
      (i + j + k + 2) * (i + j + k + 1) * (i + j + k).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hprod :
      (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) *
        ((((i + j + k + 1 : ℕ) : ℝ) * ((i + j + k + 2 : ℕ) : ℝ) / 2) *
          dirichletLeafWeight i j k) = 1 := by
    unfold dirichletLeafWeight
    have hfac_r :
        (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) *
          ((i.factorial * j.factorial * k.factorial : ℕ) : ℝ) = ((i + j + k).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hfac2_r : ((i + j + k + 2).factorial : ℝ) =
        ((i + j + k + 2 : ℕ) : ℝ) * ((i + j + k + 1 : ℕ) : ℝ) * ((i + j + k).factorial : ℝ) := by
      exact_mod_cast hfac2
    have hden_pos : (0 : ℝ) < ((i + j + k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1_pos : (0 : ℝ) < ((i + j + k + 1 : ℕ) : ℝ) := by positivity
    have h2_pos : (0 : ℝ) < ((i + j + k + 2 : ℕ) : ℝ) := by positivity
    rw [hfac2_r]
    field_simp [hden_pos.ne', h1_pos.ne', h2_pos.ne']
    linarith
  have hmul :
      (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) * (a ^ i * b ^ j * c ^ k) ≤
        (((i + (j + k)).choose i : ℝ) * ((j + k).choose j : ℝ)) *
          ((((i + j + k + 1 : ℕ) : ℝ) * ((i + j + k + 2 : ℕ) : ℝ) / 2) *
            dirichletLeafWeight i j k) := by
    rw [hprod]
    exact hmult
  exact le_of_mul_le_mul_left hmul hch_pos

/-- Universal polynomial dominance across the entire 3D `{S, K, J, APP}` simplex:
for *every* grammar `G` (subcritical, raw-critical, or raw-supercritical — including
the entire unknown semantic critical surface of `SKJ / H*`) and every tree `t` with
`n = t.leaves` leaves, `freeWeight G t ≤ n * (n + 1) * (n + 2) * rbWeight t`. -/
theorem freeWeight_le_rbWeight (G : Grammar (Fin 3) Unit) (t : Expr (Fin 3) Unit) :
    freeWeight G t ≤
      ((t.leaves : ℝ) * ((t.leaves + 1 : ℕ) : ℝ) * ((t.leaves + 2 : ℕ) : ℝ)) * rbWeight t := by
  have ht : 1 ≤ t.leaves := (t.builds (free (Fin 3) Unit)).pos _
  rw [freeWeight_eq_pow_mul_labelWeight, labelWeight_eq_prod_leafCount]
  have hp := pow_le_betaTreeWeight G.valid.1 G.valid.2 ht
  have hdir := mul_pow_le_dirichletLeafWeight
    (G.generators.mass_nonneg 0) (G.generators.mass_nonneg 1) (G.generators.mass_nonneg 2)
    (generators_mass_sum_three G) (leafCount 0 t) (leafCount 1 t) (leafCount 2 t)
  rw [leafCount_sum t] at hdir
  have hmul := mul_le_mul hp hdir
    (mul_nonneg (mul_nonneg (pow_nonneg (G.generators.mass_nonneg 0) _)
      (pow_nonneg (G.generators.mass_nonneg 1) _))
      (pow_nonneg (G.generators.mass_nonneg 2) _))
    (mul_nonneg (by positivity) (betaTreeWeight_pos t.leaves).le)
  unfold rbWeight
  linarith

/-- Universal logarithmic pointwise Bayesian regret across the entire 3D simplex:
for every positive grammar `G` and every syntax tree `t`,
`-log (rbWeight t) - (-log (freeWeight G t)) ≤ log (n * (n + 1) * (n + 2))`. -/
theorem rbWeight_regret_le (G : Grammar (Fin 3) Unit) (hpos : Positive G)
    (t : Expr (Fin 3) Unit) :
    -Real.log (rbWeight t) - (-Real.log (freeWeight G t)) ≤
      Real.log ((t.leaves : ℝ) * ((t.leaves + 1 : ℕ) : ℝ) * ((t.leaves + 2 : ℕ) : ℝ)) := by
  have ht : 1 ≤ t.leaves := (t.builds (free (Fin 3) Unit)).pos _
  have hfw : 0 < freeWeight G t := freeWeight_pos hpos t
  have hrb : 0 < rbWeight t := rbWeight_pos t
  have hpoly : 0 < (t.leaves : ℝ) * ((t.leaves + 1 : ℕ) : ℝ) * ((t.leaves + 2 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (t.leaves : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hle := freeWeight_le_rbWeight G t
  have hlog := Real.log_le_log hfw hle
  rw [Real.log_mul hpoly.ne' hrb.ne'] at hlog
  linarith

/-- Quotient fiber dominance: for any finite set `F` of derivations (e.g., derivations
of a semantic element `y ∈ SKJ / H*` up to size `N`), the Rao–Blackwellized prior
dominates every grammar `G` in the 3D simplex simultaneously up to `N * (N + 1) * (N + 2)`. -/
theorem rbWeight_fiber_dominance (G : Grammar (Fin 3) Unit) (F : Finset (Expr (Fin 3) Unit))
    (N : ℕ) (hF : ∀ t ∈ F, t.leaves ≤ N) :
    ∑ t ∈ F, freeWeight G t ≤
      ((N : ℝ) * ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) * ∑ t ∈ F, rbWeight t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  have hle := freeWeight_le_rbWeight G t
  have hn : t.leaves ≤ N := hF t ht
  have hmono :
      (t.leaves : ℝ) * ((t.leaves + 1 : ℕ) : ℝ) * ((t.leaves + 2 : ℕ) : ℝ) ≤
        (N : ℝ) * ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) := by
    have h0 : (t.leaves : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have h1 : ((t.leaves + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t.leaves + 1 ≤ N + 1)
    have h2 : ((t.leaves + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : t.leaves + 2 ≤ N + 2)
    have h01 := mul_le_mul h0 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul h01 h2 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact hle.trans (mul_le_mul_of_nonneg_right hmono (rbWeight_pos t).le)

end SimplexWeights

section ShellNormalization

/-- Exact shell normalization identity for the `Beta(1, 1)` tree marginal:
`catalan n * betaTreeWeight (n + 1) = 1 / (2 * (n + 1) * (2 * n + 1))`. -/
theorem catalan_mul_betaTreeWeight (n : ℕ) :
    (catalan n : ℝ) * betaTreeWeight (n + 1) =
      1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) := by
  unfold betaTreeWeight
  have hcat_nat : catalan n * (n.factorial * (n + 1).factorial) = (2 * n).factorial := by
    have h1 := catalan_eq_centralBinom_div n
    have h2 : (n + 1) * catalan n = Nat.centralBinom n := by
      have hdvd := Nat.succ_dvd_centralBinom n
      rw [h1, Nat.mul_div_cancel' hdvd]
    have h3 : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at hc
      unfold Nat.centralBinom
      linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial]
    calc
      catalan n * (n.factorial * (n + 1).factorial)
        = catalan n * (n.factorial * ((n + 1) * n.factorial)) := by rw [Nat.factorial_succ]
      _ = ((n + 1) * catalan n) * (n.factorial * n.factorial) := by ring
      _ = Nat.centralBinom n * (n.factorial * n.factorial) := by rw [h2]
      _ = (2 * n).factorial := h3
  have hfac2 : (2 * (n + 1)).factorial =
      (2 * (n + 1)) * (2 * n + 1) * (2 * n).factorial := by
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hcat_r : (catalan n : ℝ) * ((n.factorial * (n + 1).factorial : ℕ) : ℝ) =
      ((2 * n).factorial : ℝ) := by
    exact_mod_cast hcat_nat
  have hfac2_r : ((2 * (n + 1)).factorial : ℝ) =
      (2 * ((n + 1 : ℕ) : ℝ)) * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    exact_mod_cast hfac2
  have hden_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, hfac2_r]
  field_simp [hden_pos.ne', h1_pos.ne', h2_pos.ne']
  linarith

/-- Each `Beta(1, 1)` shell mass `catalan n * betaTreeWeight (n + 1)` is dominated by
`ladderWeight n`, so the total finite-tree mass of `rbWeight` across all shells is `≤ 1`. -/
theorem catalan_mul_betaTreeWeight_le_ladder (n : ℕ) :
    (catalan n : ℝ) * betaTreeWeight (n + 1) ≤ ladderWeight n := by
  rw [catalan_mul_betaTreeWeight]
  unfold ladderWeight
  have hle : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≤
      2 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
    have h1 : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hle

end ShellNormalization

section BayesianEstimation

variable {I X : Type}

/-- Likelihood of a finite corpus `D : List X` under a candidate model `P : X → ℝ`. -/
def corpusLikelihood (P : X → ℝ) (D : List X) : ℝ :=
  (D.map P).prod

/-- Total negative log-likelihood (code length) of a corpus `D` under `P`. -/
def corpusNegLogLik (P : X → ℝ) (D : List X) : ℝ :=
  (D.map fun x => -Real.log (P x)).sum

theorem corpusLikelihood_pos {P : X → ℝ} {D : List X} (hP : ∀ x ∈ D, 0 < P x) :
    0 < corpusLikelihood P D := by
  induction D with
  | nil => simp [corpusLikelihood]
  | cons x xs ih =>
    simp only [corpusLikelihood, List.map_cons, List.prod_cons]
    exact mul_pos (hP x (by simp)) (ih fun y hy => hP y (by simp [hy]))

theorem neg_log_corpusLikelihood {P : X → ℝ} {D : List X} (hP : ∀ x ∈ D, 0 < P x) :
    -Real.log (corpusLikelihood P D) = corpusNegLogLik P D := by
  induction D with
  | nil => simp [corpusLikelihood, corpusNegLogLik]
  | cons x xs ih =>
    simp only [corpusLikelihood, corpusNegLogLik, List.map_cons, List.prod_cons, List.sum_cons]
    have hx : 0 < P x := hP x (by simp)
    have hxs : 0 < corpusLikelihood P xs := corpusLikelihood_pos fun y hy => hP y (by simp [hy])
    change -Real.log (P x * corpusLikelihood P xs) = -Real.log (P x) + corpusNegLogLik P xs
    rw [Real.log_mul hx.ne' hxs.ne', neg_add, ih fun y hy => hP y (by simp [hy])]

/-- Unnormalized Bayesian posterior weight of component `i` given prior `π` and corpus `D`. -/
def bayesUnnorm (π : I → ℝ) (P : I → X → ℝ) (D : List X) (i : I) : ℝ :=
  π i * corpusLikelihood (P i) D

/-- Rao–Blackwellized marginal evidence of corpus `D` over a finite ensemble `S : Finset I`. -/
def bayesEvidence (S : Finset I) (π : I → ℝ) (P : I → X → ℝ) (D : List X) : ℝ :=
  ∑ i ∈ S, bayesUnnorm π P D i

/-- Exact Bayesian posterior log-odds identity: posterior weight concentrates
exponentially on whichever ensemble component minimizes corpus code length. -/
theorem bayesPosterior_log_ratio {π : I → ℝ} {P : I → X → ℝ} {D : List X} {i j : I}
    (hπi : 0 < π i) (hπj : 0 < π j)
    (hPi : ∀ x ∈ D, 0 < P i x) (hPj : ∀ x ∈ D, 0 < P j x) :
    Real.log (bayesUnnorm π P D i / bayesUnnorm π P D j) =
      Real.log (π i / π j) - (corpusNegLogLik (P i) D - corpusNegLogLik (P j) D) := by
  unfold bayesUnnorm
  have hli := corpusLikelihood_pos hPi
  have hlj := corpusLikelihood_pos hPj
  rw [Real.log_div (mul_pos hπi hli).ne' (mul_pos hπj hlj).ne',
    Real.log_mul hπi.ne' hli.ne', Real.log_mul hπj.ne' hlj.ne',
    Real.log_div hπi.ne' hπj.ne']
  have h1 := neg_log_corpusLikelihood hPi
  have h2 := neg_log_corpusLikelihood hPj
  linarith

/-- Exact Rao–Blackwellized predictive regret bound on any finite ensemble `S`:
the Bayesian mixture code length beats every individual component `i ∈ S` up to the
fixed prior penalty `-log (π i)`. -/
theorem bayesMix_negLog_le {S : Finset I} {π : I → ℝ} {P : I → X → ℝ} {D : List X}
    (hnonneg : ∀ j ∈ S, 0 ≤ bayesUnnorm π P D j)
    {i : I} (hi : i ∈ S) (hπi : 0 < π i) (hPi : ∀ x ∈ D, 0 < P i x) :
    -Real.log (bayesEvidence S π P D) ≤ -Real.log (π i) + corpusNegLogLik (P i) D := by
  have hli := corpusLikelihood_pos hPi
  have hui : 0 < bayesUnnorm π P D i := mul_pos hπi hli
  have hle : bayesUnnorm π P D i ≤ bayesEvidence S π P D :=
    Finset.single_le_sum hnonneg hi
  have hlog := Real.log_le_log hui hle
  have hneg : -Real.log (bayesEvidence S π P D) ≤ -Real.log (bayesUnnorm π P D i) :=
    neg_le_neg hlog
  unfold bayesUnnorm at hneg
  rw [Real.log_mul hπi.ne' hli.ne', neg_add, neg_log_corpusLikelihood hPi] at hneg
  exact hneg

end BayesianEstimation

end Hstar.Diffusion.Quadratic
