module

public import Hstar.Diffusion.Quadratic.ShellRedundancy

/-!
# Mixtures over subcritical margins (P7)

Constructs an explicit discrete geometric ladder of strictly subcritical
binary PCFGs with margins `ε_k = 2^(-(k+1))` and telescoping prior weights
`w_k = 1 / ((k+1)(k+2))`. Every component is certifiably subcritical with
bounded entropy, yet the mixture attains a polynomial shell-mass lower bound
with only `O(log log n)` excess scale cost over exact criticality (`p = 1/2`),
avoiding linear coding redundancy without requiring an equality constraint at
the critical boundary.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

/-- Telescoping mixture weights `1 / ((k+1)(k+2))` summing to `1`. -/
def ladderWeight (k : ℕ) : ℝ :=
  1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))

theorem ladderWeight_pos (k : ℕ) : 0 < ladderWeight k := by
  unfold ladderWeight; positivity

theorem ladderWeight_partial_sum (N : ℕ) :
    ∑ k ∈ Finset.range N, ladderWeight k = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ladderWeight
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (N + 1))
    push_cast
    field_simp [h1, h2]
    ring

/-- The ladder weights form a normalized probability distribution on `ℕ`. -/
theorem ladderWeight_hasSum : HasSum ladderWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (ladderWeight_pos k).le)]
  have ht : Tendsto (fun N : ℕ => 1 - 1 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at ht
  exact ht.congr fun N => (ladderWeight_partial_sum N).symm

/-- Binary probability `p_k = (1 - 2^(-(k+1))) / 2` at ladder level `k`. -/
def ladderP (k : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ (k + 1)) / 2

theorem ladderP_subcritical (k : ℕ) : 0 < ladderP k ∧ 2 * ladderP k < 1 := by
  unfold ladderP
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
  have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
      _ = 1 / 2 := pow_one _
  constructor <;> linarith

/-- The free-magma grammar with binary probability `p` on `Unit` labels. -/
def unitGrammar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Grammar Unit Unit where
  p := p
  valid := ⟨hp0, hp1⟩
  generators := Law.point ()
  operations := Law.point ()

/-- Every component of the geometric ladder is strictly subcritical with bounded entropy. -/
theorem ladder_component_boundedEntropy (k : ℕ) :
    let hp := ladderP_subcritical k
    BoundedEntropy (unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])) (free Unit Unit) := by
  intro hp
  exact boundedEntropy_of_lt _ _ hp.1 hp.2

/-- Exact mixture distribution on `Expr Unit Unit` over the subcritical ladder. -/
def ladderMix (t : Expr Unit Unit) : ℝ :=
  ∑' k : ℕ, ladderWeight k *
    freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
      (by linarith [(ladderP_subcritical k).2])) t

private theorem ladderTerm_nonneg (k : ℕ) (t : Expr Unit Unit) :
    0 ≤ ladderWeight k *
      freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
        (by linarith [(ladderP_subcritical k).2])) t := by
  have hp := ladderP_subcritical k
  have hpos : Positive (unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])) := by
    refine ⟨hp.1, by change ladderP k < 1; linarith [hp.2], fun () => ?_, fun () => ?_⟩ <;>
      simp [unitGrammar, Law.mass, Law.point]
  exact mul_nonneg (ladderWeight_pos k).le (freeWeight_pos hpos t).le

private theorem ladderTerm_le_weight (k : ℕ) (t : Expr Unit Unit) :
    ladderWeight k *
      freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
        (by linarith [(ladderP_subcritical k).2])) t ≤ ladderWeight k := by
  have hp := ladderP_subcritical k
  let G := unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])
  have hfw_le : freeWeight G t ≤ 1 := by
    rw [freeWeight_eq_pow_mul_labelWeight]
    have hlw : labelWeight G t = 1 := by
      induction t with
      | const u => cases u; simp [labelWeight, G, unitGrammar, Law.mass, Law.point]
      | node b _ _ iht ihu =>
        cases b
        rw [labelWeight, iht, ihu]
        simp [G, unitGrammar, Law.mass, Law.point]
    rw [hlw, mul_one]
    have hp1 : G.p ≤ 1 := by dsimp [G, unitGrammar]; linarith [hp.2]
    have h1p0 : 0 ≤ 1 - G.p := by dsimp [G, unitGrammar]; linarith [hp.2]
    have h1p1 : 1 - G.p ≤ 1 := by dsimp [G, unitGrammar]; linarith [hp.1]
    exact (mul_le_of_le_one_left (pow_nonneg h1p0 _) (pow_le_one₀ hp.1.le hp1)).trans
      (pow_le_one₀ h1p0 h1p1)
  exact mul_le_of_le_one_right (ladderWeight_pos k).le hfw_le

private theorem ladderTerm_summable (t : Expr Unit Unit) :
    Summable (fun k : ℕ => ladderWeight k *
      freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
        (by linarith [(ladderP_subcritical k).2])) t) :=
  Summable.of_nonneg_of_le (fun k => ladderTerm_nonneg k t)
    (fun k => ladderTerm_le_weight k t) ladderWeight_hasSum.summable

/-- Uniform sublinear (double-logarithmic) excess scale cost of the subcritical margin mixture:
for every `n`, the mixture shell mass is at least
`(3 / (8 * (Nat.log 4 n + 3)^2)) * (catalan n / 4^n)`, eliminating linear redundancy across
all scales while every component remains certifiably subcritical. -/
theorem ladderMix_shellMass_ge (n : ℕ) :
    (3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * ((catalan n : ℝ) / (4 : ℝ) ^ n) ≤
      shellMass ladderMix (unitShell n) := by
  let k := Nat.log 4 n + 1
  have hk_lt : n < 4 ^ (Nat.log 4 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h4n_le : 4 * n ≤ 4 ^ (k + 1) := by
    have : 4 ^ (k + 1) = 4 * 4 ^ (Nat.log 4 n + 1) := by
      dsimp [k]; rw [pow_succ']
    omega
  let hp := ladderP_subcritical k
  let G := unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])
  have hcomp_le : ∀ t ∈ unitShell n,
      ladderWeight k * freeWeight G t ≤ ladderMix t := fun t _ =>
    (ladderTerm_summable t).le_tsum k fun j _ => ladderTerm_nonneg j t
  have hsum_le : ladderWeight k * shellMass (freeWeight G) (unitShell n) ≤
      shellMass ladderMix (unitShell n) := by
    unfold shellMass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcomp_le
  refine le_trans ?_ hsum_le
  rw [free_unit_shellMass]
  have h4p : 4 * G.p * (1 - G.p) = 1 - (1 / 4 : ℝ) ^ (k + 1) := by
    have : G.p = ladderP k := rfl
    rw [this]; unfold ladderP
    have hsq : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith [show 4 * ((1 - (1 / 2 : ℝ) ^ (k + 1)) / 2) * (1 - (1 - (1 / 2 : ℝ) ^ (k + 1)) / 2) =
      1 - ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 by ring]
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 - G.p := by
    have : G.p = ladderP k := rfl
    rw [this]; linarith [hp.2]
  have hbern : (3 / 4 : ℝ) ≤ (4 * G.p * (1 - G.p)) ^ n := by
    rw [h4p]
    have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
    have hq_eq : (1 / 4 : ℝ) ^ (k + 1) = 1 / (4 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow, one_div]
    have hge : (-2 : ℝ) ≤ -((1 / 4 : ℝ) ^ (k + 1)) := by
      have : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hb := one_add_mul_le_pow hge n
    have hrew : 1 + -((1 / 4 : ℝ) ^ (k + 1)) = 1 - (1 / 4 : ℝ) ^ (k + 1) := by ring
    rw [hrew] at hb
    have h4n_real : 4 * (n : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by exact_mod_cast h4n_le
    have hdiv_le : (n : ℝ) * (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      rw [hq_eq, mul_one_div, div_le_div_iff₀ h4pow_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hw_ge : 1 / ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 ≤ ladderWeight k := by
    unfold ladderWeight
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((Nat.log 4 n + 3 : ℕ) : ℝ) := by
      dsimp [k]; exact_mod_cast (by omega : Nat.log 4 n + 1 + 1 ≤ Nat.log 4 n + 3)
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((Nat.log 4 n + 3 : ℕ) : ℝ) := rfl
    rw [hk2, sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hk1 (by positivity))
  have hfactor : (catalan n : ℝ) * G.p ^ n * (1 - G.p) ^ (n + 1) =
      ((catalan n : ℝ) / (4 : ℝ) ^ n) * (1 - G.p) * (4 * G.p * (1 - G.p)) ^ n := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
    rw [mul_pow, mul_pow, pow_succ]
    field_simp [h4_pos.ne']
  rw [hfactor]
  have hcat_nonneg : 0 ≤ (catalan n : ℝ) / (4 : ℝ) ^ n := by positivity
  have hprod_ge : (3 / 8 : ℝ) * ((catalan n : ℝ) / (4 : ℝ) ^ n) ≤
      ((catalan n : ℝ) / (4 : ℝ) ^ n) * (1 - G.p) * (4 * G.p * (1 - G.p)) ^ n := by
    have h1 : (1 / 2 : ℝ) * (3 / 4 : ℝ) ≤ (1 - G.p) * (4 * G.p * (1 - G.p)) ^ n :=
      mul_le_mul h1m_ge hbern (by norm_num) (by linarith)
    nlinarith
  have hfinal : (1 / ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2) *
      ((3 / 8 : ℝ) * ((catalan n : ℝ) / (4 : ℝ) ^ n)) ≤
      ladderWeight k * (((catalan n : ℝ) / (4 : ℝ) ^ n) * (1 - G.p) * (4 * G.p * (1 - G.p)) ^ n) :=
    mul_le_mul hw_ge hprod_ge (by positivity) (ladderWeight_pos k).le
  have hrew : (3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * ((catalan n : ℝ) / (4 : ℝ) ^ n) =
      (1 / ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2) * ((3 / 8 : ℝ) * ((catalan n : ℝ) / (4 : ℝ) ^ n)) := by
    ring
  linarith

end Hstar.Diffusion.Quadratic
