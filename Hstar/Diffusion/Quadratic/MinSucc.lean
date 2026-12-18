module

public import Hstar.Diffusion.Quadratic.LimitEntropy
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Successor of minimum escapes all finite Horn certificates
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace MinSucc

open Filter Topology

def model : Algebra Unit Unit ℕ := ⟨fun _ => 0, fun _ x y => min x y + 1⟩

theorem generated : Generated model := by
  intro x
  induction x with
  | zero => exact ⟨1, .gen ()⟩
  | succ x ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k+k, by simpa [model] using Builds.op () hk hk⟩

def grammar (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Grammar Unit Unit :=
  ⟨.point (), .point (), p, hp⟩

def tail (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => p * (tail p k)^2

variable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)

include hp in
theorem tail_bounds (k : ℕ) : 0 ≤ tail p k ∧ tail p k ≤ p^k ∧ tail p k ≤ 1 := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    rw [tail, pow_succ' p k]
    have h := mul_le_mul_of_nonneg_left
      ((show tail p k ^ 2 ≤ tail p k by nlinarith [ih.1, ih.2.2]).trans ih.2.1) hp.1
    exact ⟨mul_nonneg hp.1 (sq_nonneg _), h, h.trans (by rw [← pow_succ']; exact pow_le_one₀ hp.1 hp.2)⟩

theorem tail_exact (k n : ℕ) (hn : k ≤ n) :
    (evolve (grammar p hp) model n).prob (Set.Ici k) = tail p k := by
  classical
  induction k generalizing n with
  | zero => simp [Law.prob, tail]
  | succ k ih =>
    obtain _ | n := n
    · omega
    rw [tail, ← ih n (by omega), ← Law.both, evolve, Law.prob, expect_step]
    simp [model, grammar, Law.point]

def limit (p : ℝ) (k : ℕ) := tail p k - tail p (k+1)

theorem atom_limit (k : ℕ) : Tendsto (fun n => (evolve (grammar p hp) model n).mass k)
    atTop (𝓝 (limit p k)) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  unfold limit
  rw [← tail_exact hp k n (by omega), ← tail_exact hp _ _ hn, sub_eq_iff_eq_add,
    Law.mass, Law.prob, Law.prob, ← Law.expect_add]
  congr 1
  funext x
  simp only [Set.mem_Ici]
  split_ifs <;> first | norm_num1; done | omega

include hp in
theorem finite_limit (hl : p < 1) : HasSum (limit p) 1 ∧ FiniteEntropy (limit p) := by
  have h0 (k) : 0 ≤ limit p k := ge_of_tendsto (atom_limit hp k)
    (Eventually.of_forall fun n => Law.mass_nonneg _ _)
  have hu (k) : limit p k ≤ p^k := (sub_le_self _ (tail_bounds hp (k+1)).1).trans
    (tail_bounds hp k).2.1
  constructor
  · have hs := Summable.of_nonneg_of_le h0 hu (summable_geometric_of_lt_one hp.1 hl)
    have ht : Tendsto (tail p) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 hl)
        (fun k => (tail_bounds hp k).1) (fun k => (tail_bounds hp k).2.1)
    have hh : Tendsto (fun n => ∑ k ∈ Finset.range n, limit p k) atTop (𝓝 1) := by
      have eq (n : ℕ) : ∑ k ∈ Finset.range n, limit p k = 1 - tail p n := by
        induction n with
        | zero => simp [tail]
        | succ n ih => rw [Finset.sum_range_succ, ih, limit]; ring
      simp only [eq]
      simpa using ht.const_sub 1
    exact (tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hh) ▸ hs.hasSum
  · have hg := (summable_geometric_of_lt_one (Real.sqrt_nonneg p)
      (show Real.sqrt p < 1 by simpa using Real.sqrt_lt_sqrt hp.1 hl)).mul_left 2
    apply Summable.of_nonneg_of_le _ _ hg
    · intro k
      exact mul_nonneg (h0 k) (neg_nonneg.mpr (Real.log_nonpos (h0 k)
        ((hu k).trans (pow_le_one₀ hp.1 hl.le))))
    intro k
    let x := limit p k
    have hx : 0 ≤ x := h0 k
    have ha := Real.negMulLog_le_one_sub_self (Real.sqrt_nonneg x)
    simp only [Real.negMulLog_eq_neg, Real.log_sqrt hx] at ha
    have hb := mul_le_mul_of_nonneg_left (ha.trans (sub_le_self _ (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg x)
    change x * -Real.log x ≤ 2 * (Real.sqrt p)^k
    have hs : Real.sqrt x ≤ (Real.sqrt p)^k := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hp.1]; exact hu k⟩
    have he : (Real.sqrt x)^2 * Real.log x = x * Real.log x := by rw [Real.sq_sqrt hx]
    linarith only [hb, hs, he]

end MinSucc

end Hstar.Diffusion.Quadratic
