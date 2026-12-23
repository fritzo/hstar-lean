module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# Harmonic-series ceiling for asymptotic base-rate speedups at linear complexity

Proves that no monotone decreasing sequence of asymptotic growth bases
`0 < b_* ≤ b N ≤ b (N - 1)` can sustain a constant factor `r > 1` drop
`r ≤ (b (N - 1) / b N) ^ (c * N)` at linear complexity `C = c * N` for all
sufficiently large `N`: the telescoping sum `∑ log (b (N - 1) / b N)` is
bounded above by `log (b 0 / b_*)`, whereas the harmonic series `∑ 1 / N`
diverges.

This clarifies the division of labor in `doc/enumeration-speedup.md`:
- Knuth–Bendix rewriting supplies an exponential `(b_0 / b_N)^C` speedup over
  naive enumeration;
- sustained `≥ 2×` marginal speedup at linear `C = Θ(N)` for every `N` must
  come from moving the E-graph horizon `d_N`, not from asymptotic base decay
  alone.
-/

@[expose] public section

namespace Hstar.EGraph

open scoped BigOperators

/-- **Finite harmonic ceiling:** If `b : ℕ → ℝ` is antitone with uniform lower
bound `0 < bStar ≤ b N`, and `(b (N - 1) / b N) ^ (c * N) ≥ r` holds on
`N ∈ [N₀ + 1, N₀ + M]` with `c > 0`, `r > 1`, then the partial harmonic sum is
bounded above by `(c / log r) * log (b N₀ / bStar)`. -/
theorem harmonic_ceiling_finite {b : ℕ → ℝ} {bStar c r : ℝ}
    (hbStar : 0 < bStar) (hlo : ∀ N, bStar ≤ b N)
    (hc : 0 < c) (hr : 1 < r) (N₀ M : ℕ)
    (hdrop : ∀ k ∈ Finset.range M,
      r ≤ (b (N₀ + k) / b (N₀ + k + 1)) ^ (c * ((N₀ + k + 1 : ℕ) : ℝ))) :
    (Real.log r / c) *
        (∑ k ∈ Finset.range M, (1 : ℝ) / ((N₀ + k + 1 : ℕ) : ℝ)) ≤
      Real.log (b N₀ / bStar) := by
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hterm : ∀ k ∈ Finset.range M,
      (Real.log r / c) * ((1 : ℝ) / ((N₀ + k + 1 : ℕ) : ℝ)) ≤
        Real.log (b (N₀ + k)) - Real.log (b (N₀ + k + 1)) := by
    intro k hk
    have hpos1 : 0 < b (N₀ + k) := lt_of_lt_of_le hbStar (hlo _)
    have hpos2 : 0 < b (N₀ + k + 1) := lt_of_lt_of_le hbStar (hlo _)
    have hdiv_pos : 0 < b (N₀ + k) / b (N₀ + k + 1) := div_pos hpos1 hpos2
    have hkn_pos : (0 : ℝ) < ((N₀ + k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log (by linarith) (hdrop k hk)
    rw [Real.log_rpow hdiv_pos, Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hden_pos : 0 < c * ((N₀ + k + 1 : ℕ) : ℝ) := mul_pos hc hkn_pos
    have hle : Real.log r / (c * ((N₀ + k + 1 : ℕ) : ℝ)) ≤
        Real.log (b (N₀ + k)) - Real.log (b (N₀ + k + 1)) :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    refine le_trans ?_ hle
    field_simp [hc.ne', hkn_pos.ne']
    rfl
  have hsum_le :
      (Real.log r / c) * (∑ k ∈ Finset.range M, (1 : ℝ) / ((N₀ + k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range M, (Real.log (b (N₀ + k)) - Real.log (b (N₀ + k + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (Real.log (b (N₀ + k)) - Real.log (b (N₀ + k + 1))) =
        Real.log (b N₀) - Real.log (b (N₀ + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
      ring
  rw [htele M] at hsum_le
  have hpos0 : 0 < b N₀ := lt_of_lt_of_le hbStar (hlo N₀)
  have hlog_end : Real.log bStar ≤ Real.log (b (N₀ + M)) :=
    Real.log_le_log hbStar (hlo (N₀ + M))
  rw [Real.log_div hpos0.ne' hbStar.ne']
  linarith

/-- **Asymptotic harmonic ceiling:** No sequence `b : ℕ → ℝ` bounded below by
`bStar > 0` can sustain `r ≤ (b N / b (N + 1)) ^ (c * (N + 1))` for all `N ≥ N₀`
with `c > 0` and `r > 1`. -/
theorem harmonic_ceiling_not_eventually {b : ℕ → ℝ} {bStar c r : ℝ}
    (hbStar : 0 < bStar) (hlo : ∀ N, bStar ≤ b N)
    (hc : 0 < c) (hr : 1 < r) (N₀ : ℕ) :
    ¬ ∀ N ≥ N₀, r ≤ (b N / b (N + 1)) ^ (c * ((N + 1 : ℕ) : ℝ)) := by
  intro hall
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hcoeff_pos : 0 < Real.log r / c := div_pos hlogr_pos hc
  have hbdd : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (1 : ℝ) / ((N₀ + k + 1 : ℕ) : ℝ) ≤
        Real.log (b N₀ / bStar) / (Real.log r / c) := by
    intro M
    have hfin := harmonic_ceiling_finite hbStar hlo hc hr N₀ M (fun k _ => hall (N₀ + k) (by omega))
    exact (le_div_iff₀' hcoeff_pos).mpr hfin
  have hnot : ¬ Summable (fun k : ℕ => (1 : ℝ) / ((N₀ + k + 1 : ℕ) : ℝ)) := by
    intro hsum
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff (N₀ + 1)]
      refine hsum.congr fun k => ?_
      have : ((k + (N₀ + 1) : ℕ) : ℝ) = ((N₀ + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + (N₀ + 1) = N₀ + k + 1)
      rw [this]
    exact Real.not_summable_one_div_natCast hshift
  exact hnot (summable_of_sum_range_le (fun _ => by positivity) hbdd)

end Hstar.EGraph
