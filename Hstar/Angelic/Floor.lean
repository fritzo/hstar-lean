module

public import Hstar.Angelic.Adaptation
public import Hstar.Angelic.Rollout
import Mathlib.Tactic.Positivity.Finset
import Hstar.Angelic.Complexity

/-!
# Probability-floor phase transition

Clamping every binary decision of an oracle to `[p₀, 1 - p₀]` creates a sharp
phase transition as a function of decision depth `D`:

- A constant floor `p₀ > 0` applied at every decision forces routine error at
  least `p₀` and exponential overhead `(1 - p₀)⁻¹ ^ D ≥ exp (p₀ * D)` on any
  mandatory path of `D` decisions, even when the base oracle is exact.
- Scaling `p₀ = c / D` keeps routine overhead `O(1)` (`≤ exp (2 * max c₀ c)`)
  while guaranteeing every surprise or degraded decision has mass at least
  `c / D`, bounding adaptive attempts on alternative winning paths even when
  online updates over-concentrate away from them.
- Gating the floor to uncertain/high-entropy states eliminates routine overhead
  entirely while preserving the `p₀` lower bound at gated decisions.
-/

@[expose] public section

namespace Hstar.Angelic

open Finset
open scoped ENNReal

variable {σ : Type*}

/-- Clamp every binary oracle probability to `[p₀, 1 - p₀]`. -/
def clampOracle (q : Oracle σ) (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2) : Oracle σ where
  left x := max p₀ (min (1 - p₀) (q.left x))
  nonneg x := hp₀.trans (le_max_left _ _)
  le_one x := max_le (by linarith) ((min_le_left _ _).trans (by linarith))

theorem clampOracle_left_bounds (q : Oracle σ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2)
    (x : σ) :
    p₀ ≤ (clampOracle q p₀ hp₀ hp₀').left x ∧
      (clampOracle q p₀ hp₀ hp₀').left x ≤ 1 - p₀ :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampOracle_right_bounds (q : Oracle σ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2)
    (x : σ) :
    p₀ ≤ 1 - (clampOracle q p₀ hp₀ hp₀').left x ∧
      1 - (clampOracle q p₀ hp₀ hp₀').left x ≤ 1 - p₀ := by
  have h := clampOracle_left_bounds q hp₀ hp₀' x
  exact ⟨by linarith, by linarith⟩

theorem clampOracle_fullSupport (q : Oracle σ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀' : p₀ ≤ 1 / 2) :
    (clampOracle q p₀ hp₀.le hp₀').FullSupport := by
  intro x
  have h := clampOracle_left_bounds q hp₀.le hp₀' x
  exact ⟨lt_of_lt_of_le hp₀ h.1, lt_of_le_of_lt h.2 (by linarith)⟩

/-- Every decision along a winning path under `clampOracle q p₀` lies in
`[p₀, 1 - p₀]`. -/
theorem Winning.clampOracle_mem_bounds {step : σ → Step σ} {q : Oracle σ} {p₀ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2) {x : σ} {n : Nat} {ds : List (Bool × ℝ)}
    (h : Winning step (clampOracle q p₀ hp₀ hp₀') x n ds) :
    ∀ a ∈ ds, p₀ ≤ a.2 ∧ a.2 ≤ 1 - p₀ := by
  induction h with
  | accept => simp
  | forced _ _ ih => exact ih
  | left _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact clampOracle_left_bounds q hp₀ hp₀' _
    · exact ih a ha'
  | right _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact clampOracle_right_bounds q hp₀ hp₀' _
    · exact ih a ha'

/-- Constant-floor exponential overhead: applying a constant floor `p₀ > 0`
at every binary decision forces routine error at least `p₀` and exponential
attempt overhead `exp (p₀ * D) ≤ (1 - p₀)⁻¹ ^ D ≤ p⁻¹` on any mandatory
winning path of `D = ds.length` decisions. -/
theorem constantFloor_mandatory_overhead {step : σ → Step σ} {q : Oracle σ} {p₀ p : ℝ}
    (hp₀ : 0 < p₀) (hp₀' : p₀ ≤ 1 / 2) (hp : 0 < p)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)}
    (hwin : Winning step (clampOracle q p₀ hp₀.le hp₀') x n ds)
    (hmand : p ≤ pathMass ds) :
    Real.exp (p₀ * ds.length) ≤ ((1 - p₀) ^ ds.length)⁻¹ ∧
      ((1 - p₀) ^ ds.length)⁻¹ ≤ p⁻¹ := by
  have hmem := hwin.clampOracle_mem_bounds hp₀.le hp₀'
  have hupper : ((1 - p₀) ^ ds.length)⁻¹ ≤ p⁻¹ := by
    have h := attempts_ge_of_mandatory_path (ds.map Prod.snd) hp
      (by simpa [pathMass] using hmand)
      (fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ⟨hp₀.le.trans (hmem b hb).1, (hmem b hb).2⟩)
    simpa [List.length_map] using h
  have hpos : 0 < 1 - p₀ := by linarith
  have h1 : 1 - p₀ ≤ Real.exp (-p₀) := by
    have := Real.add_one_le_exp (-p₀)
    linarith
  have hpow : (1 - p₀) ^ ds.length ≤ Real.exp (-(p₀ * ds.length)) := by
    calc
      (1 - p₀) ^ ds.length ≤ (Real.exp (-p₀)) ^ ds.length :=
        pow_le_pow_left₀ hpos.le h1 _
      _ = Real.exp (ds.length * (-p₀)) := (Real.exp_nat_mul (-p₀) ds.length).symm
      _ = Real.exp (-(p₀ * ds.length)) := by ring_nf
  have hexp : Real.exp (p₀ * ds.length) ≤ ((1 - p₀) ^ ds.length)⁻¹ := by
    rw [← neg_neg (p₀ * ds.length), Real.exp_neg]
    exact inv_anti₀ (pow_pos hpos _) hpow
  exact ⟨hexp, hupper⟩

/-- Clamping a probability `r ≥ 1 - δ` to `[p₀, 1 - p₀]` keeps it at least
`1 - max δ p₀`. -/
theorem clamp_routine_ge {r δ p₀ : ℝ} (hr : 1 - δ ≤ r) :
    1 - max δ p₀ ≤ max p₀ (min (1 - p₀) r) := by
  have hmin : 1 - max δ p₀ ≤ min (1 - p₀) r := by
    apply le_min
    · linarith [le_max_right δ p₀]
    · linarith [le_max_left δ p₀]
  exact hmin.trans (le_max_right _ _)

/-- Scaling the probability floor as `p₀ = c / D` (`O(1 / D)`) keeps routine
error overhead `O(1)` (`≤ exp (2 * max c₀ c)`) while guaranteeing every
surprise decision has probability at least `c / D`, yielding polynomial
attempt overhead `exp (2 * max c₀ c) * (D / c) ^ k` for `k` surprises. -/
theorem scaledFloor_overhead_le (routine surprise : List ℝ)
    {δ c₀ c p : ℝ} (hD : 0 < routine.length)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hc : 0 < c) (hchalf : c / routine.length ≤ 1 / 2)
    (hδbound : δ * routine.length ≤ c₀)
    (hr : ∀ r ∈ routine, 1 - max δ (c / routine.length) ≤ r)
    (hs : ∀ s ∈ surprise, c / routine.length ≤ s)
    (hp : routine.prod * surprise.prod ≤ p) :
    p⁻¹ ≤ Real.exp (2 * max c₀ c) * ((routine.length : ℝ) / c) ^ surprise.length := by
  have hDpos : (0 : ℝ) < routine.length := Nat.cast_pos.mpr hD
  have hp₀ : 0 < c / routine.length := div_pos hc hDpos
  have hδ' : 0 ≤ max δ (c / routine.length) := le_max_of_le_left hδ
  have hδ'half : max δ (c / routine.length) ≤ 1 / 2 := max_le hδhalf hchalf
  have hbase := surprise_attempts_le routine surprise hδ' hδ'half hp₀ hr hs hp
  refine hbase.trans ?_
  have hprod : max δ (c / routine.length) * routine.length ≤ max c₀ c := by
    rw [max_mul_of_nonneg _ _ hDpos.le, div_mul_cancel₀ _ hDpos.ne']
    exact max_le_max_right c hδbound
  have hexp : Real.exp (2 * max δ (c / routine.length) * routine.length) ≤
      Real.exp (2 * max c₀ c) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hdiv : (c / (routine.length : ℝ)) ^ surprise.length =
      (((routine.length : ℝ) / c) ^ surprise.length)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hdiv, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right hexp (pow_nonneg (div_pos hDpos hc).le _)

/-- Expected attempts for a constant per-trial success probability `p` in `ℝ≥0∞`. -/
theorem adaptiveAttempts_const {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    adaptiveAttempts (fun _ => p) = ENNReal.ofReal p⁻¹ := by
  unfold adaptiveAttempts
  have hterm (n : Nat) :
      ENNReal.ofReal (∏ _j ∈ range n, (1 - p)) = ENNReal.ofReal ((1 - p) ^ n) := by
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (sub_nonneg.mpr hp') n)
    (summable_geometric_of_lt_one (sub_nonneg.mpr hp') (by linarith)),
    expectedAttempts_eq_inv hp hp']

/-- Mitigating adaptive over-concentration: if every attempt `j` uses a
clamped oracle with floor `p₀ > 0` and an alternative winning path has at most
`D_alt` binary decisions (each guaranteed mass `≥ p₀` even when the unclamped
adaptive oracle drives that path's mass to `0`), then `adaptiveAttempts` is
uniformly bounded above by `(p₀ ^ D_alt)⁻¹`. -/
theorem adaptiveAttempts_clamped_le (P : Nat → ℝ) {p₀ : ℝ} {D_alt : Nat}
    (hp₀ : 0 < p₀) (hp₀' : p₀ ≤ 1)
    (hP : ∀ j, P j ≤ 1) (hlow : ∀ j, p₀ ^ D_alt ≤ P j) :
    adaptiveAttempts P ≤ ENNReal.ofReal ((p₀ ^ D_alt)⁻¹) := by
  calc
    adaptiveAttempts P ≤ adaptiveAttempts (fun _ => p₀ ^ D_alt) :=
      adaptiveAttempts_le hP hlow
    _ = ENNReal.ofReal ((p₀ ^ D_alt)⁻¹) :=
      adaptiveAttempts_const (pow_pos hp₀ _) (pow_le_one₀ hp₀.le hp₀')

/-- Gate the probability floor so it applies only at states where `gate x = true`
(e.g., high-entropy or uncertain decisions), leaving routine decisions untouched. -/
def gatedClampOracle (q : Oracle σ) (gate : σ → Bool) (p₀ : ℝ)
    (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2) : Oracle σ where
  left x := if gate x then max p₀ (min (1 - p₀) (q.left x)) else q.left x
  nonneg x := by
    split
    · exact hp₀.trans (le_max_left _ _)
    · exact q.nonneg x
  le_one x := by
    split
    · exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    · exact q.le_one x

theorem gatedClampOracle_ungated (q : Oracle σ) (gate : σ → Bool) {p₀ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2) {x : σ} (hg : gate x = false) :
    (gatedClampOracle q gate p₀ hp₀ hp₀').left x = q.left x := by
  simp [gatedClampOracle, hg]

theorem gatedClampOracle_gated_bounds (q : Oracle σ) (gate : σ → Bool) {p₀ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1 / 2) {x : σ} (hg : gate x = true) :
    p₀ ≤ (gatedClampOracle q gate p₀ hp₀ hp₀').left x ∧
      (gatedClampOracle q gate p₀ hp₀ hp₀').left x ≤ 1 - p₀ := by
  simp only [gatedClampOracle, hg, ite_true]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

end Hstar.Angelic
