module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear regret lower bound and basis-dependent vertex minimax on `{S, K, J, APP}`

Analyzes the 2D critical triangle of `{S, K, J, APP}` under known `K`-erasure (`K x y = x`)
plus an abstract unknown-erasure gap `δ ∈ [0, 1)` representing unproved `H*` equations.

Main results:
- `kErasureRate_at_half_lt`: for any `g_K > 0` or `δ > 0`, the effective branching rate
  at `p = 1/2` is strictly `< 1`, so semantic criticality lies strictly in the
  raw-supercritical region `p_c > 1/2`.
- `p_mul_one_sub_strictAnti`: on `[1/2, 1)`, larger `p` strictly lowers `p * (1 - p)`,
  so `K`-erasure strictly reduces the syntactic branching factor at the `K`-vertex
  relative to the `S`- and `J`-vertices (`r = (p_K (1 - p_K)) / (p_SJ (1 - p_SJ)) < 1`).
- `triVertexMaxKL_ge_log_two_add_ratio` (negative theorem): *every* single point on the
  2D critical triangle pays strictly positive linear worst-case KL redundancy at least
  `log (2 + r) > log 2` nats/leaf against the critical vertices, strictly separated from
  the `0` nats/leaf (`O(log n)` total) regret achieved by full-support mixtures such as
  `rbWeight`.
- `triCentroid_symmetry_breaking` and `triVertexMaxKL_ge_centroid`: records the exact
  minimax point for the specific adversary set `{S, K, J}` (`g*_K = r / (2 + r) < 1/3`).
  Note: as proved in `NoPrivilegedPoint.lean`, this single-point minimizer is
  *prior- and basis-dependent* (equivalently, minimax over `{S, K, J}` induces a
  vertex-supported prior), not an intrinsically privileged point on the critical manifold.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

/-- Effective branching rate under `K`-erasure (`K x y = x`) plus an abstract unknown
`H*` erasure gap `δ`: `R(g_K, δ, p) = p * (2 - p * (1 - p) * g_K - δ)`. -/
def kErasureRate (gK δ p : ℝ) : ℝ :=
  p * (2 - p * (1 - p) * gK - δ)

/-- In the free algebra (`g_K = 0, δ = 0`), `p = 1/2` is exact criticality (`R = 1`). -/
theorem kErasureRate_free_half : kErasureRate 0 0 (1 / 2) = 1 := by
  unfold kErasureRate; norm_num

/-- Whenever `K`-erasure (`g_K > 0`) or unknown `H*` erasure (`δ > 0`) is present,
`p = 1/2` is strictly semantically subcritical (`R < 1`), pushing criticality into `p > 1/2`. -/
theorem kErasureRate_at_half_lt {gK δ : ℝ} (hgK : 0 ≤ gK) (hδ : 0 ≤ δ) (hpos : 0 < gK ∨ 0 < δ) :
    kErasureRate gK δ (1 / 2) < 1 := by
  unfold kErasureRate
  rcases hpos with h | h <;> linarith

/-- On `[1/2, 1)`, increasing `p` strictly decreases `p * (1 - p)`. -/
theorem p_mul_one_sub_strictAnti {p₁ p₂ : ℝ} (hp₁ : 1 / 2 ≤ p₁) (hlt : p₁ < p₂) :
    p₂ * (1 - p₂) < p₁ * (1 - p₁) := by
  have h1 : p₁ + p₂ > 1 := by linarith
  have h2 : p₂ - p₁ > 0 := by linarith
  nlinarith

/-- Ratio `r = (p_K * (1 - p_K)) / (p_SJ * (1 - p_SJ))` of the syntactic branching factors
at the `K`-vertex vs. the `S`/`J`-vertices. -/
def vertexBranchRatio (p_SJ p_K : ℝ) : ℝ :=
  (p_K * (1 - p_K)) / (p_SJ * (1 - p_SJ))

theorem vertexBranchRatio_pos {p_SJ p_K : ℝ} (h1 : 0 < p_SJ) (h2 : p_SJ < 1)
    (h3 : 0 < p_K) (h4 : p_K < 1) :
    0 < vertexBranchRatio p_SJ p_K := by
  unfold vertexBranchRatio
  have : 0 < 1 - p_SJ := sub_pos.mpr h2
  have : 0 < 1 - p_K := sub_pos.mpr h4
  positivity

theorem vertexBranchRatio_lt_one {p_SJ p_K : ℝ} (h1 : 1 / 2 ≤ p_SJ) (hlt : p_SJ < p_K)
    (h4 : p_K < 1) :
    vertexBranchRatio p_SJ p_K < 1 := by
  unfold vertexBranchRatio
  have hden : 0 < p_SJ * (1 - p_SJ) := mul_pos (by linarith) (by linarith)
  rw [div_lt_one hden]
  exact p_mul_one_sub_strictAnti h1 hlt

/-- Worst-case per-leaf KL divergence rate from the three vertices of the 2D critical
triangle (`(p_SJ, S)`, `(p_K, K)`, `(p_SJ, J)`) to a candidate grammar `(p', gS, gK, gJ)`. -/
def triVertexMaxKL (p_SJ p_K p' gS gK gJ : ℝ) : ℝ :=
  max (Real.log ((p_SJ * (1 - p_SJ)) / (p' * (1 - p') * gS)))
    (max (Real.log ((p_K * (1 - p_K)) / (p' * (1 - p') * gK)))
         (Real.log ((p_SJ * (1 - p_SJ)) / (p' * (1 - p') * gJ))))

/-- Exact minimax `K`-weight on the 2D critical triangle: `g*_K = r / (2 + r)`. -/
def triCentroidK (p_SJ p_K : ℝ) : ℝ :=
  vertexBranchRatio p_SJ p_K / (2 + vertexBranchRatio p_SJ p_K)

/-- Exact minimax `S`- and `J`-weight on the 2D critical triangle: `g*_S = g*_J = 1 / (2 + r)`. -/
def triCentroidSJ (p_SJ p_K : ℝ) : ℝ :=
  1 / (2 + vertexBranchRatio p_SJ p_K)

/-- Symmetry breaking: whenever `K`-erasure pushes `p_K > p_SJ ≥ 1/2`, the unique
single-point minimax KL-centroid shifts strictly away from `K` and toward `{S, J}`:
`g*_K < 1/3 < g*_S = g*_J`. -/
theorem triCentroid_symmetry_breaking {p_SJ p_K : ℝ} (h1 : 1 / 2 ≤ p_SJ) (hlt : p_SJ < p_K)
    (h4 : p_K < 1) :
    0 < triCentroidK p_SJ p_K ∧
      triCentroidK p_SJ p_K < 1 / 3 ∧
        1 / 3 < triCentroidSJ p_SJ p_K ∧
          triCentroidSJ p_SJ p_K + triCentroidK p_SJ p_K + triCentroidSJ p_SJ p_K = 1 := by
  have hr_pos : 0 < vertexBranchRatio p_SJ p_K :=
    vertexBranchRatio_pos (by linarith) (by linarith) (by linarith) h4
  have hr_lt : vertexBranchRatio p_SJ p_K < 1 :=
    vertexBranchRatio_lt_one h1 hlt h4
  have hden : 0 < 2 + vertexBranchRatio p_SJ p_K := by linarith
  unfold triCentroidK triCentroidSJ
  refine ⟨div_pos hr_pos hden, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    linarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
    linarith
  · field_simp [hden.ne']
    ring

/-- Exact value of `triVertexMaxKL` at the symmetry-broken centroid `(g*_S, g*_K, g*_J)`. -/
theorem triVertexMaxKL_at_centroid {p_SJ p_K p' : ℝ}
    (hSJ0 : 0 < p_SJ) (hSJ1 : p_SJ < 1) (hK0 : 0 < p_K) (hK1 : p_K < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) :
    triVertexMaxKL p_SJ p_K p' (triCentroidSJ p_SJ p_K) (triCentroidK p_SJ p_K)
      (triCentroidSJ p_SJ p_K) =
      Real.log ((2 + vertexBranchRatio p_SJ p_K) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p'))) := by
  have hr_pos : 0 < vertexBranchRatio p_SJ p_K := vertexBranchRatio_pos hSJ0 hSJ1 hK0 hK1
  have hden : 0 < 2 + vertexBranchRatio p_SJ p_K := by linarith
  have hSJ : 0 < p_SJ * (1 - p_SJ) := mul_pos hSJ0 (sub_pos.mpr hSJ1)
  have hK : 0 < p_K * (1 - p_K) := mul_pos hK0 (sub_pos.mpr hK1)
  have hp' : 0 < p' * (1 - p') := mul_pos hp'0 (sub_pos.mpr hp'1)
  unfold triVertexMaxKL triCentroidSJ triCentroidK
  have h1 : (p_SJ * (1 - p_SJ)) / (p' * (1 - p') * (1 / (2 + vertexBranchRatio p_SJ p_K))) =
      (2 + vertexBranchRatio p_SJ p_K) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) := by
    field_simp [hden.ne', hp'.ne']
  have h2 : (p_K * (1 - p_K)) /
      (p' * (1 - p') * (vertexBranchRatio p_SJ p_K / (2 + vertexBranchRatio p_SJ p_K))) =
      (2 + vertexBranchRatio p_SJ p_K) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) := by
    unfold vertexBranchRatio
    field_simp [hden.ne', hp'.ne', hSJ.ne', hK.ne']
  rw [h1, h2, max_self, max_self]

/-- Lower bound for *every* distribution `(gS, gK, gJ)` on the 2D triangle:
for any fixed `p' ∈ (0, 1)`, `triVertexMaxKL` is minimized at `(g*_S, g*_K, g*_J)`. -/
theorem triVertexMaxKL_ge_centroid {p_SJ p_K p' gS gK gJ : ℝ}
    (hSJ0 : 0 < p_SJ) (hSJ1 : p_SJ < 1) (hK0 : 0 < p_K) (hK1 : p_K < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1)
    (hgS : 0 < gS) (hgK : 0 < gK) (hgJ : 0 < gJ) (hsum : gS + gK + gJ = 1) :
    Real.log ((2 + vertexBranchRatio p_SJ p_K) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p'))) ≤
      triVertexMaxKL p_SJ p_K p' gS gK gJ := by
  have hr_pos : 0 < vertexBranchRatio p_SJ p_K := vertexBranchRatio_pos hSJ0 hSJ1 hK0 hK1
  have hSJ : 0 < p_SJ * (1 - p_SJ) := mul_pos hSJ0 (sub_pos.mpr hSJ1)
  have hK : 0 < p_K * (1 - p_K) := mul_pos hK0 (sub_pos.mpr hK1)
  have hp' : 0 < p' * (1 - p') := mul_pos hp'0 (sub_pos.mpr hp'1)
  set r := vertexBranchRatio p_SJ p_K
  set M := max (1 / gS) (max (r / gK) (1 / gJ))
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos one_pos hgS) (le_max_left _ _)
  have hS_le : 1 / gS ≤ M := le_max_left _ _
  have hK_le : r / gK ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hJ_le : 1 / gJ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_ge : 2 + r ≤ M := by
    have h1 : 1 ≤ M * gS := (div_le_iff₀ hgS).mp hS_le
    have h2 : r ≤ M * gK := (div_le_iff₀ hgK).mp hK_le
    have h3 : 1 ≤ M * gJ := (div_le_iff₀ hgJ).mp hJ_le
    have hadd : 2 + r ≤ M * (gS + gK + gJ) := by linarith
    rwa [hsum, mul_one] at hadd
  have hle_M :
      (2 + r) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) ≤
        M * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) := by
    apply div_le_div_of_nonneg_right _ hp'.le
    exact mul_le_mul_of_nonneg_right hM_ge hSJ.le
  have hlog_le :
      Real.log ((2 + r) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p'))) ≤
        Real.log (M * (p_SJ * (1 - p_SJ)) / (p' * (1 - p'))) :=
    Real.log_le_log (by positivity) hle_M
  refine hlog_le.trans ?_
  unfold triVertexMaxKL
  have hM_eq : M = 1 / gS ∨ M = r / gK ∨ M = 1 / gJ := by
    rcases max_choice (1 / gS) (max (r / gK) (1 / gJ)) with h | h
    · exact Or.inl h
    · rcases max_choice (r / gK) (1 / gJ) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  rcases hM_eq with h | h | h
  · rw [h]
    have heq : (1 / gS) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) =
        (p_SJ * (1 - p_SJ)) / (p' * (1 - p') * gS) := by field_simp [hgS.ne', hp'.ne']
    rw [heq]
    exact le_max_left _ _
  · rw [h]
    have heq : (r / gK) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) =
        (p_K * (1 - p_K)) / (p' * (1 - p') * gK) := by
      dsimp only [r, vertexBranchRatio]
      field_simp [hgK.ne', hp'.ne', hSJ.ne']
    rw [heq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [h]
    have heq : (1 / gJ) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) =
        (p_SJ * (1 - p_SJ)) / (p' * (1 - p') * gJ) := by field_simp [hgJ.ne', hp'.ne']
    rw [heq]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Fundamental single-point lower bound on the 2D critical triangle:
for *every* single candidate grammar `(p', gS, gK, gJ)` with `1/2 ≤ p_SJ ≤ p' < 1`,
the worst-case per-leaf KL divergence to the critical vertices is at least
`log (2 + r) > log 2 > 0` nats/leaf. In contrast, the Rao–Blackwellized mixture
`rbWeight` (`SimplexMixture.rbWeight_regret_le`) achieves `0` nats/leaf linear
redundancy uniformly over the entire 3D simplex and every unknown gap `δ`. -/
theorem triVertexMaxKL_ge_log_two_add_ratio {p_SJ p_K p' gS gK gJ : ℝ}
    (hSJ_half : 1 / 2 ≤ p_SJ) (hSJ_p' : p_SJ ≤ p') (hp'1 : p' < 1)
    (hK0 : 0 < p_K) (hK1 : p_K < 1)
    (hgS : 0 < gS) (hgK : 0 < gK) (hgJ : 0 < gJ) (hsum : gS + gK + gJ = 1) :
    Real.log (2 + vertexBranchRatio p_SJ p_K) ≤ triVertexMaxKL p_SJ p_K p' gS gK gJ := by
  have hSJ0 : 0 < p_SJ := by linarith
  have hSJ1 : p_SJ < 1 := lt_of_le_of_lt hSJ_p' hp'1
  have hp'0 : 0 < p' := by linarith
  have hr_pos : 0 < vertexBranchRatio p_SJ p_K := vertexBranchRatio_pos hSJ0 hSJ1 hK0 hK1
  have hp'_le : p' * (1 - p') ≤ p_SJ * (1 - p_SJ) := by
    rcases hSJ_p'.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (p_mul_one_sub_strictAnti hSJ_half hlt).le
  have hp'_pos : 0 < p' * (1 - p') := mul_pos hp'0 (sub_pos.mpr hp'1)
  have hge1 : 1 ≤ (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) :=
    (one_le_div hp'_pos).mpr hp'_le
  have hmul : 2 + vertexBranchRatio p_SJ p_K ≤
      (2 + vertexBranchRatio p_SJ p_K) * (p_SJ * (1 - p_SJ)) / (p' * (1 - p')) := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right (by linarith) hge1
  exact (Real.log_le_log (by linarith) hmul).trans
    (triVertexMaxKL_ge_centroid hSJ0 hSJ1 hK0 hK1 hp'0 hp'1 hgS hgK hgJ hsum)

end Hstar.Diffusion.Quadratic
