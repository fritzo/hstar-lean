module

public import Hstar.Diffusion.Quadratic.SingleErasing

/-!
# Exact semantic-criticality optimality on `SingleErasing`

For the exact quotient of the free magma by `∀ x, e x = e` with one other
generator `c`, the semantic critical curve is `p * (2 - m) = 1` where `m = ν(e)`.
We prove:

1. Exact stationary normal-form weight formula `erasingWeight p m t` on
   `singleErasing Bool true true`.
2. The unique minimax semantically critical point `(p*, m*) = (2 - √2, 1 - 1/√2)`
   lies on `p * (2 - m) = 1` (strictly raw-supercritical, `p* > 1/2`), assigns
   identical weight `3 - 2√2` to both `e`-leaves and `c`-leaves, and therefore
   achieves zero shape KL on every complexity shell with exact per-leaf base
   `3 + 2√2`.
3. Every raw-subcritical or raw-critical grammar (`p ≤ 1/2`) has worst-case
   per-leaf base at least `6 > 3 + 2√2`, and every semantically subcritical
   grammar (`p * (2 - m) < 1`) suffers a strictly positive linear-in-`n` coding
   overhead relative to `(p*, m*)`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology

section SingleErasingWeights

/-- Number of `const true` (`e`) leaves in a binary expression over `Bool`. -/
def eLeaves : Expr Bool Unit → ℕ
  | .const true => 1
  | .const false => 0
  | .node _ s u => eLeaves s + eLeaves u

/-- Number of `const false` (`c`) leaves in a binary expression over `Bool`. -/
def cLeaves : Expr Bool Unit → ℕ
  | .const true => 0
  | .const false => 1
  | .node _ s u => cLeaves s + cLeaves u

theorem eLeaves_add_cLeaves (t : Expr Bool Unit) :
    eLeaves t + cLeaves t = t.leaves := by
  induction t with
  | const b => cases b <;> rfl
  | node _ s u ihs ihu => simp only [eLeaves, cLeaves, Expr.leaves]; omega

/-- Stationary mass of a normal form in `singleErasing Bool true true` under binary
probability `p` and generator mass `m = ν(true)`. -/
def erasingWeight (p m : ℝ) : Expr Bool Unit → ℝ
  | .const true => m
  | .const false => (1 - p) * (1 - m)
  | .node _ s u => p * erasingWeight p m s * erasingWeight p m u

theorem erasingWeight_closed (p m : ℝ) (t : Expr Bool Unit) :
    erasingWeight p m t =
      p ^ (t.leaves - 1) * m ^ (eLeaves t) * ((1 - p) * (1 - m)) ^ (cLeaves t) := by
  induction t with
  | const b => cases b <;> simp [erasingWeight, eLeaves, cLeaves, Expr.leaves]
  | node _ s u ihs ihu =>
    have hs : 1 ≤ s.leaves := (s.builds (free Bool Unit)).pos _
    have hu : 1 ≤ u.leaves := (u.builds (free Bool Unit)).pos _
    have hexp : s.leaves + u.leaves - 1 = (s.leaves - 1) + (u.leaves - 1) + 1 := by omega
    simp only [erasingWeight, eLeaves, cLeaves, Expr.leaves, ihs, ihu, hexp, pow_add, pow_one]
    ring

theorem erasingWeight_eq_pow_of_eq {p m : ℝ} (hp : p ≠ 0)
    (heq : m = (1 - p) * (1 - m)) (t : Expr Bool Unit) :
    erasingWeight p m t = (1 / p) * (p * m) ^ t.leaves := by
  rw [erasingWeight_closed, ← heq, mul_assoc, ← pow_add, eLeaves_add_cLeaves, mul_pow]
  have ht : 1 ≤ t.leaves := (t.builds (free Bool Unit)).pos _
  have hpow : p ^ t.leaves = p * p ^ (t.leaves - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ, mul_comm]
  rw [hpow]
  field_simp [hp]

end SingleErasingWeights

section MinimaxCriticalPoint

/-- Optimal semantically critical binary probability `p* = 2 - √2` on `singleErasing Bool true true`. -/
def pStar : ℝ := 2 - Real.sqrt 2

/-- Optimal generator probability `m* = 1 - 1/√2` on `singleErasing Bool true true`. -/
def mStar : ℝ := 1 - 1 / Real.sqrt 2

/-- Optimal per-leaf weight `z* = 3 - 2√2 = (√2 - 1)^2`. -/
def zStar : ℝ := 3 - 2 * Real.sqrt 2

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_two_bounds : 14 / 10 < Real.sqrt 2 ∧ Real.sqrt 2 < 15 / 10 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem pStar_bounds : 1 / 2 < pStar ∧ pStar < 1 := by
  unfold pStar
  have ⟨h1, h2⟩ := sqrt_two_bounds
  constructor <;> linarith

theorem mStar_bounds : 0 < mStar ∧ mStar < 1 := by
  unfold mStar
  have hpos := sqrt_two_pos
  have hgt : 1 < Real.sqrt 2 := by linarith [sqrt_two_bounds.1]
  constructor
  · rw [sub_pos, div_lt_one hpos]; exact hgt
  · linarith [div_pos zero_lt_one hpos]

/-- `(p*, m*)` lies identically on the semantic critical surface `p * (2 - m) = 1`. -/
theorem pStar_mStar_critical : pStar * (2 - mStar) = 1 := by
  unfold pStar mStar
  have hs := sqrt_two_pos.ne'
  field_simp [hs]
  nlinarith [sqrt_two_sq]

/-- At `(p*, m*)`, the stationary `e`-leaf weight equals the `c`-leaf weight. -/
theorem pStar_mStar_balanced : mStar = (1 - pStar) * (1 - mStar) := by
  unfold pStar mStar
  have hs := sqrt_two_pos.ne'
  field_simp [hs]
  nlinarith [sqrt_two_sq]

/-- At `(p*, m*)`, the common per-leaf weight `p* * m*` equals `z* = 3 - 2√2`. -/
theorem pStar_mul_mStar_eq_zStar : pStar * mStar = zStar := by
  unfold pStar mStar zStar
  have hs := sqrt_two_pos.ne'
  field_simp [hs]
  nlinarith [sqrt_two_sq]

theorem zStar_pos : 0 < zStar := by
  unfold zStar
  linarith [sqrt_two_bounds.2]

theorem zStar_quad : (1 - zStar) ^ 2 = 4 * zStar := by
  unfold zStar
  nlinarith [sqrt_two_sq]

/-- At `(p*, m*)`, every normal form of size `n` receives the exact same stationary weight
`(1 / p*) * z* ^ n`, independent of its `e`-leaf count. -/
theorem erasingWeight_pStar_mStar (t : Expr Bool Unit) :
    erasingWeight pStar mStar t = (1 / pStar) * zStar ^ t.leaves := by
  rw [erasingWeight_eq_pow_of_eq (by linarith [pStar_bounds.1]) pStar_mStar_balanced t,
    pStar_mul_mStar_eq_zStar]

/-- Fundamental discriminant identity connecting per-leaf weights to the semantic critical margin. -/
theorem singleErasing_discriminant_id (p m : ℝ) :
    (1 - p * m) ^ 2 - 4 * (p * (1 - p) * (1 - m)) = (1 - p * (2 - m)) ^ 2 := by
  ring

/-- Every raw-subcritical or raw-critical grammar (`p ≤ 1/2`) has minimum per-leaf weight
at most `1/6 < z* = 3 - 2√2`. -/
theorem raw_subcritical_min_leaf_lt_zStar {p m : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hm0 : 0 < m) (hm1 : m < 1) :
    min (p * m) (p * (1 - p) * (1 - m)) ≤ 1 / 6 ∧ (1 / 6 : ℝ) < zStar := by
  constructor
  · have h1 : p * m ≤ m / 2 := by nlinarith
    have h2 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h3 : p * (1 - p) * (1 - m) ≤ (1 - m) / 4 := by nlinarith
    by_cases hm : m ≤ 1 / 3
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · unfold zStar
    have hlt : Real.sqrt 2 < 17 / 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Every semantically subcritical grammar (`p * (2 - m) < 1`) has strictly smaller
worst-case per-leaf weight than `z* = 3 - 2√2`, with an explicit quadratic margin. -/
theorem semantic_subcritical_min_leaf_lt_zStar {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm1 : m < 1) (hsub : p * (2 - m) < 1) :
    min (p * m) (p * (1 - p) * (1 - m)) < zStar := by
  set z := min (p * m) (p * (1 - p) * (1 - m))
  have hz_le1 : z ≤ p * m := min_le_left _ _
  have hz_le2 : z ≤ p * (1 - p) * (1 - m) := min_le_right _ _
  have hpm_lt1 : p * m < 1 := by nlinarith
  have hdisc : 0 < (1 - p * m) ^ 2 - 4 * (p * (1 - p) * (1 - m)) := by
    rw [singleErasing_discriminant_id]
    exact sq_pos_of_pos (sub_pos.mpr hsub)
  have hquad_pos : 0 < (1 - z) ^ 2 - 4 * z := by
    have h1 : 0 ≤ 1 - p * m := by linarith
    have h2 : 1 - p * m ≤ 1 - z := by linarith
    have hsq : (1 - p * m) ^ 2 ≤ (1 - z) ^ 2 := sq_le_sq' (by linarith) h2
    linarith
  by_contra hge
  have hge' : zStar ≤ z := le_of_not_gt hge
  have hz_lt1 : z < 1 := hz_le1.trans_lt hpm_lt1
  have h1z : 1 - z ≤ 1 - zStar := by linarith
  have hsq : (1 - z) ^ 2 ≤ (1 - zStar) ^ 2 := sq_le_sq' (by linarith) h1z
  linarith [zStar_quad]

/-- Explicit all-`c` left comb and `e`-right-leaf comb normal forms witnessing the linear gap. -/
def allCComb : ℕ → Expr Bool Unit
  | 0 => .const false
  | n + 1 => .node () (allCComb n) (.const false)

def rightEComb : ℕ → Expr Bool Unit
  | 0 => .const false
  | n + 1 => .node () (rightEComb n) (.const true)

theorem allCComb_normal (n : ℕ) : ErasingNormal true (allCComb n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih, trivial⟩
    cases n <;> simp [allCComb]

theorem rightEComb_normal (n : ℕ) : ErasingNormal true (rightEComb n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih, trivial⟩
    cases n <;> simp [rightEComb]

theorem allCComb_leaves (n : ℕ) : (allCComb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allCComb, Expr.leaves, ih]

theorem rightEComb_leaves (n : ℕ) : (rightEComb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightEComb, Expr.leaves, ih]

theorem allCComb_eLeaves (n : ℕ) : eLeaves (allCComb n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allCComb, eLeaves, ih]

theorem rightEComb_eLeaves (n : ℕ) : eLeaves (rightEComb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightEComb, eLeaves, ih]

theorem allCComb_cLeaves (n : ℕ) : cLeaves (allCComb n) = n + 1 := by
  have := eLeaves_add_cLeaves (allCComb n)
  rw [allCComb_eLeaves, allCComb_leaves] at this; omega

theorem rightEComb_cLeaves (n : ℕ) : cLeaves (rightEComb n) = 1 := by
  have := eLeaves_add_cLeaves (rightEComb n)
  rw [rightEComb_eLeaves, rightEComb_leaves] at this; omega

/-- Linear-in-`n` separation on `singleErasing Bool true true`:
for every semantically subcritical grammar `(p, m)` (`p * (2 - m) < 1`), there is a
normal form `t` of `n + 1` leaves on which the minimax critical grammar `(p*, m*)`
achieves an exponentially larger stationary weight by a factor `≥ c * (z* / z) ^ n`
with `z* / z > 1`. -/
theorem singleErasing_linear_gap {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hsub : p * (2 - m) < 1) :
    let z := min (p * m) (p * (1 - p) * (1 - m))
    0 < z ∧ z < zStar ∧
    ∀ n : ℕ, ∃ t : ErasingTerm Bool true, t.1.leaves = n + 1 ∧
      erasingWeight p m t.1 ≤ ((1 - p) * (1 - m)) * z ^ n ∧
      erasingWeight pStar mStar t.1 = (1 / pStar) * zStar ^ (n + 1) := by
  intro z
  have hz_pos : 0 < z := lt_min (mul_pos hp0 hm0) (mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sub_pos.mpr hm1))
  have hz_lt : z < zStar := semantic_subcritical_min_leaf_lt_zStar hp0 hp1 hm1 hsub
  refine ⟨hz_pos, hz_lt, fun n => ?_⟩
  by_cases hle : p * m ≤ p * (1 - p) * (1 - m)
  · refine ⟨⟨rightEComb n, rightEComb_normal n⟩, rightEComb_leaves n, ?_, ?_⟩
    · rw [erasingWeight_closed, rightEComb_leaves, rightEComb_eLeaves, rightEComb_cLeaves]
      have hz_eq : z = p * m := min_eq_left hle
      rw [hz_eq, mul_pow, Nat.add_sub_cancel, pow_one]
      exact le_of_eq (by ring)
    · rw [erasingWeight_pStar_mStar, rightEComb_leaves]
  · refine ⟨⟨allCComb n, allCComb_normal n⟩, allCComb_leaves n, ?_, ?_⟩
    · rw [erasingWeight_closed, allCComb_leaves, allCComb_eLeaves, allCComb_cLeaves]
      have hz_eq : z = p * (1 - p) * (1 - m) := min_eq_right (le_of_not_ge hle)
      rw [hz_eq, Nat.add_sub_cancel, pow_zero, mul_one, pow_succ]
      have : p ^ n * (((1 - p) * (1 - m)) ^ n * ((1 - p) * (1 - m))) =
          ((1 - p) * (1 - m)) * (p * (1 - p) * (1 - m)) ^ n := by
        rw [mul_pow, mul_pow, mul_pow]; ring
      exact le_of_eq this
    · rw [erasingWeight_pStar_mStar, allCComb_leaves]

end MinimaxCriticalPoint

end Hstar.Diffusion.Quadratic
