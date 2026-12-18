module

import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Hstar.Diffusion.Quadratic.Mass
public import Hstar.Diffusion.Quadratic.LimitEntropy

/-!
# Mean complexity, finite Shannon entropy, and universal-prior obstructions

Proves that any subprobability distribution on a space with at-most-exponential
complexity shells has finite Shannon entropy whenever its mean complexity is
finite. At the infinite-entropy critical boundary, mean complexity therefore
diverges and no exponential shell-mass decay can hold. Also proves that no
finite-entropy distribution can dominate a universal `c / (n * (log n)^2)` prior
along any infinite injection.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

section MeanSizeEntropy

variable {X : Type}

/-- On any space covered by finite shells `S n` of at most exponential cardinality
`|S n| ≤ C * exp (β * n)`, finite mean complexity `E_m[d] < ∞` implies finite Shannon entropy. -/
theorem finiteEntropy_of_finite_meanSize {m : X → ℝ}
    (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1) (hms : Summable m)
    (d : X → ℕ) (S : ℕ → Finset X) (hcov : ∀ x, x ∈ S (d x))
    {C β : ℝ} (hC : 1 ≤ C)
    (hcard : ∀ n, ((S n).card : ℝ) ≤ C * Real.exp (β * (n : ℝ)))
    (hmean : Summable (fun x => m x * (d x : ℝ))) :
    FiniteEntropy m := by
  classical
  have hC_pos : 0 < C := by linarith
  let q : X → ℝ := fun x => C⁻¹ * Real.exp (-(β + 1) * (d x : ℝ))
  have hq_pos : ∀ x, 0 < q x := fun x => mul_pos (inv_pos.mpr hC_pos) (Real.exp_pos _)
  let S' : ℕ → Finset X := fun n => (S n).filter (fun x => d x = n)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (0 : ℕ)) : Set ℕ) S' := by simp
  have hdisj_all : ∀ i j, i ≠ j → Disjoint (S' i) (S' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  have hq_sum : Summable q := by
    have hgeom : Summable (fun n : ℕ => Real.exp (-1 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    apply summable_of_sum_le (c := ∑' n : ℕ, Real.exp (-1 : ℝ) ^ n) (fun x => (hq_pos x).le)
    intro F
    let N := F.sup d + 1
    have hsub : F ⊆ (Finset.range N).biUnion S' := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨d x, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx)), ?_⟩
      exact Finset.mem_filter.mpr ⟨hcov x, rfl⟩
    calc
      ∑ x ∈ F, q x ≤ ∑ x ∈ (Finset.range N).biUnion S', q x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (hq_pos x).le
      _ = ∑ n ∈ Finset.range N, ∑ x ∈ S' n, q x :=
        Finset.sum_biUnion fun i _ j _ hij => hdisj_all i j hij
      _ ≤ ∑ n ∈ Finset.range N, Real.exp (-1 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hconst : ∀ x ∈ S' n, q x = C⁻¹ * Real.exp (-(β + 1) * (n : ℝ)) := by
          intro x hx
          have hdx : d x = n := (Finset.mem_filter.mp hx).2
          simp [q, hdx]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard' : ((S' n).card : ℝ) ≤ C * Real.exp (β * (n : ℝ)) :=
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hcard n)
        calc
          ((S' n).card : ℝ) * (C⁻¹ * Real.exp (-(β + 1) * (n : ℝ)))
            ≤ (C * Real.exp (β * (n : ℝ))) * (C⁻¹ * Real.exp (-(β + 1) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard' (mul_nonneg (inv_nonneg.mpr hC_pos.le) (Real.exp_pos _).le)
          _ = (C * C⁻¹) * (Real.exp (β * (n : ℝ)) * Real.exp (-(β + 1) * (n : ℝ))) := by ring
          _ = Real.exp (-(n : ℝ)) := by
              rw [mul_inv_cancel₀ hC_pos.ne', one_mul, ← Real.exp_add]
              congr 1; ring
          _ = Real.exp (-1 : ℝ) ^ n := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ∑' n : ℕ, Real.exp (-1 : ℝ) ^ n :=
        Summable.sum_le_tsum (Finset.range N) (fun _ _ => pow_nonneg (Real.exp_pos _).le _) hgeom
  have hpoint : ∀ x, m x * -Real.log (m x) ≤
      Real.log C * m x + (β + 1) * (m x * (d x : ℝ)) + q x := by
    intro x
    by_cases hmx : m x = 0
    · simp only [hmx, zero_mul, mul_zero, add_zero, zero_add]
      exact (hq_pos x).le
    · have hmx_pos : 0 < m x := lt_of_le_of_ne (hm0 x) (Ne.symm hmx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos x) hmx_pos)
      rw [Real.log_div (hq_pos x).ne' hmx_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hmx_pos.le
      have hqlog : Real.log (q x) = -Real.log C - (β + 1) * (d x : ℝ) := by
        dsimp [q]
        rw [Real.log_mul (inv_pos.mpr hC_pos).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
        ring
      have hdiv : m x * (q x / m x - 1) = q x - m x := by
        field_simp [hmx_pos.ne']
      rw [hqlog, hdiv] at hmul
      linarith [hm0 x]
  have hrhs : Summable (fun x => Real.log C * m x + (β + 1) * (m x * (d x : ℝ)) + q x) :=
    ((hms.mul_left _).add (hmean.mul_left _)).add hq_sum
  exact Summable.of_nonneg_of_le
    (fun x => mul_nonneg (hm0 x) (neg_nonneg.mpr (Real.log_nonpos (hm0 x) (hm1 x))))
    hpoint hrhs

/-- Exponential tail decay of shell masses implies finite mean complexity. -/
theorem summable_meanSize_of_exp_tail {m : X → ℝ} (hm0 : ∀ x, 0 ≤ m x)
    (d : X → ℕ) (S : ℕ → Finset X) (hcov : ∀ x, x ∈ S (d x))
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (htail : ∀ n, ∑ x ∈ (S n).filter (fun x => d x = n), m x ≤ C * r ^ n) :
    Summable (fun x => m x * (d x : ℝ)) := by
  classical
  have hC0 : 0 ≤ C := by
    have h0 := htail 0
    simp only [pow_zero, mul_one] at h0
    exact (Finset.sum_nonneg fun x _ => hm0 x).trans h0
  have hgeom : Summable (fun n : ℕ => C * ((n : ℝ) * r ^ n)) := by
    have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left C
  let S' : ℕ → Finset X := fun n => (S n).filter (fun x => d x = n)
  have hdisj_all : ∀ i j, i ≠ j → Disjoint (S' i) (S' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
  apply summable_of_sum_le (c := ∑' n : ℕ, C * ((n : ℝ) * r ^ n))
    (fun x => mul_nonneg (hm0 x) (Nat.cast_nonneg _))
  intro F
  let N := F.sup d + 1
  have hsub : F ⊆ (Finset.range N).biUnion S' := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨d x, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx)),
      Finset.mem_filter.mpr ⟨hcov x, rfl⟩⟩
  calc
    ∑ x ∈ F, m x * (d x : ℝ) ≤ ∑ x ∈ (Finset.range N).biUnion S', m x * (d x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (hm0 x) (Nat.cast_nonneg _)
    _ = ∑ n ∈ Finset.range N, ∑ x ∈ S' n, m x * (d x : ℝ) :=
      Finset.sum_biUnion fun i _ j _ hij => hdisj_all i j hij
    _ ≤ ∑ n ∈ Finset.range N, C * ((n : ℝ) * r ^ n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hcongr : ∑ x ∈ S' n, m x * (d x : ℝ) = (∑ x ∈ S' n, m x) * (n : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr]
      calc
        (∑ x ∈ S' n, m x) * (n : ℝ) ≤ (C * r ^ n) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (htail n) (Nat.cast_nonneg n)
        _ = C * ((n : ℝ) * r ^ n) := by ring
    _ ≤ ∑' n : ℕ, C * ((n : ℝ) * r ^ n) :=
      Summable.sum_le_tsum (Finset.range N)
        (fun n _ => mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n))) hgeom

end MeanSizeEntropy

section AlgebraShells

variable {A B X : Type}

private theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h1 : catalan n ≤ Nat.centralBinom n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_self _ _
  exact h1.trans (Nat.centralBinom_le_four_pow n)

private theorem algebra_shell_card_nat [Fintype A] [Fintype B]
    (M : Algebra A B X) (hg : Generated M)
    (S : ℕ → Finset X) (hmem : ∀ n x, x ∈ S n ↔ minSize M hg x = n) :
    ∀ n, (S n).card ≤ catalan (n - 1) * (Fintype.card A + 1) ^ n * (Fintype.card B + 1) ^ (n - 1) := by
  classical
  let a := Fintype.card A + 1
  let b := Fintype.card B + 1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have hempty : S 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h0 : minSize M hg x = 0 := (hmem 0 x).mp hx
        have hpos : 0 < minSize M hg x := (Nat.find_spec (hg x)).pos M
        omega
      simp [hempty]
    | succ k =>
      cases k with
      | zero =>
        have hsub : S 1 ⊆ Finset.univ.image M.gen := by
          intro x hx
          have hms : minSize M hg x = 1 := (hmem 1 x).mp hx
          have hbld : Builds M x (minSize M hg x) := Nat.find_spec (hg x)
          generalize hr : minSize M hg x = r at hbld hms
          cases hbld with
          | gen g => exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
          | @op _ _ _ i j hx' hy' =>
            have := hx'.pos M; have := hy'.pos M; omega
        calc
          (S 1).card ≤ (Finset.univ.image M.gen).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset A).card := Finset.card_image_le
          _ ≤ catalan 0 * a ^ 1 * b ^ 0 := by simp [catalan_zero, a]
      | succ m =>
        let F : ℕ × ℕ → Finset X := fun ij =>
          (Finset.univ ×ˢ (S (ij.1 + 1) ×ˢ S (ij.2 + 1))).image fun ⟨op, x, y⟩ => M.op op x y
        have hsub : S (m + 2) ⊆ (Finset.antidiagonal m).biUnion F := by
          intro z hz
          have hms : minSize M hg z = m + 2 := (hmem (m + 2) z).mp hz
          have hbld : Builds M z (minSize M hg z) := Nat.find_spec (hg z)
          generalize hr : minSize M hg z = r at hbld hms
          cases hbld with
          | gen => omega
          | @op op x y i j hx hy =>
            have hi_pos : 1 ≤ i := hx.pos M
            have hj_pos : 1 ≤ j := hy.pos M
            have hmx : minSize M hg x = i := by
              apply le_antisymm
              · exact Nat.find_min' (hg x) hx
              · by_contra hlt
                have hlt' : minSize M hg x < i := lt_of_not_ge hlt
                have hle : minSize M hg (M.op op x y) ≤ minSize M hg x + j :=
                  Nat.find_min' (hg _) (.op op (Nat.find_spec (hg x)) hy)
                omega
            have hmy : minSize M hg y = j := by
              apply le_antisymm
              · exact Nat.find_min' (hg y) hy
              · by_contra hlt
                have hlt' : minSize M hg y < j := lt_of_not_ge hlt
                have hle : minSize M hg (M.op op x y) ≤ i + minSize M hg y :=
                  Nat.find_min' (hg _) (.op op hx (Nat.find_spec (hg y)))
                omega
            refine Finset.mem_biUnion.mpr ⟨(i - 1, j - 1),
              Finset.mem_antidiagonal.mpr (by omega),
              Finset.mem_image.mpr ⟨(op, x, y), ?_, rfl⟩⟩
            refine Finset.mem_product.mpr ⟨Finset.mem_univ op, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
            · exact (hmem _ x).mpr (by omega)
            · exact (hmem _ y).mpr (by omega)
        have hcard_le : (S (m + 2)).card ≤
            ∑ ij ∈ Finset.antidiagonal m, Fintype.card B * ((S (ij.1 + 1)).card * (S (ij.2 + 1)).card) := by
          calc
            (S (m + 2)).card
              ≤ ((Finset.antidiagonal m).biUnion F).card := Finset.card_le_card hsub
            _ ≤ ∑ ij ∈ Finset.antidiagonal m, (F ij).card := Finset.card_biUnion_le
            _ ≤ ∑ ij ∈ Finset.antidiagonal m,
                  Fintype.card B * ((S (ij.1 + 1)).card * (S (ij.2 + 1)).card) := by
                refine Finset.sum_le_sum fun ij _ => ?_
                exact Finset.card_image_le.trans_eq (by simp [Finset.card_product])
        calc
          (S (m + 2)).card
            ≤ ∑ ij ∈ Finset.antidiagonal m,
                b * ((catalan ij.1 * a ^ (ij.1 + 1) * b ^ ij.1) *
                  (catalan ij.2 * a ^ (ij.2 + 1) * b ^ ij.2)) := by
              refine hcard_le.trans (Finset.sum_le_sum fun ⟨i, j⟩ hij => ?_)
              have hmem' := Finset.mem_antidiagonal.mp hij
              have h1 := ih (i + 1) (by omega)
              have h2 := ih (j + 1) (by omega)
              simp only [Nat.add_sub_cancel] at h1 h2
              exact Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul h1 h2)
          _ = (∑ ij ∈ Finset.antidiagonal m, catalan ij.1 * catalan ij.2) *
                a ^ (m + 2) * b ^ (m + 1) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
              have hmem' : i + j = m := Finset.mem_antidiagonal.mp hij
              have ha : a ^ (i + 1) * a ^ (j + 1) = a ^ (m + 2) := by
                rw [← pow_add]; congr 1; omega
              have hb : b * b ^ i * b ^ j = b ^ (m + 1) := by
                rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
              calc
                b * (catalan i * a ^ (i + 1) * b ^ i * (catalan j * a ^ (j + 1) * b ^ j))
                  = (catalan i * catalan j) * (a ^ (i + 1) * a ^ (j + 1)) * (b * b ^ i * b ^ j) := by ring
                _ = catalan i * catalan j * a ^ (m + 2) * b ^ (m + 1) := by rw [ha, hb]
          _ = catalan (m + 1) * a ^ (m + 2) * b ^ (m + 1) := by rw [catalan_succ']

/-- Cardinality of the exact-size shell `{x | minSize x = n}` on any finitely generated algebra
with finite signature grows at most exponentially in `n`. -/
theorem algebra_shell_card_le [Finite A] [Finite B] (M : Algebra A B X) (hg : Generated M) :
    ∃ (S : ℕ → Finset X), (∀ x, x ∈ S (minSize M hg x)) ∧
      ∃ (C β : ℝ), 1 ≤ C ∧ ∀ n, ((S n).card : ℝ) ≤ C * Real.exp (β * (n : ℝ)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let S : ℕ → Finset X := fun n => (ball_finite M n).toFinset.filter (fun x => minSize M hg x = n)
  have hmem : ∀ n x, x ∈ S n ↔ minSize M hg x = n := fun n x => by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ball_iff M hg]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have hcov : ∀ x, x ∈ S (minSize M hg x) := fun x => (hmem _ x).mpr rfl
  have hnat := algebra_shell_card_nat M hg S hmem
  let a := Fintype.card A + 1
  let b := Fintype.card B + 1
  refine ⟨S, hcov, 1, Real.log (4 * (a : ℝ) * (b : ℝ)), le_rfl, fun n => ?_⟩
  have hbase_pos : (0 : ℝ) < 4 * (a : ℝ) * (b : ℝ) := by positivity
  have hbound : ((S n).card : ℝ) ≤ (4 * (a : ℝ) * (b : ℝ)) ^ n := by
    have h1 : (S n).card ≤ 4 ^ (n - 1) * a ^ n * b ^ (n - 1) :=
      (hnat n).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (catalan_le_four_pow (n - 1))))
    have h2 : 4 ^ (n - 1) * a ^ n * b ^ (n - 1) ≤ (4 * a * b) ^ n := by
      rw [mul_pow, mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)) le_rfl)
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1))
    exact_mod_cast h1.trans h2
  calc
    ((S n).card : ℝ) ≤ (4 * (a : ℝ) * (b : ℝ)) ^ n := hbound
    _ = 1 * Real.exp (Real.log (4 * (a : ℝ) * (b : ℝ)) * (n : ℝ)) := by
        rw [one_mul, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hbase_pos]

/-- On any generated algebra with finite signature, finite mean minimal size implies
finite Shannon entropy. -/
theorem finiteEntropy_of_finite_meanSize_algebra [Finite A] [Finite B]
    (M : Algebra A B X) (hg : Generated M) {m : X → ℝ}
    (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1) (hms : Summable m)
    (hmean : Summable (fun x => m x * (minSize M hg x : ℝ))) :
    FiniteEntropy m := by
  obtain ⟨S, hcov, C, β, hC, hcard⟩ := algebra_shell_card_le M hg
  exact finiteEntropy_of_finite_meanSize hm0 hm1 hms (minSize M hg) S hcov hC hcard hmean

/-- At the infinite-entropy critical boundary of any finite-signature generated algebra,
mean minimal complexity diverges. -/
theorem not_summable_meanSize_of_not_finiteEntropy [Finite A] [Finite B]
    (M : Algebra A B X) (hg : Generated M) {m : X → ℝ}
    (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1) (hms : Summable m)
    (hinf : ¬ FiniteEntropy m) :
    ¬ Summable (fun x => m x * (minSize M hg x : ℝ)) :=
  fun hmean => hinf (finiteEntropy_of_finite_meanSize_algebra M hg hm0 hm1 hms hmean)

/-- At the infinite-entropy critical boundary of any finite ground presentation, the limiting
distribution has infinite mean minimal size. -/
theorem Presentation.critical_meanSize_infinite [Finite A] [Finite B] [Infinite X]
    {G : Grammar A B} {M : Algebra A B X} (P : Presentation M)
    (h : Positive G) (hp : 2 * G.p = 1) :
    ¬ Summable (fun x => lowerMass G M x * (minSize M P.generated x : ℝ)) := by
  have ⟨_, hsum, hinf⟩ := P.critical_limit G h hp
  exact not_summable_meanSize_of_not_finiteEntropy M P.generated
    (lowerMass_nonneg G M)
    (fun x => le_of_tendsto (cut_tendsto G M x) (Eventually.of_forall fun n =>
      (cut_atom_le G M n x).trans (Law.mass_le_one _ _)))
    hsum.summable hinf

end AlgebraShells

section UniversalPriorObstruction

variable {X : Type}

private theorem neg_mul_log_mono_on {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (-1)) :
    a * -Real.log a ≤ b * -Real.log b := by
  have hb0 : 0 < b := ha0.trans_le hab
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hlog ha0.le
    have hdiv : a * (b / a - 1) = b - a := by field_simp [ha0.ne']
    rwa [hdiv] at this
  have hlogb : Real.log b ≤ -1 := by
    have := Real.log_le_log hb0 hb
    rwa [Real.log_exp] at this
  nlinarith

private theorem not_summable_one_div_nat_mul_log :
    ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log (n : ℝ))) := by
  intro hsum
  have hnonneg : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_nonneg h1))
  have hshift : Summable (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 2).mpr hsum
  have hanti : ∀ ⦃i j : ℕ⦄, 0 < i → i ≤ j →
      1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) ≤
      1 / (((i + 2 : ℕ) : ℝ) * Real.log ((i + 2 : ℕ) : ℝ)) := by
    intro i j _ hij
    have hi : (2 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 i
    have hj : ((i + 2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 2
    have hlogi : 0 < Real.log ((i + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hlogi)
      (mul_le_mul hj (Real.log_le_log (by linarith) hj) hlogi.le (by linarith))
  have hcond := (summable_condensed_iff_of_nonneg (fun n => hnonneg (n + 2)) hanti).mpr hshift
  have hge : ∀ k : ℕ, 1 ≤ k →
      (1 / (4 * Real.log 2)) * (1 / (k : ℝ)) ≤
        (2 : ℝ) ^ k * (1 / (((2 ^ k + 2 : ℕ) : ℝ) * Real.log ((2 ^ k + 2 : ℕ) : ℝ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast this
    have hcast : ((2 ^ k + 2 : ℕ) : ℝ) = (2 : ℝ) ^ k + 2 := by push_cast; rfl
    have hle1 : (2 : ℝ) ^ k + 2 ≤ 2 * (2 : ℝ) ^ k := by linarith
    have hle2 : (2 : ℝ) ^ k + 2 ≤ (2 : ℝ) ^ (2 * k) := by
      have : 2 ^ k + 2 ≤ 2 ^ (k + 1) := by
        have : 2 ≤ 2 ^ k := by exact_mod_cast h2k_ge
        rw [pow_succ]; omega
      have : 2 ^ (k + 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast le_trans ‹_› ‹_›
    have hlog_le : Real.log ((2 : ℝ) ^ k + 2) ≤ (2 * (k : ℝ)) * Real.log 2 := by
      calc
        Real.log ((2 : ℝ) ^ k + 2) ≤ Real.log ((2 : ℝ) ^ (2 * k)) :=
          Real.log_le_log (by positivity) hle2
        _ = ((2 * k : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
        _ = 2 * (k : ℝ) * Real.log 2 := by push_cast; ring
    have hlog_pos : 0 < Real.log ((2 : ℝ) ^ k + 2) := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hcast]
    have hden_le : ((2 : ℝ) ^ k + 2) * Real.log ((2 : ℝ) ^ k + 2) ≤
        (2 * (2 : ℝ) ^ k) * (2 * (k : ℝ) * Real.log 2) :=
      mul_le_mul hle1 hlog_le hlog_pos.le (by positivity)
    have hden_pos : 0 < ((2 : ℝ) ^ k + 2) * Real.log ((2 : ℝ) ^ k + 2) := by positivity
    calc
      (1 / (4 * Real.log 2)) * (1 / (k : ℝ))
        = (2 : ℝ) ^ k / ((2 * (2 : ℝ) ^ k) * (2 * (k : ℝ) * Real.log 2)) := by
            field_simp [h2k_pos.ne', hk_pos.ne', hlog2_pos.ne']; ring
      _ ≤ (2 : ℝ) ^ k / (((2 : ℝ) ^ k + 2) * Real.log ((2 : ℝ) ^ k + 2)) :=
            div_le_div_of_nonneg_left h2k_pos.le hden_pos hden_le
      _ = (2 : ℝ) ^ k * (1 / (((2 : ℝ) ^ k + 2) * Real.log ((2 : ℝ) ^ k + 2))) := by
            rw [mul_one_div]
  have hharm : Summable (fun k : ℕ => (1 / (4 * Real.log 2)) * (1 / ((k + 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => hge (k + 1) (Nat.succ_pos k)) ((summable_nat_add_iff 1).mpr hcond)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hharm' : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have := hharm.mul_left (4 * Real.log 2)
    refine this.congr fun k => ?_
    field_simp [hlog2_pos.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm')

/-- No finite-entropy probability law can dominate a universal `c / (n * (log n)^2)` prior
along any infinite injection `f : ℕ → X`. Tightness with infinite Shannon entropy (the
critical regime) is therefore necessary for Kolmogorov/Solomonoff universality. -/
theorem finiteEntropy_not_dominate_universal {m : X → ℝ}
    (hms : Summable m)
    (hfin : FiniteEntropy m) (f : ℕ → X) (hf : Function.Injective f)
    {c : ℝ} (hc : 0 < c) :
    ¬ (∀ n : ℕ, 3 ≤ n → c / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ m (f n)) := by
  intro hdom
  have hcomp_m : Summable (fun n => m (f n)) := hms.comp_injective hf
  have hcomp_ent : Summable (fun n => m (f n) * -Real.log (m (f n))) := hfin.comp_injective hf
  have htend : Tendsto (fun n => m (f n)) atTop (𝓝 0) := hcomp_m.tendsto_atTop_zero
  have hev_small : ∀ᶠ n : ℕ in atTop, m (f n) ≤ Real.exp (-1) :=
    ((tendsto_order.mp htend).2 (Real.exp (-1)) (Real.exp_pos _)).mono fun _ h => h.le
  have hev_log : ∀ᶠ n : ℕ in atTop, max 1 c ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 c)
  have hev_n : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_small.and (hev_log.and hev_n))
  have hbound : ∀ n, N ≤ n →
      c / ((n : ℝ) * Real.log (n : ℝ)) ≤ m (f n) * -Real.log (m (f n)) := by
    intro n hn
    obtain ⟨hsmall, hlog_max, hn3⟩ := hN n hn
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left 1 c).trans hlog_max
    have hclog : c ≤ (Real.log (n : ℝ)) ^ 2 := by
      have : c ≤ Real.log (n : ℝ) := (le_max_right 1 c).trans hlog_max
      nlinarith
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    let q : ℝ := c / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ m (f n) := hdom n hn3
    have hmono := neg_mul_log_mono_on hq_pos hq_le hsmall
    have hq_log : Real.log (n : ℝ) ≤ -Real.log q := by
      dsimp [q]
      rw [Real.log_div hc.ne' (by positivity), Real.log_mul hn_pos.ne' (by positivity),
        Real.log_pow]
      have hlogc : Real.log c ≤ Real.log ((Real.log (n : ℝ)) ^ 2) :=
        Real.log_le_log hc hclog
      have hlog_sq : Real.log ((Real.log (n : ℝ)) ^ 2) = 2 * Real.log (Real.log (n : ℝ)) := by
        rw [Real.log_pow]; push_cast; rfl
      push_cast
      linarith
    calc
      c / ((n : ℝ) * Real.log (n : ℝ))
        = q * Real.log (n : ℝ) := by
            dsimp [q]; field_simp [hn_pos.ne', hlog_pos.ne']
      _ ≤ q * -Real.log q := mul_le_mul_of_nonneg_left hq_log hq_pos.le
      _ ≤ m (f n) * -Real.log (m (f n)) := hmono
  have hsum_shift : Summable (fun k : ℕ => c / (((k + N : ℕ) : ℝ) * Real.log ((k + N : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases h0 : k + N = 0
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          exact div_nonneg hc.le (mul_nonneg (by positivity) (Real.log_nonneg h1)))
      (fun k => hbound (k + N) (Nat.le_add_left N k))
      ((summable_nat_add_iff N).mpr hcomp_ent)
  have hsum_all : Summable (fun n : ℕ => c / ((n : ℝ) * Real.log (n : ℝ))) :=
    (summable_nat_add_iff N).mp hsum_shift
  have hsum_one : Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log (n : ℝ))) := by
    refine (hsum_all.mul_left c⁻¹).congr fun n => ?_
    field_simp [hc.ne']
  exact not_summable_one_div_nat_mul_log hsum_one

end UniversalPriorObstruction

end Hstar.Diffusion.Quadratic
