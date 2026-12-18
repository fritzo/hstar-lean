module

public import Hstar.Diffusion.Quadratic.Upper
import Hstar.Diffusion.Quadratic.Mass
import Hstar.Diffusion.Quadratic.Quotient

/-!
# Knowledge-gap factorization across algebra quotients

Models the factorization `Free(SKJ) → SKJ / E_known → SKJ / H*` via an arbitrary
algebra homomorphism `q : Hom M N`. Proves:
- Exact entropy chain rule: `entropy u = entropy (u.map q) + condEntropyQuot u q`
  with `0 ≤ condEntropyQuot u q`, quantifying the entropy lost to unknown equations.
- Subcriticality monotonicity: `BoundedEntropy G M → BoundedEntropy G N`, so unknown
  equations can only expand the subcritical region outward.
- Pointwise surprisal monotonicity and the data-processing inequality for KL divergence:
  `klDiv (u.map q) (v.map q) ≤ klDiv u v`, showing that Bayesian KL regret on the
  unknown quotient `SKJ / H*` is always upper-bounded by KL regret on `SKJ / E_known`
  or `Free(SKJ)`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open scoped BigOperators

variable {A B X Y : Type}

/-- Fiber conditional entropy `H(X | q(X))` of a law `u` with respect to a quotient map `q`. -/
def condEntropyQuot (u : Law X) (q : X → Y) : ℝ :=
  u.expect fun x => -Real.log (u.mass x / (u.map q).mass (q x))

/-- Fiber conditional entropy is always nonnegative. -/
theorem condEntropyQuot_nonneg (u : Law X) (q : X → Y) :
    0 ≤ condEntropyQuot u q := by
  unfold condEntropyQuot
  rw [← u.expect_const 0]
  apply Law.mono_pos
  intro x hx
  have hqx : 0 < (u.map q).mass (q x) := lt_of_lt_of_le hx (u.mass_le_map q x)
  have hle : u.mass x / (u.map q).mass (q x) ≤ 1 :=
    (div_le_one hqx).mpr (u.mass_le_map q x)
  exact neg_nonneg.mpr (Real.log_nonpos (div_pos hx hqx).le hle)

/-- Exact chain rule across a quotient map: `H(u) = H(q_* u) + H(u | q)`. -/
theorem entropy_eq_map_add_condEntropyQuot (u : Law X) (q : X → Y) :
    entropy u = entropy (u.map q) + condEntropyQuot u q := by
  unfold entropy condEntropyQuot
  rw [Law.expect_map, ← Law.expect_add]
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (by rfl), hs s (by rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (u.mass_nonneg x).eq_or_lt with hz | hx
  · simp [← hz]
  · have hqx : 0 < (u.map q).mass (q x) := lt_of_lt_of_le hx (u.mass_le_map q x)
    rw [Real.log_div hx.ne' hqx.ne']
    ring

/-- Exact knowledge-gap entropy decomposition at evolution step `n`. -/
theorem entropy_evolve_gap (G : Grammar A B) {M : Algebra A B X} {N : Algebra A B Y}
    (q : Hom M N) (n : ℕ) :
    entropy (evolve G M n) =
      entropy (evolve G N n) + condEntropyQuot (evolve G M n) q.toFun := by
  rw [← map_evolve G q]
  exact entropy_eq_map_add_condEntropyQuot (evolve G M n) q.toFun

/-- Subcriticality (bounded entropy) is preserved by any quotient homomorphism:
unknown equations can only expand the subcritical region outward. -/
theorem BoundedEntropy.of_hom {G : Grammar A B} {M : Algebra A B X} {N : Algebra A B Y}
    (q : Hom M N) (h : BoundedEntropy G M) : BoundedEntropy G N := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n => (entropy_evolve_le G q n).trans (hC n)⟩

/-- Pointwise Bayesian surprisal never increases under a quotient map. -/
theorem surprisal_map_le (u : Law X) (q : X → Y) (x : X) (hx : 0 < u.mass x) :
    -Real.log ((u.map q).mass (q x)) ≤ -Real.log (u.mass x) :=
  neg_le_neg (Real.log_le_log hx (u.mass_le_map q x))

/-- Pointwise surprisal at evolution step `n` never increases under a homomorphism. -/
theorem surprisal_evolve_hom_le (G : Grammar A B) {M : Algebra A B X} {N : Algebra A B Y}
    (q : Hom M N) (n : ℕ) (x : X) (hx : 0 < (evolve G M n).mass x) :
    -Real.log ((evolve G N n).mass (q.toFun x)) ≤ -Real.log ((evolve G M n).mass x) := by
  rw [← map_evolve G q]
  exact surprisal_map_le (evolve G M n) q.toFun x hx

/-- KL divergence `D_KL(u ‖ v)` between two finite-support laws on `X`. -/
def klDiv (u v : Law X) : ℝ :=
  u.expect fun x => Real.log (u.mass x / v.mass x)

/-- Gibbs' inequality: `0 ≤ D_KL(u ‖ v)` whenever `u ≪ v`. -/
theorem klDiv_nonneg (u v : Law X) (h : ∀ x, 0 < u.mass x → 0 < v.mass x) :
    0 ≤ klDiv u v := by
  classical
  unfold klDiv
  obtain ⟨su, hsu⟩ := u.finite_sum
  obtain ⟨sv, hsv⟩ := v.finite_sum
  let s := su ∪ sv
  have hu : u.expect (fun x => Real.log (u.mass x / v.mass x)) =
      ∑ x ∈ s, u.mass x * Real.log (u.mass x / v.mass x) :=
    hsu s Finset.subset_union_left _
  rw [hu]
  have hterm : ∀ x ∈ s, u.mass x - v.mass x ≤ u.mass x * Real.log (u.mass x / v.mass x) := by
    intro x _
    rcases (u.mass_nonneg x).eq_or_lt with hz | hux
    · simp only [← hz, zero_mul, zero_sub]
      linarith [v.mass_nonneg x]
    · have hvx : 0 < v.mass x := h x hux
      have hratio : 0 < v.mass x / u.mass x := div_pos hvx hux
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hinv : Real.log (u.mass x / v.mass x) = -Real.log (v.mass x / u.mass x) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hux.le
      have halg : u.mass x * -(v.mass x / u.mass x - 1) = u.mass x - v.mass x := by
        field_simp [hux.ne']
        ring
      linarith
  have hsum_u : ∑ x ∈ s, u.mass x = 1 := by
    have := hsu s Finset.subset_union_left (fun _ => 1)
    simpa [u.expect_const] using this.symm
  have hsum_v : ∑ x ∈ s, v.mass x = 1 := by
    have := hsv s Finset.subset_union_right (fun _ => 1)
    simpa [v.expect_const] using this.symm
  calc
    (0 : ℝ) = ∑ x ∈ s, (u.mass x - v.mass x) := by
      rw [Finset.sum_sub_distrib, hsum_u, hsum_v, sub_self]
    _ ≤ ∑ x ∈ s, u.mass x * Real.log (u.mass x / v.mass x) :=
      Finset.sum_le_sum hterm

/-- Data-processing inequality for KL divergence across any quotient map `q : X → Y`:
`D_KL(q_* u ‖ q_* v) ≤ D_KL(u ‖ v)`. Thus Bayesian KL regret on the unknown quotient
`SKJ / H*` is always upper-bounded by KL regret on `SKJ / E_known` or `Free(SKJ)`. -/
theorem klDiv_map_le (u v : Law X) (q : X → Y) (h : ∀ x, 0 < u.mass x → 0 < v.mass x) :
    klDiv (u.map q) (v.map q) ≤ klDiv u v := by
  classical
  unfold klDiv
  rw [Law.expect_map]
  obtain ⟨su, hsu⟩ := u.finite_sum
  obtain ⟨sv, hsv⟩ := v.finite_sum
  let s := su ∪ sv
  rw [hsu s Finset.subset_union_left, hsu s Finset.subset_union_left]
  suffices hdiff :
      0 ≤ ∑ x ∈ s, u.mass x *
        (Real.log (u.mass x / v.mass x) -
          Real.log ((u.map q).mass (q x) / (v.map q).mass (q x))) by
    have hsplit :
        ∑ x ∈ s, u.mass x *
          (Real.log (u.mass x / v.mass x) -
            Real.log ((u.map q).mass (q x) / (v.map q).mass (q x))) =
        (∑ x ∈ s, u.mass x * Real.log (u.mass x / v.mass x)) -
          (∑ x ∈ s, u.mass x * Real.log ((u.map q).mass (q x) / (v.map q).mass (q x))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hterm : ∀ x ∈ s,
      u.mass x - v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x)) ≤
        u.mass x *
          (Real.log (u.mass x / v.mass x) -
            Real.log ((u.map q).mass (q x) / (v.map q).mass (q x))) := by
    intro x _
    rcases (u.mass_nonneg x).eq_or_lt with hz | hux
    · simp only [← hz, zero_mul, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (v.mass_nonneg x)
        (div_nonneg ((u.map q).mass_nonneg (q x)) ((v.map q).mass_nonneg (q x))))
    · have hvx : 0 < v.mass x := h x hux
      have huq : 0 < (u.map q).mass (q x) := lt_of_lt_of_le hux (u.mass_le_map q x)
      have hvq : 0 < (v.map q).mass (q x) := lt_of_lt_of_le hvx (v.mass_le_map q x)
      have ht_pos : 0 < (v.mass x * (u.map q).mass (q x)) / (u.mass x * (v.map q).mass (q x)) := by
        positivity
      have hlog := Real.log_le_sub_one_of_pos ht_pos
      have hlog_eq :
          Real.log (u.mass x / v.mass x) -
            Real.log ((u.map q).mass (q x) / (v.map q).mass (q x)) =
          -Real.log ((v.mass x * (u.map q).mass (q x)) / (u.mass x * (v.map q).mass (q x))) := by
        rw [Real.log_div hux.ne' hvx.ne', Real.log_div huq.ne' hvq.ne',
          Real.log_div (mul_pos hvx huq).ne' (mul_pos hux hvq).ne',
          Real.log_mul hvx.ne' huq.ne', Real.log_mul hux.ne' hvq.ne']
        ring
      rw [hlog_eq]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hux.le
      have halg :
          u.mass x * -((v.mass x * (u.map q).mass (q x)) / (u.mass x * (v.map q).mass (q x)) - 1) =
            u.mass x - v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x)) := by
        field_simp [hux.ne', hvq.ne']
        ring
      linarith
  have hsum_u : ∑ x ∈ s, u.mass x = 1 := by
    have := hsu s Finset.subset_union_left (fun _ => 1)
    simpa [u.expect_const] using this.symm
  have hsum_ratio :
      ∑ x ∈ s, v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x)) ≤ 1 := by
    have h1 :
        ∑ x ∈ s, v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x)) =
          (v.map q).expect (fun y => (u.map q).mass y / (v.map q).mass y) := by
      rw [Law.expect_map]
      exact (hsv s Finset.subset_union_right
        (fun x => (u.map q).mass (q x) / (v.map q).mass (q x))).symm
    rw [h1]
    obtain ⟨t, ht⟩ := (v.map q).finite_sum
    obtain ⟨tu, htu⟩ := (u.map q).finite_sum
    let r := t ∪ tu
    rw [ht r Finset.subset_union_left]
    have hle :
        ∑ y ∈ r, (v.map q).mass y * ((u.map q).mass y / (v.map q).mass y) ≤
          ∑ y ∈ r, (u.map q).mass y := by
      refine Finset.sum_le_sum fun y _ => ?_
      rcases ((v.map q).mass_nonneg y).eq_or_lt with hz | hvy
      · simp [← hz, (u.map q).mass_nonneg y]
      · rw [mul_div_cancel₀ _ hvy.ne']
    have htu_one : ∑ y ∈ r, (u.map q).mass y = 1 := by
      have := htu r Finset.subset_union_right (fun _ => 1)
      simpa [(u.map q).expect_const] using this.symm
    linarith
  calc
    (0 : ℝ) ≤ (∑ x ∈ s, u.mass x) -
        (∑ x ∈ s, v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x))) := by
      linarith
    _ = ∑ x ∈ s, (u.mass x - v.mass x * ((u.map q).mass (q x) / (v.map q).mass (q x))) := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ s, u.mass x *
        (Real.log (u.mass x / v.mass x) -
          Real.log ((u.map q).mass (q x) / (v.map q).mass (q x))) :=
      Finset.sum_le_sum hterm

/-- KL divergence between two grammars' evolution laws contracts under any homomorphism. -/
theorem klDiv_evolve_hom_le (G₁ G₂ : Grammar A B) {M : Algebra A B X} {N : Algebra A B Y}
    (q : Hom M N) (n : ℕ)
    (h : ∀ x, 0 < (evolve G₁ M n).mass x → 0 < (evolve G₂ M n).mass x) :
    klDiv (evolve G₁ N n) (evolve G₂ N n) ≤ klDiv (evolve G₁ M n) (evolve G₂ M n) := by
  rw [← map_evolve G₁ q, ← map_evolve G₂ q]
  exact klDiv_map_le (evolve G₁ M n) (evolve G₂ M n) q.toFun h

end Hstar.Diffusion.Quadratic
