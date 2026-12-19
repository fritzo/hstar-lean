module

public import Hstar.Diffusion.Quadratic.SingleErasingRedundancy
import Hstar.Diffusion.Quadratic.Mass

/-!
# No-privileged-point negative theorem and circularity of single-point centroids

Establishes three non-circular structural results showing that criticality
narrows the parameter simplex down to the critical manifold, and no further
to a single canonical point:

1. **Raw-syntax mutual incomparability (`genKL_pos_of_ne`)**: for any two
   distinct interior generator laws `g₁ ≠ g₂` on `{S, K, J}`, the per-leaf KL
   divergence is strictly positive in *both* directions (`genKL g₁ g₂ > 0` and
   `genKL g₂ g₁ > 0`).
2. **Circularity / prior-dependence of centroids (`expectedGenKL_eq`,
   `every_interior_unique_centroid`)**: for any prior `π` over target generator
   laws, expected KL divergence decomposes as
   `expectedGenKL π g g' = expectedGenKL π g gbar_π + genKL gbar_π g'`.
   Consequently, *every* interior point `g₀` is the unique Bayesian KL-centroid
   for a prior supported on the basis vertices (`π = g₀`), so calling any
   single centroid "privileged" merely reads back an assumed prior.
3. **Quotient-level no-privileged-point theorem (`singleErasing_lowerMass_eq_erasingWeight`,
   `singleErasing_quotient_incomparable`)**: on the actual quotient algebra
   `singleErasing Bool true true` (`∀ x, e x = e`), for *every* pair of distinct
   critical grammars `G₁, G₂` (`m₁ < m₂`), `G₁` beats `G₂` exponentially on the
   semantic normal-form family `cTree n` while `G₂` beats `G₁` exponentially on
   the semantic normal-form family `eComb n`. Thus even after quotienting, no
   critical point dominates any other.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology
open scoped BigOperators

section GeneratorKL

/-- Per-leaf KL divergence `D_KL(g₁ ‖ g₂)` on the 3-generator simplex `{S, K, J}`. -/
def genKL (g₁ g₂ : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, g₁ a * Real.log (g₁ a / g₂ a)

/-- Strict Gibbs inequality: `D_KL(g₁ ‖ g₂) ≥ 0`, with `D_KL(g₁ ‖ g₂) > 0` whenever `g₁ ≠ g₂`. -/
theorem genKL_nonneg {g₁ g₂ : Fin 3 → ℝ}
    (h1 : ∀ a, 0 < g₁ a) (h2 : ∀ a, 0 < g₂ a)
    (hs1 : ∑ a : Fin 3, g₁ a = 1) (hs2 : ∑ a : Fin 3, g₂ a = 1) :
    0 ≤ genKL g₁ g₂ := by
  unfold genKL
  have hterm : ∀ a : Fin 3, g₁ a - g₂ a ≤ g₁ a * Real.log (g₁ a / g₂ a) := by
    intro a
    have hr : 0 < g₂ a / g₁ a := div_pos (h2 a) (h1 a)
    have hlog := Real.log_le_sub_one_of_pos hr
    have hinv : Real.log (g₁ a / g₂ a) = -Real.log (g₂ a / g₁ a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (h1 a).le
    have halg : g₁ a * -(g₂ a / g₁ a - 1) = g₁ a - g₂ a := by
      field_simp [(h1 a).ne']
      ring
    linarith
  calc
    (0 : ℝ) = ∑ a : Fin 3, (g₁ a - g₂ a) := by
      rw [Finset.sum_sub_distrib, hs1, hs2, sub_self]
    _ ≤ ∑ a : Fin 3, g₁ a * Real.log (g₁ a / g₂ a) :=
      Finset.sum_le_sum fun a _ => hterm a

/-- For any two distinct interior distributions `g₁ ≠ g₂` on `{S, K, J}`,
`D_KL(g₁ ‖ g₂) > 0`. In particular, no single grammar achieves sublinear regret
against any other grammar on raw syntax. -/
theorem genKL_pos_of_ne {g₁ g₂ : Fin 3 → ℝ}
    (h1 : ∀ a, 0 < g₁ a) (h2 : ∀ a, 0 < g₂ a)
    (hs1 : ∑ a : Fin 3, g₁ a = 1) (hs2 : ∑ a : Fin 3, g₂ a = 1)
    (hne : g₁ ≠ g₂) :
    0 < genKL g₁ g₂ := by
  have hex : ∃ a : Fin 3, g₁ a ≠ g₂ a := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨a₀, ha₀⟩ := hex
  unfold genKL
  have hterm : ∀ a : Fin 3, g₁ a - g₂ a ≤ g₁ a * Real.log (g₁ a / g₂ a) := by
    intro a
    have hr : 0 < g₂ a / g₁ a := div_pos (h2 a) (h1 a)
    have hlog := Real.log_le_sub_one_of_pos hr
    have hinv : Real.log (g₁ a / g₂ a) = -Real.log (g₂ a / g₁ a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (h1 a).le
    have halg : g₁ a * -(g₂ a / g₁ a - 1) = g₁ a - g₂ a := by
      field_simp [(h1 a).ne']
      ring
    linarith
  have hstrict : g₁ a₀ - g₂ a₀ < g₁ a₀ * Real.log (g₁ a₀ / g₂ a₀) := by
    have hr_pos : 0 < g₂ a₀ / g₁ a₀ := div_pos (h2 a₀) (h1 a₀)
    have hr_ne : g₂ a₀ / g₁ a₀ ≠ 1 := by
      intro h
      exact ha₀ ((div_eq_one_iff_eq (h1 a₀).ne').mp h).symm
    have hlog := Real.log_lt_sub_one_of_pos hr_pos hr_ne
    have hinv : Real.log (g₁ a₀ / g₂ a₀) = -Real.log (g₂ a₀ / g₁ a₀) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul := mul_lt_mul_of_pos_left (neg_lt_neg hlog) (h1 a₀)
    have halg : g₁ a₀ * -(g₂ a₀ / g₁ a₀ - 1) = g₁ a₀ - g₂ a₀ := by
      field_simp [(h1 a₀).ne']
      ring
    linarith
  calc
    (0 : ℝ) = ∑ a : Fin 3, (g₁ a - g₂ a) := by
      rw [Finset.sum_sub_distrib, hs1, hs2, sub_self]
    _ < ∑ a : Fin 3, g₁ a * Real.log (g₁ a / g₂ a) :=
      Finset.sum_lt_sum (fun a _ => hterm a) ⟨a₀, Finset.mem_univ a₀, hstrict⟩

/-- Mutual incomparability on the free critical manifold: for any two distinct
interior generator laws `g₁ ≠ g₂`, both `D_KL(g₁ ‖ g₂) > 0` and `D_KL(g₂ ‖ g₁) > 0`. -/
theorem raw_no_privileged_point {g₁ g₂ : Fin 3 → ℝ}
    (h1 : ∀ a, 0 < g₁ a) (h2 : ∀ a, 0 < g₂ a)
    (hs1 : ∑ a : Fin 3, g₁ a = 1) (hs2 : ∑ a : Fin 3, g₂ a = 1)
    (hne : g₁ ≠ g₂) :
    0 < genKL g₁ g₂ ∧ 0 < genKL g₂ g₁ :=
  ⟨genKL_pos_of_ne h1 h2 hs1 hs2 hne, genKL_pos_of_ne h2 h1 hs2 hs1 hne.symm⟩

end GeneratorKL

section CentroidCircularity

variable {I : Type}

/-- Prior-weighted mean generator distribution `gbar_π(a) = ∑ i ∈ S, π i * g i a`. -/
def priorMean (S : Finset I) (π : I → ℝ) (g : I → Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  ∑ i ∈ S, π i * g i a

/-- Expected per-leaf KL divergence `E_{i ~ π}[D_KL(g i ‖ g')]` from a prior `π`
over target distributions `g` to a candidate `g'`. -/
def expectedGenKL (S : Finset I) (π : I → ℝ) (g : I → Fin 3 → ℝ) (g' : Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ S, π i * genKL (g i) g'

/-- Exact Bregman / Pythagorean decomposition for expected KL divergence:
`E_π[D_KL(g ‖ g')] = E_π[D_KL(g ‖ gbar_π)] + D_KL(gbar_π ‖ g')`. -/
theorem expectedGenKL_eq (S : Finset I) (π : I → ℝ) (g : I → Fin 3 → ℝ) (g' : Fin 3 → ℝ)
    (hg : ∀ i ∈ S, ∀ a, 0 < g i a)
    (hm : ∀ a, 0 < priorMean S π g a)
    (hg' : ∀ a, 0 < g' a) :
    expectedGenKL S π g g' =
      expectedGenKL S π g (priorMean S π g) + genKL (priorMean S π g) g' := by
  unfold expectedGenKL genKL
  have hsplit : ∀ i ∈ S,
      π i * ∑ a : Fin 3, g i a * Real.log (g i a / g' a) =
        π i * ∑ a : Fin 3, g i a * Real.log (g i a / priorMean S π g a) +
          ∑ a : Fin 3, π i * g i a * Real.log (priorMean S π g a / g' a) := by
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := hg i hi a
    have h2 := hm a
    have h3 := hg' a
    have hlog : Real.log (g i a / g' a) =
        Real.log (g i a / priorMean S π g a) + Real.log (priorMean S π g a / g' a) := by
      rw [Real.log_div h1.ne' h3.ne', Real.log_div h1.ne' h2.ne', Real.log_div h2.ne' h3.ne']
      ring
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  rfl

/-- Circularity of single-point centroids: for *every* interior point `g₀` on the
3-generator simplex, the prior `π = g₀` supported on the three basis vertices
(using cross-entropy `∑ a, g₀ a * (-log (g' a))`) has `g₀` as its *unique*
Bayesian KL-centroid. Calling any single centroid "privileged" therefore sneaks
in a prior over the simplex. -/
theorem every_interior_unique_centroid {g₀ : Fin 3 → ℝ}
    (hg₀ : ∀ a, 0 < g₀ a) (hs₀ : ∑ a : Fin 3, g₀ a = 1) :
    ∀ g' : Fin 3 → ℝ, (∀ a, 0 < g' a) → (∑ a : Fin 3, g' a = 1) → g' ≠ g₀ →
      (∑ a : Fin 3, g₀ a * (-Real.log (g₀ a))) < ∑ a : Fin 3, g₀ a * (-Real.log (g' a)) := by
  intro g' hg' hs' hne
  have hpos := genKL_pos_of_ne hg₀ hg' hs₀ hs' hne.symm
  unfold genKL at hpos
  have hdiff :
      (∑ a : Fin 3, g₀ a * (-Real.log (g' a))) - (∑ a : Fin 3, g₀ a * (-Real.log (g₀ a))) =
        ∑ a : Fin 3, g₀ a * Real.log (g₀ a / g' a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.log_div (hg₀ a).ne' (hg' a).ne']
    ring
  linarith

end CentroidCircularity

section SingleErasingQuotient

/-- Pure `c`-tree of size `n + 1` in `singleErasing Bool true true`. -/
def cTree : ℕ → Expr Bool Unit
  | 0 => .const false
  | n + 1 => .node () (.const false) (cTree n)

/-- Right-`e` comb `((c e) e) ... e` of size `n + 1` in `singleErasing Bool true true`. -/
def eComb : ℕ → Expr Bool Unit
  | 0 => .const false
  | n + 1 => .node () (eComb n) (.const true)

theorem cTree_normal (n : ℕ) : ErasingNormal true (cTree n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨(fun h => by cases h), trivial, ih⟩

theorem eComb_normal (n : ℕ) : ErasingNormal true (eComb n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih, trivial⟩
    cases n <;> simp [eComb]

theorem cTree_leaves (n : ℕ) : (cTree n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cTree, Expr.leaves, ih]; omega

theorem cTree_cLeaves (n : ℕ) : cLeaves (cTree n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cTree, cLeaves, ih]; omega

theorem cTree_eLeaves (n : ℕ) : eLeaves (cTree n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cTree, eLeaves, ih]

theorem eComb_leaves (n : ℕ) : (eComb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eComb, Expr.leaves, ih]

theorem eComb_cLeaves (n : ℕ) : cLeaves (eComb n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eComb, cLeaves, ih]

theorem eComb_eLeaves (n : ℕ) : eLeaves (eComb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eComb, eLeaves, ih]

/-- On `singleErasing Bool true true`, `G.generators.mass false = 1 - G.generators.mass true`. -/
private theorem bool_mass_false (G : Grammar Bool Unit) :
    G.generators.mass false = 1 - G.generators.mass true := by
  obtain ⟨s, hs⟩ := G.generators.total
  have h1 := hs Finset.univ (fun x _ => Finset.mem_univ x)
  have hsum : G.generators.mass true + G.generators.mass false = 1 := by
    simpa [Fintype.sum_bool] using h1
  linarith

/-- Exact limiting semantic probability on the quotient `singleErasing Bool true true`:
for every positive critical (or subcritical) grammar `G` and every normal form `t`,
the quotient limit mass equals `erasingWeight G.p (G.generators.mass true) t`. -/
theorem singleErasing_lowerMass_eq_erasingWeight (G : Grammar Bool Unit) (h : Positive G)
    (hp : G.p * (2 - G.generators.mass true) ≤ 1)
    (t : Expr Bool Unit) (ht : ErasingNormal true t) :
    (singleErasingData Bool true true).lowerMass G ⟨t, ht⟩ =
      erasingWeight G.p (G.generators.mass true) t := by
  classical
  let K := singleErasingData Bool true true
  let M := singleErasing Bool true true
  have hm_eq : singleErasingMass G true true = G.generators.mass true := by
    simp [singleErasingMass]
  have hlim_m : K.limitMass G = G.generators.mass true := by
    rw [singleErasing_limitMass G h true true, hm_eq]
  have hp' : G.p * (2 - K.limitMass G) ≤ 1 := by rw [hlim_m]; exact hp
  have hatom : K.AtomLimit G := (K.limit_of_le G hp').1
  have hop_unit : G.operations.mass () = 1 := by
    obtain ⟨s, hs⟩ := G.operations.total
    simpa using hs Finset.univ (fun x _ => Finset.mem_univ x)
  have hunit : ∀ f : Unit → ℝ, G.operations.expect f = f () := by
    intro f
    obtain ⟨s, hs⟩ := G.operations.total
    have h1 := hs Finset.univ (fun x _ => Finset.mem_univ x)
    obtain ⟨s', hs'⟩ := G.operations.finite_sum
    rw [hs' Finset.univ (fun x _ => Finset.mem_univ x)]
    simp [hop_unit]
  induction t with
  | const b =>
    cases b with
    | true =>
      have hstep : ∀ n ≥ 1, (evolve G M n).mass ⟨.const true, trivial⟩ = G.generators.mass true := by
        intro n hn
        have hprob := singleErasing_prob_eq G true true hn
        rw [hm_eq] at hprob
        rw [← hprob]
        unfold Erasing.prob
        rw [hunit]
        unfold Law.prob Law.mass
        congr 1
      have htend : Tendsto (fun n => (evolve G M n).mass ⟨.const true, trivial⟩)
          atTop (𝓝 (G.generators.mass true)) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (hstep n hn).symm)
      exact tendsto_nhds_unique (hatom ⟨.const true, trivial⟩) htend
    | false =>
      have hstep : ∀ n, (evolve G M (n + 1)).mass ⟨.const false, trivial⟩ =
          (1 - G.p) * (1 - G.generators.mass true) := by
        intro n
        rw [evolve]
        unfold Law.mass
        rw [expect_step]
        have hr : (G.generators.expect fun a =>
            @ite ℝ (M.gen a = ⟨.const false, trivial⟩) (Classical.propDecidable _) 1 0) =
            G.generators.mass false := by
          unfold Law.mass
          congr 1; funext c
          cases c with
          | true =>
            have hne : M.gen true ≠ ⟨.const false, trivial⟩ := fun h => by
              have := congrArg Subtype.val h; simp [M, singleErasing] at this
            simp [hne]
          | false =>
            simp [M, singleErasing]
        have hconv : (G.operations.expect fun b => (evolve G M n).expect fun x =>
            (evolve G M n).expect fun y =>
              @ite ℝ (M.op b x y = ⟨.const false, trivial⟩) (Classical.propDecidable _) 1 0) = 0 := by
          rw [hunit]
          have h0 : ∀ x y : ErasingTerm Bool true, M.op () x y ≠ ⟨.const false, trivial⟩ := by
            intro x y heq
            have hval := congrArg Subtype.val heq
            by_cases hx : x.1 = .const true <;> simp [M, singleErasing, hx] at hval
          simp [h0]
        rw [hr, hconv, mul_zero, add_zero, bool_mass_false G]
        rfl
      have htend := (tendsto_add_atTop_iff_nat 1).mpr (hatom ⟨.const false, trivial⟩)
      exact tendsto_nhds_unique (htend.congr fun n => hstep n) tendsto_const_nhds
  | node b s u ihs ihu =>
    cases b
    have hne : s ≠ .const true := ht.1
    have hs : ErasingNormal true s := ht.2.1
    have hu : ErasingNormal true u := ht.2.2
    let nodeTerm : ErasingTerm Bool true := ⟨.node () s u, ht⟩
    have hstep : ∀ n, (evolve G M (n + 1)).mass nodeTerm =
        G.p * ((evolve G M n).mass ⟨s, hs⟩ * (evolve G M n).mass ⟨u, hu⟩) := by
      intro n
      rw [evolve]
      unfold Law.mass
      rw [expect_step]
      have hr : (G.generators.expect fun a =>
          @ite ℝ (M.gen a = nodeTerm) (Classical.propDecidable _) 1 0) = 0 := by
        have h0 : ∀ c : Bool, M.gen c ≠ nodeTerm := by
          intro c heq
          have hval := congrArg Subtype.val heq
          simp [M, singleErasing, nodeTerm] at hval
        simp [h0]
      have hconv : (G.operations.expect fun b => (evolve G M n).expect fun x =>
          (evolve G M n).expect fun y =>
            @ite ℝ (M.op b x y = nodeTerm) (Classical.propDecidable _) 1 0) =
          (evolve G M n).mass ⟨s, hs⟩ * (evolve G M n).mass ⟨u, hu⟩ := by
        rw [hunit]
        have hiff : ∀ x y : ErasingTerm Bool true,
            (M.op () x y = nodeTerm) ↔ (x = ⟨s, hs⟩ ∧ y = ⟨u, hu⟩) := by
          intro x y
          constructor
          · intro heq
            have hval := congrArg Subtype.val heq
            by_cases hx : x.1 = .const true
            · simp [M, singleErasing, hx, nodeTerm] at hval
            · simp only [M, singleErasing, hx, ↓reduceDIte, nodeTerm, Expr.node.injEq, true_and] at hval
              exact ⟨Subtype.ext hval.1, Subtype.ext hval.2⟩
          · rintro ⟨rfl, rfl⟩
            apply Subtype.ext
            simp [M, singleErasing, hne, nodeTerm]
        have hinner : ∀ x : ErasingTerm Bool true,
            ((evolve G M n).expect fun y =>
              @ite ℝ (M.op () x y = nodeTerm) (Classical.propDecidable _) 1 0) =
              @ite ℝ (x = ⟨s, hs⟩) (Classical.propDecidable _) ((evolve G M n).mass ⟨u, hu⟩) 0 := by
          intro x
          by_cases hx : x = ⟨s, hs⟩
          · simp only [hx, ↓reduceIte, Law.mass]
            congr 1; funext y
            by_cases hy : y = ⟨u, hu⟩
            · simp [hiff, hy]
            · simp [hiff, hy]
          · simp only [hx, ↓reduceIte]
            have h0 : ∀ y, M.op () x y ≠ nodeTerm := fun y hy => hx ((hiff x y).mp hy).1
            simp [h0]
        simp_rw [hinner]
        exact Law.expect_single (evolve G M n) ⟨s, hs⟩ ((evolve G M n).mass ⟨u, hu⟩)
      rw [hr, hconv, mul_zero, zero_add]
      rfl
    have htend := (tendsto_add_atTop_iff_nat 1).mpr (hatom nodeTerm)
    have htend' : Tendsto (fun n => G.p * ((evolve G M n).mass ⟨s, hs⟩ * (evolve G M n).mass ⟨u, hu⟩))
        atTop (𝓝 (K.lowerMass G nodeTerm)) :=
      htend.congr fun n => hstep n
    have hlim_rhs : Tendsto (fun n => G.p * ((evolve G M n).mass ⟨s, hs⟩ * (evolve G M n).mass ⟨u, hu⟩))
        atTop (𝓝 (G.p * (K.lowerMass G ⟨s, hs⟩ * K.lowerMass G ⟨u, hu⟩))) :=
      tendsto_const_nhds.mul ((hatom ⟨s, hs⟩).mul (hatom ⟨u, hu⟩))
    have heq := tendsto_nhds_unique htend' hlim_rhs
    rw [show (singleErasingData Bool true true).lowerMass G ⟨.node () s u, ht⟩ =
      K.lowerMass G nodeTerm from rfl, heq, ihs hs, ihu hu, erasingWeight]
    ring

/-- Per-step decay rate of pure `c`-trees on the critical curve `p = 1 / (2 - m)`. -/
def cTreeCritRate (m : ℝ) : ℝ := ((1 - m) / (2 - m)) ^ 2

/-- Per-step decay rate of right-`e` combs on the critical curve `p = 1 / (2 - m)`. -/
def eCombCritRate (m : ℝ) : ℝ := m / (2 - m)

theorem cTreeCritRate_strictAnti {m₁ m₂ : ℝ} (h1 : 0 < m₁) (hlt : m₁ < m₂) (h2 : m₂ < 1) :
    cTreeCritRate m₂ < cTreeCritRate m₁ := by
  unfold cTreeCritRate
  have hd1 : 0 < 2 - m₁ := by linarith
  have hd2 : 0 < 2 - m₂ := by linarith
  have hpos2 : 0 < (1 - m₂) / (2 - m₂) := div_pos (by linarith) hd2
  have hlt_base : (1 - m₂) / (2 - m₂) < (1 - m₁) / (2 - m₁) := by
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith
  nlinarith

theorem eCombCritRate_strictMono {m₁ m₂ : ℝ} (h1 : 0 < m₁) (hlt : m₁ < m₂) (h2 : m₂ < 1) :
    eCombCritRate m₁ < eCombCritRate m₂ := by
  unfold eCombCritRate
  have hd1 : 0 < 2 - m₁ := by linarith
  have hd2 : 0 < 2 - m₂ := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

private theorem cTree_erasingWeight_crit {p m : ℝ} (hp : p * (2 - m) = 1) (hm : m < 1) (n : ℕ) :
    erasingWeight p m (cTree n) = (1 - p) * (1 - m) * cTreeCritRate m ^ n := by
  rw [erasingWeight_closed, cTree_leaves, cTree_eLeaves, cTree_cLeaves]
  have h2m : 2 - m ≠ 0 := by linarith
  have hp_eq : p = 1 / (2 - m) := eq_div_of_mul_eq h2m hp
  have h1p_eq : 1 - p = (1 - m) / (2 - m) := by
    rw [hp_eq]; field_simp [h2m]; ring
  have hbase : p * ((1 - p) * (1 - m)) = cTreeCritRate m := by
    unfold cTreeCritRate
    rw [h1p_eq, hp_eq]
    field_simp [h2m]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, pow_zero, mul_one, pow_succ, ← hbase, mul_pow, mul_pow, mul_pow]
  ring

private theorem eComb_erasingWeight_crit {p m : ℝ} (hp : p * (2 - m) = 1) (hm : m < 1) (n : ℕ) :
    erasingWeight p m (eComb n) = (1 - p) * (1 - m) * eCombCritRate m ^ n := by
  rw [erasingWeight_closed, eComb_leaves, eComb_eLeaves, eComb_cLeaves]
  have h2m : 2 - m ≠ 0 := by linarith
  have hp_eq : p = 1 / (2 - m) := eq_div_of_mul_eq h2m hp
  have hbase : p * m = eCombCritRate m := by
    unfold eCombCritRate
    rw [hp_eq]
    field_simp [h2m]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, pow_one, ← hbase, mul_pow]
  ring

/-- Quotient-level No-Privileged-Point Theorem on `singleErasing Bool true true`:
for *every* pair of distinct positive critical grammars `G₁, G₂` (`m₁ < m₂`),
neither dominates the other even after quotienting by `∀ x, e x = e`:
- On the semantic family `cTree n`, `lowerMass G₁ / lowerMass G₂` grows exponentially
  at base `cTreeCritRate m₁ / cTreeCritRate m₂ > 1`;
- On the semantic family `eComb n`, `lowerMass G₂ / lowerMass G₁` grows exponentially
  at base `eCombCritRate m₂ / eCombCritRate m₁ > 1`. -/
theorem singleErasing_quotient_incomparable (G₁ G₂ : Grammar Bool Unit)
    (h₁ : Positive G₁) (h₂ : Positive G₂)
    (hc₁ : G₁.p * (2 - G₁.generators.mass true) = 1)
    (hc₂ : G₂.p * (2 - G₂.generators.mass true) = 1)
    (hlt : G₁.generators.mass true < G₂.generators.mass true) :
    let m₁ := G₁.generators.mass true
    let m₂ := G₂.generators.mass true
    1 < cTreeCritRate m₁ / cTreeCritRate m₂ ∧
    1 < eCombCritRate m₂ / eCombCritRate m₁ ∧
    (∀ n : ℕ,
      (singleErasingData Bool true true).lowerMass G₁ ⟨cTree n, cTree_normal n⟩ /
        (singleErasingData Bool true true).lowerMass G₂ ⟨cTree n, cTree_normal n⟩ =
        (((1 - G₁.p) * (1 - m₁)) / ((1 - G₂.p) * (1 - m₂))) *
          (cTreeCritRate m₁ / cTreeCritRate m₂) ^ n) ∧
    (∀ n : ℕ,
      (singleErasingData Bool true true).lowerMass G₂ ⟨eComb n, eComb_normal n⟩ /
        (singleErasingData Bool true true).lowerMass G₁ ⟨eComb n, eComb_normal n⟩ =
        (((1 - G₂.p) * (1 - m₂)) / ((1 - G₁.p) * (1 - m₁))) *
          (eCombCritRate m₂ / eCombCritRate m₁) ^ n) := by
  intro m₁ m₂
  have hm₁_pos : 0 < m₁ := h₁.gen true
  have hm₂_lt1 : m₂ < 1 := by
    have hfalse : 0 < G₂.generators.mass false := h₂.gen false
    linarith [bool_mass_false G₂]
  have hm₁_lt1 : m₁ < 1 := hlt.trans hm₂_lt1
  have hm₂_pos : 0 < m₂ := hm₁_pos.trans hlt
  have hrc_pos : 0 < cTreeCritRate m₂ := by
    unfold cTreeCritRate
    have : 0 < (1 - m₂) / (2 - m₂) := div_pos (by linarith) (by linarith)
    positivity
  have hre_pos : 0 < eCombCritRate m₁ := by
    unfold eCombCritRate
    exact div_pos hm₁_pos (by linarith)
  have hrc_gt : 1 < cTreeCritRate m₁ / cTreeCritRate m₂ :=
    (one_lt_div hrc_pos).mpr (cTreeCritRate_strictAnti hm₁_pos hlt hm₂_lt1)
  have hre_gt : 1 < eCombCritRate m₂ / eCombCritRate m₁ :=
    (one_lt_div hre_pos).mpr (eCombCritRate_strictMono hm₁_pos hlt hm₂_lt1)
  refine ⟨hrc_gt, hre_gt, ?_, ?_⟩
  · intro n
    rw [singleErasing_lowerMass_eq_erasingWeight G₁ h₁ hc₁.le (cTree n) (cTree_normal n),
      singleErasing_lowerMass_eq_erasingWeight G₂ h₂ hc₂.le (cTree n) (cTree_normal n),
      cTree_erasingWeight_crit hc₁ hm₁_lt1 n,
      cTree_erasingWeight_crit hc₂ hm₂_lt1 n,
      div_pow]
    have h1 : (1 - G₂.p) * (1 - m₂) ≠ 0 :=
      (mul_pos (sub_pos.mpr h₂.nullary) (by linarith)).ne'
    have h2 : cTreeCritRate m₂ ^ n ≠ 0 := (pow_pos hrc_pos n).ne'
    dsimp only [m₁, m₂] at h1 h2 ⊢
    field_simp [h1, h2]
  · intro n
    rw [singleErasing_lowerMass_eq_erasingWeight G₁ h₁ hc₁.le (eComb n) (eComb_normal n),
      singleErasing_lowerMass_eq_erasingWeight G₂ h₂ hc₂.le (eComb n) (eComb_normal n),
      eComb_erasingWeight_crit hc₁ hm₁_lt1 n,
      eComb_erasingWeight_crit hc₂ hm₂_lt1 n,
      div_pow]
    have h1 : (1 - G₁.p) * (1 - m₁) ≠ 0 :=
      (mul_pos (sub_pos.mpr h₁.nullary) (by linarith)).ne'
    have h2 : eCombCritRate m₁ ^ n ≠ 0 := (pow_pos hre_pos n).ne'
    dsimp only [m₁, m₂] at h1 h2 ⊢
    field_simp [h1, h2]

end SingleErasingQuotient

end Hstar.Diffusion.Quadratic
