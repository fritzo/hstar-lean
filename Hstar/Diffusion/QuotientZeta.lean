module

public import Hstar.Diffusion.LevinCoding
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Quotient MDL zeta function, Fekete semantic entropy limit, and singularity bounds

This module investigates Conjecture C3 from `doc/fiber-entropy-conjectures.md`
for the quotient MDL zeta function on `RepresentedBehavior`:

`ζ_{H*}(β) = ∑' c : RepresentedBehavior, exp (-β * minLeafCount c.1)`.

Main results:
1. **Abscissa of convergence and cumulative class counts:**
   Define `quotientZetaTerm`, `quotientZeta`, `betaCritHstar`, and the
   cumulative class count `cumClassCount n = |{c : RepresentedBehavior | minLeafCount c.1 ≤ n}|`.
   Prove finiteness of each cumulative slice and the abscissa characterization:
   `Summable (quotientZetaTerm β)` for all `β > betaCritHstar`, and
   `¬ Summable (quotientZetaTerm β)` for all `β < betaCritHstar`.
2. **Strict two-sided bounds:**
   `0 < Real.log 2 / (Term.pair.leafCount + Term.bottom.leafCount) ≤ betaCritHstar ≤ Real.log (23 / 2) < Real.log 12`,
   combining `GrammarWeights.strict_criticality_gap_uniformSize` (upper bound)
   with the injective bitstring encoding `BitstringAntichain.bitTermRaw` (lower bound).
3. **Supermultiplicativity and Fekete's lemma:**
   Using Church pairing `Term.pair` (injective on `Observation.Behavior × Observation.Behavior`
   via `K` and `K I`), prove
   `cumClassCount n₁ * cumClassCount n₂ ≤ cumClassCount (n₁ + n₂ + Term.pair.leafCount)`.
   Applying Fekete's subadditive lemma yields:
   - Existence of the exact semantic entropy limit:
     `Tendsto (fun n : ℕ => Real.log (cumClassCount n) / (n : ℝ)) atTop (𝓝 betaCritHstar)`.
   - Exact supremum characterization:
     `betaCritHstar = ⨆ n : ℕ, Real.log (cumClassCount n) / ((n + Term.pair.leafCount : ℕ) : ℝ)`.
   - Exact exponential upper bound for all `n : ℕ`:
     `(cumClassCount n : ℝ) ≤ Real.exp (betaCritHstar * ((n + Term.pair.leafCount : ℕ) : ℝ))`.
4. **Convergence at the critical exponent:** The fixed-cost pairing
   injection bounds the square of the partition sum by a constant times
   the partition sum. Finite partial sums inherit the resulting bound at
   the critical exponent by continuity. The normalized cumulative class
   count tends to zero there, ruling out a pure exponential growth band.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

namespace Hstar.Diffusion

/-! ### 1. Quotient MDL zeta function and cumulative class counts -/

/-- Single summand `exp (-β * L*(c))` of the quotient MDL zeta function. -/
noncomputable def quotientZetaTerm (β : ℝ) (c : RepresentedBehavior) : ℝ :=
  Real.exp (-β * (minLeafCount c.1 : ℝ))

/-- Quotient MDL zeta function `ζ_{H*}(β) = ∑' c, exp (-β * L*(c))`. -/
noncomputable def quotientZeta (β : ℝ) : ℝ :=
  ∑' c : RepresentedBehavior, quotientZetaTerm β c

/-- Abscissa of convergence `β_c^{H*}` of the quotient MDL zeta function. -/
noncomputable def betaCritHstar : ℝ :=
  sInf {β : ℝ | Summable (quotientZetaTerm β)}

theorem quotientZetaTerm_pos (β : ℝ) (c : RepresentedBehavior) :
    0 < quotientZetaTerm β c :=
  Real.exp_pos _

theorem quotientZetaTerm_nonneg (β : ℝ) (c : RepresentedBehavior) :
    0 ≤ quotientZetaTerm β c :=
  (quotientZetaTerm_pos β c).le

theorem quotientZetaTerm_antitone {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (c : RepresentedBehavior) :
    quotientZetaTerm β₂ c ≤ quotientZetaTerm β₁ c :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (Nat.cast_nonneg _))

theorem summable_quotientZetaTerm_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (hsum : Summable (quotientZetaTerm β₁)) :
    Summable (quotientZetaTerm β₂) :=
  Summable.of_nonneg_of_le (quotientZetaTerm_nonneg β₂) (quotientZetaTerm_antitone hβ) hsum

theorem quotientZeta_nonneg (β : ℝ) : 0 ≤ quotientZeta β :=
  tsum_nonneg (quotientZetaTerm_nonneg β)

private theorem term_depth_le_appCount : ∀ t : Term, t.depth ≤ t.appCount
  | .s | .k | .j => le_rfl
  | .app f x => by
    have hf := term_depth_le_appCount f
    have hx := term_depth_le_appCount x
    simp only [Term.depth, Term.appCount]
    omega

theorem finite_minLeafCount_le (n : ℕ) :
    {c : RepresentedBehavior | minLeafCount c.1 ≤ n}.Finite := by
  classical
  let rawFin : Finset RepresentedBehavior :=
    ((Term.depthTerms n).filter (fun t => t.leafCount ≤ n)).image
      (fun t => ⟨Algebra.denote t, ⟨t, rfl⟩⟩)
  refine rawFin.finite_toSet.subset fun c hc => ?_
  change minLeafCount c.1 ≤ n at hc
  obtain ⟨t, ht, hL⟩ := exists_minLeafCount_rep c.2
  simp only [rawFin, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Term.mem_depthTerms]
  refine ⟨t, ⟨?_, hL.le.trans hc⟩, Subtype.ext ht⟩
  have h1 : t.depth ≤ t.appCount := term_depth_le_appCount t
  have h2 : t.leafCount ≤ n := hL.le.trans hc
  unfold Term.leafCount at h2
  omega

/-- Finite set of represented behaviors with minimal leaf count at most `n`. -/
noncomputable def cumClassFinset (n : ℕ) : Finset RepresentedBehavior :=
  (finite_minLeafCount_le n).toFinset

/-- Number of represented behaviors with minimal leaf count at most `n`. -/
noncomputable def cumClassCount (n : ℕ) : ℕ :=
  (cumClassFinset n).card

theorem mem_cumClassFinset_iff {n : ℕ} {c : RepresentedBehavior} :
    c ∈ cumClassFinset n ↔ minLeafCount c.1 ≤ n :=
  (finite_minLeafCount_le n).mem_toFinset

theorem natCard_minLeafCount_le (n : ℕ) :
    Nat.card {c : RepresentedBehavior | minLeafCount c.1 ≤ n} = cumClassCount n := by
  have heq : {c : RepresentedBehavior | minLeafCount c.1 ≤ n} = (cumClassFinset n : Set RepresentedBehavior) := by
    ext c
    exact mem_cumClassFinset_iff.symm
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rfl

theorem cumClassCount_zero : cumClassCount 0 = 0 := by
  rw [cumClassCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have hle : minLeafCount c.1 ≤ 0 := mem_cumClassFinset_iff.mp hc
  have hpos : 0 < minLeafCount c.1 := minLeafCount_pos c.2
  omega

theorem cumClassCount_mono {m n : ℕ} (hmn : m ≤ n) : cumClassCount m ≤ cumClassCount n := by
  apply Finset.card_le_card
  intro c hc
  exact mem_cumClassFinset_iff.mpr ((mem_cumClassFinset_iff.mp hc).trans hmn)

theorem cumClassCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cumClassCount n := by
  rw [cumClassCount, Finset.card_pos]
  refine ⟨⟨Algebra.denote .k, ⟨.k, rfl⟩⟩, mem_cumClassFinset_iff.mpr ?_⟩
  exact (minLeafCount_le (t := .k) rfl).trans hn

/-! ### 2. Strict two-sided bounds on `betaCritHstar` -/

/-- Minimal-leafCount representative section `RepresentedBehavior → Term`. -/
private noncomputable def minRep (c : RepresentedBehavior) : Term :=
  Classical.choose (exists_minLeafCount_rep c.2)

private theorem minRep_denote (c : RepresentedBehavior) :
    (Algebra.denote (minRep c) : Observation.Behavior) = c.1 :=
  (Classical.choose_spec (exists_minLeafCount_rep c.2)).1

private theorem minRep_leafCount (c : RepresentedBehavior) :
    (minRep c).leafCount = minLeafCount c.1 :=
  (Classical.choose_spec (exists_minLeafCount_rep c.2)).2

theorem summable_quotientZetaTerm_at_log_twentyThree_half :
    Summable (quotientZetaTerm (Real.log (23 / 2))) ∧
    quotientZeta (Real.log (23 / 2)) ≤ 1 / 2 := by
  have hlt : Real.log (23 / 2) < Real.log 12 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨_, hsum, hle⟩ :=
    GrammarWeights.strict_criticality_gap_uniformSize le_rfl hlt minRep minRep_denote
  have hcongr : (fun c : RepresentedBehavior =>
      Real.exp (-Real.log (23 / 2) * ((minRep c).leafCount : ℝ))) =
      quotientZetaTerm (Real.log (23 / 2)) := by
    ext c
    simp [quotientZetaTerm, minRep_leafCount]
  rw [hcongr] at hsum hle
  exact ⟨hsum, hle⟩

/-- Upper bound on cumulative class counts from the `log (23 / 2)` summability bound:
`cumClassCount n ≤ (1 / 2) * (23 / 2) ^ n`. -/
theorem cumClassCount_le_half_pow (n : ℕ) :
    (cumClassCount n : ℝ) ≤ (1 / 2 : ℝ) * (23 / 2 : ℝ) ^ n := by
  obtain ⟨hsum, hle⟩ := summable_quotientZetaTerm_at_log_twentyThree_half
  have hlog_pos : 0 < Real.log (23 / 2) := Real.log_pos (by norm_num)
  have hterm : ∀ c ∈ cumClassFinset n,
      ((23 / 2 : ℝ) ^ n)⁻¹ ≤ quotientZetaTerm (Real.log (23 / 2)) c := by
    intro c hc
    have hmin : minLeafCount c.1 ≤ n := mem_cumClassFinset_iff.mp hc
    have hpow : ((23 / 2 : ℝ) ^ n)⁻¹ = Real.exp (-Real.log (23 / 2) * (n : ℝ)) := by
      rw [show -Real.log (23 / 2) * (n : ℝ) = -((n : ℝ) * Real.log (23 / 2)) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 23 / 2)]
    rw [hpow, quotientZetaTerm]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hmin) (neg_nonpos.mpr hlog_pos.le))
  have hcard_mul : (cumClassCount n : ℝ) * ((23 / 2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
    calc
      (cumClassCount n : ℝ) * ((23 / 2 : ℝ) ^ n)⁻¹
          = ∑ _c ∈ cumClassFinset n, ((23 / 2 : ℝ) ^ n)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ c ∈ cumClassFinset n, quotientZetaTerm (Real.log (23 / 2)) c :=
            Finset.sum_le_sum hterm
      _ ≤ quotientZeta (Real.log (23 / 2)) :=
            hsum.sum_le_tsum (cumClassFinset n) (fun c _ => quotientZetaTerm_nonneg _ c)
      _ ≤ 1 / 2 := hle
  have hpos : (0 : ℝ) < (23 / 2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcard_mul hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  exact hmul

/-- Leaf-count stride per bit in `BitstringAntichain.bitTermRaw`. -/
def bitEncodingStride : ℕ := Term.pair.leafCount + Term.bottom.leafCount

theorem bitEncodingStride_pos : 0 < bitEncodingStride :=
  Nat.add_pos_left Term.pair.leafCount_pos _

/-- Exponential lower bound on cumulative class counts via the injective
Church-pair bitstring encoding `BitstringAntichain.bitTermRaw`. -/
theorem two_pow_le_cumClassCount (n : ℕ) :
    2 ^ n ≤ cumClassCount (bitEncodingStride * n + Term.top.leafCount) := by
  classical
  let f : (Fin n → Bool) → RepresentedBehavior :=
    fun b => ⟨Algebra.denote (BitstringAntichain.bitTermRaw (List.ofFn b)),
      ⟨BitstringAntichain.bitTermRaw (List.ofFn b), rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro b₁ b₂ hEq
    have hden : (Algebra.denote (BitstringAntichain.bitTerm (List.ofFn b₁)) : Observation.Behavior) =
        Algebra.denote (BitstringAntichain.bitTerm (List.ofFn b₂)) := by
      rw [BitstringAntichain.bitTerm_denote, BitstringAntichain.bitTerm_denote]
      exact congrArg Subtype.val hEq
    have hsing : ({b₁} : Finset (Fin n → Bool)).sup (fun b =>
        (Algebra.denote (BitstringAntichain.bitTerm (List.ofFn b)) : Observation.Behavior)) =
        ({b₂} : Finset (Fin n → Bool)).sup (fun b =>
        (Algebra.denote (BitstringAntichain.bitTerm (List.ofFn b)) : Observation.Behavior)) := by
      simpa using hden
    exact Finset.singleton_injective (BitstringAntichain.finset_sup_bitTerm_injective n hsing)
  have hmem : ∀ b : Fin n → Bool, f b ∈ cumClassFinset (bitEncodingStride * n + Term.top.leafCount) := by
    intro b
    rw [mem_cumClassFinset_iff]
    refine (minLeafCount_le (t := BitstringAntichain.bitTermRaw (List.ofFn b)) rfl).trans ?_
    rw [BitstringAntichain.bitTermRaw_leafCount, List.length_ofFn]
    unfold bitEncodingStride
    rw [Nat.mul_comm, Nat.add_comm]
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n → Bool)))
    f (fun b _ => hmem b) (fun _ _ _ _ h => hfinj h)
  simpa [cumClassCount, Fintype.card_bool, Fintype.card_fin] using hcard

theorem not_summable_quotientZetaTerm_of_lt_log_two_div {β : ℝ}
    (hβ : β < Real.log 2 / (bitEncodingStride : ℝ)) :
    ¬ Summable (quotientZetaTerm β) := by
  intro hsum
  have hC_pos : (0 : ℝ) < (bitEncodingStride : ℝ) := Nat.cast_pos.mpr bitEncodingStride_pos
  have hbound : ∀ n : ℕ,
      (2 : ℝ) ^ n * Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) ≤
        quotientZeta β := by
    intro n
    have hmax_ge : β ≤ max β 0 := le_max_left β 0
    have hmax_nn : 0 ≤ max β 0 := le_max_right β 0
    have h2 : (2 : ℝ) ^ n ≤ (cumClassCount (bitEncodingStride * n + Term.top.leafCount) : ℝ) := by
      exact_mod_cast two_pow_le_cumClassCount n
    have hterm : ∀ c ∈ cumClassFinset (bitEncodingStride * n + Term.top.leafCount),
        Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) ≤
          quotientZetaTerm β c := by
      intro c hc
      have hmin : minLeafCount c.1 ≤ bitEncodingStride * n + Term.top.leafCount :=
        mem_cumClassFinset_iff.mp hc
      rw [quotientZetaTerm]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ) ≤
          -max β 0 * (minLeafCount c.1 : ℝ) :=
        mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hmin) (neg_nonpos.mpr hmax_nn)
      have h2' : -max β 0 * (minLeafCount c.1 : ℝ) ≤ -β * (minLeafCount c.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hmax_ge) (Nat.cast_nonneg _)
      exact h1.trans h2'
    calc
      (2 : ℝ) ^ n * Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ))
          ≤ (cumClassCount (bitEncodingStride * n + Term.top.leafCount) : ℝ) *
              Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ∑ _c ∈ cumClassFinset (bitEncodingStride * n + Term.top.leafCount),
            Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ c ∈ cumClassFinset (bitEncodingStride * n + Term.top.leafCount), quotientZetaTerm β c :=
            Finset.sum_le_sum hterm
      _ ≤ quotientZeta β :=
            hsum.sum_le_tsum _ (fun c _ => quotientZetaTerm_nonneg β c)
  have hr_gt_one : 1 < 2 * Real.exp (-max β 0 * (bitEncodingStride : ℝ)) := by
    have hmax_lt : max β 0 < Real.log 2 / (bitEncodingStride : ℝ) :=
      max_lt hβ (div_pos (Real.log_pos one_lt_two) hC_pos)
    have hmul_lt : max β 0 * (bitEncodingStride : ℝ) < Real.log 2 :=
      (lt_div_iff₀ hC_pos).mp hmax_lt
    have hexp : Real.exp (-(Real.log 2)) < Real.exp (-max β 0 * (bitEncodingStride : ℝ)) := by
      refine Real.exp_lt_exp.mpr ?_
      linarith
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at hexp
    linarith
  let r : ℝ := 2 * Real.exp (-max β 0 * (bitEncodingStride : ℝ))
  let c₀ : ℝ := Real.exp (-max β 0 * (Term.top.leafCount : ℝ))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hrewrite : ∀ n : ℕ,
      c₀ * r ^ n ≤ quotientZeta β := by
    intro n
    have heq : c₀ * r ^ n =
        (2 : ℝ) ^ n * Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) := by
      dsimp only [c₀, r]
      rw [mul_pow, ← Real.exp_nat_mul]
      calc
        Real.exp (-max β 0 * (Term.top.leafCount : ℝ)) *
            ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-max β 0 * (bitEncodingStride : ℝ))))
            = (2 : ℝ) ^ n * (Real.exp (-max β 0 * (Term.top.leafCount : ℝ)) *
                Real.exp ((n : ℝ) * (-max β 0 * (bitEncodingStride : ℝ)))) := by ring
        _ = (2 : ℝ) ^ n * Real.exp (-max β 0 * (Term.top.leafCount : ℝ) +
                (n : ℝ) * (-max β 0 * (bitEncodingStride : ℝ))) := by rw [← Real.exp_add]
        _ = (2 : ℝ) ^ n * Real.exp (-max β 0 * ((bitEncodingStride * n + Term.top.leafCount : ℕ) : ℝ)) := by
            congr 2; push_cast; ring
    rw [heq]
    exact hbound n
  have htend : Tendsto (fun n : ℕ => c₀ * r ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hc₀_pos (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one)
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (quotientZeta β + 1)).exists
  linarith [hrewrite n]

theorem bddBelow_summable_quotientZetaTerm :
    BddBelow {β : ℝ | Summable (quotientZetaTerm β)} := by
  refine ⟨Real.log 2 / (bitEncodingStride : ℝ), ?_⟩
  intro β hβ
  by_contra! hlt
  exact not_summable_quotientZetaTerm_of_lt_log_two_div hlt hβ

theorem nonempty_summable_quotientZetaTerm :
    {β : ℝ | Summable (quotientZetaTerm β)}.Nonempty :=
  ⟨Real.log (23 / 2), summable_quotientZetaTerm_at_log_twentyThree_half.1⟩

/-- Abscissa characterization: `quotientZetaTerm β` is summable for all `β > betaCritHstar`. -/
theorem summable_quotientZetaTerm_of_gt {β : ℝ} (hβ : betaCritHstar < β) :
    Summable (quotientZetaTerm β) := by
  obtain ⟨β₀, hβ₀_mem, hβ₀_lt⟩ := exists_lt_of_csInf_lt nonempty_summable_quotientZetaTerm hβ
  exact summable_quotientZetaTerm_mono hβ₀_lt.le hβ₀_mem

/-- Abscissa characterization: `quotientZetaTerm β` is not summable for any `β < betaCritHstar`. -/
theorem not_summable_quotientZetaTerm_of_lt {β : ℝ} (hβ : β < betaCritHstar) :
    ¬ Summable (quotientZetaTerm β) := by
  intro hsum
  have hle : betaCritHstar ≤ β := csInf_le bddBelow_summable_quotientZetaTerm hsum
  linarith

/-- Explicit positive lower bound `log 2 / (L(pair) + L(bottom)) ≤ betaCritHstar`. -/
theorem log_two_div_stride_le_betaCritHstar :
    Real.log 2 / (bitEncodingStride : ℝ) ≤ betaCritHstar :=
  le_csInf nonempty_summable_quotientZetaTerm fun _ hβ => by
    by_contra! hlt
    exact not_summable_quotientZetaTerm_of_lt_log_two_div hlt hβ

/-- Strict positivity of the quotient critical exponent: `0 < betaCritHstar`. -/
theorem betaCritHstar_pos : 0 < betaCritHstar :=
  lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr bitEncodingStride_pos))
    log_two_div_stride_le_betaCritHstar

/-- Upper bound `betaCritHstar ≤ log (23 / 2)` from `FiberEntropy.strict_criticality_gap_uniformSize`. -/
theorem betaCritHstar_le_log_twentyThree_half :
    betaCritHstar ≤ Real.log (23 / 2) :=
  csInf_le bddBelow_summable_quotientZetaTerm summable_quotientZetaTerm_at_log_twentyThree_half.1

/-- Strict criticality gap in abscissa form: `0 < betaCritHstar ≤ log (23 / 2) < log 12`. -/
theorem betaCritHstar_bounds :
    0 < betaCritHstar ∧ betaCritHstar ≤ Real.log (23 / 2) ∧ Real.log (23 / 2) < Real.log 12 :=
  ⟨betaCritHstar_pos, betaCritHstar_le_log_twentyThree_half,
    Real.log_lt_log (by norm_num) (by norm_num)⟩

/-! ### 3. Supermultiplicativity via injective Church pairing -/

/-- Behavioral Church pairing `(a, b) ↦ pair a b`. -/
def pairBehavior (a b : Observation.Behavior) : Observation.Behavior :=
  CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .pair) a) b

private theorem beh_app_pair (r t f : Observation.Behavior) :
    CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .pair : Observation.Behavior) r) t) f =
      CombinatoryAlgebra.app (CombinatoryAlgebra.app f r) t :=
  Algebra.pair_apply r t f

private theorem beh_app_id (x : Observation.Behavior) :
    CombinatoryAlgebra.app (Algebra.denote .identity : Observation.Behavior) x = x :=
  Algebra.identity_apply x

theorem pairBehavior_inj {a₁ b₁ a₂ b₂ : Observation.Behavior}
    (hEq : pairBehavior a₁ b₁ = pairBehavior a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hfst : a₁ = a₂ := by
    have h1 := congrArg (fun f : Observation.Behavior =>
      CombinatoryAlgebra.app f (Algebra.denote .k)) hEq
    dsimp only [pairBehavior] at h1
    rw [beh_app_pair, beh_app_pair] at h1
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k a₁) b₁ =
      CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k a₂) b₂ at h1
    rwa [CombinatoryAlgebra.app_k, CombinatoryAlgebra.app_k] at h1
  have hsnd : b₁ = b₂ := by
    have h2 := congrArg (fun f : Observation.Behavior =>
      CombinatoryAlgebra.app f (Algebra.denote (.app .k .identity))) hEq
    dsimp only [pairBehavior] at h2
    rw [beh_app_pair, beh_app_pair] at h2
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote .identity)) a₁) b₁ =
      CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote .identity)) a₂) b₂ at h2
    rw [CombinatoryAlgebra.app_k, CombinatoryAlgebra.app_k, beh_app_id, beh_app_id] at h2
    exact h2
  exact ⟨hfst, hsnd⟩

theorem pairBehavior_injective :
    Function.Injective (fun p : Observation.Behavior × Observation.Behavior => pairBehavior p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
  obtain ⟨h1, h2⟩ := pairBehavior_inj hEq
  exact Prod.ext h1 h2

/-- Church pairing on represented behaviors. -/
private noncomputable def pairRepresented (p : RepresentedBehavior × RepresentedBehavior) :
    RepresentedBehavior :=
  ⟨pairBehavior p.1.1 p.2.1,
    ⟨.app (.app .pair (minRep p.1)) (minRep p.2), by
      change CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .pair)
        (Algebra.denote (minRep p.1))) (Algebra.denote (minRep p.2)) = _
      rw [minRep_denote, minRep_denote]; rfl⟩⟩

private theorem pairRepresented_injective : Function.Injective pairRepresented := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ hEq
  have hpair : pairBehavior c₁.1 c₂.1 = pairBehavior d₁.1 d₂.1 := congrArg Subtype.val hEq
  obtain ⟨h1, h2⟩ := pairBehavior_inj hpair
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

private theorem minLeafCount_pairRepresented_le (p : RepresentedBehavior × RepresentedBehavior) :
    minLeafCount (pairRepresented p).1 ≤
      minLeafCount p.1.1 + minLeafCount p.2.1 + Term.pair.leafCount := by
  have hden : (Algebra.denote (.app (.app .pair (minRep p.1)) (minRep p.2)) : Observation.Behavior) =
      (pairRepresented p).1 := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .pair)
      (Algebra.denote (minRep p.1))) (Algebra.denote (minRep p.2)) = _
    rw [minRep_denote, minRep_denote]; rfl
  refine (minLeafCount_le hden).trans ?_
  simp only [Term.leafCount_app, minRep_leafCount]
  omega

/-- **Supermultiplicativity of cumulative class counts:**
Church pairing injects the product of two complexity balls into the ball
whose radius is the sum of the input radii plus the pairing cost. -/
theorem cumClassCount_supermultiplicative (n₁ n₂ : ℕ) :
    cumClassCount n₁ * cumClassCount n₂ ≤ cumClassCount (n₁ + n₂ + Term.pair.leafCount) := by
  have hmem : ∀ p ∈ cumClassFinset n₁ ×ˢ cumClassFinset n₂,
      pairRepresented p ∈ cumClassFinset (n₁ + n₂ + Term.pair.leafCount) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact mem_cumClassFinset_iff.mpr
      ((minLeafCount_pairRepresented_le p).trans
        (Nat.add_le_add_right (Nat.add_le_add (mem_cumClassFinset_iff.mp h1)
          (mem_cumClassFinset_iff.mp h2)) _))
  have hcard := Finset.card_le_card_of_injOn pairRepresented hmem pairRepresented_injective.injOn
  simpa [cumClassCount, Finset.card_product] using hcard

/-! ### 4. Fekete's lemma, exact entropy limit, and singularity upper bound -/

/-- Shifted negative log cumulative class count `u k = -log (cumClassCount (k - c₀))`. -/
private noncomputable def negLogCumClass (k : ℕ) : ℝ :=
  -Real.log (cumClassCount (k - Term.pair.leafCount) : ℝ)

private theorem negLogCumClass_subadditive : Subadditive negLogCumClass := by
  intro m n
  let c₀ := Term.pair.leafCount
  change -Real.log (cumClassCount (m + n - c₀) : ℝ) ≤
    -Real.log (cumClassCount (m - c₀) : ℝ) + -Real.log (cumClassCount (n - c₀) : ℝ)
  by_cases hm : m ≤ c₀
  · have hm0 : m - c₀ = 0 := Nat.sub_eq_zero_of_le hm
    rw [hm0, cumClassCount_zero, Nat.cast_zero, Real.log_zero, neg_zero, zero_add]
    by_cases hn : n ≤ c₀
    · have hn0 : n - c₀ = 0 := Nat.sub_eq_zero_of_le hn
      rw [hn0, cumClassCount_zero, Nat.cast_zero, Real.log_zero, neg_zero]
      by_cases hmn : m + n ≤ c₀
      · rw [Nat.sub_eq_zero_of_le hmn, cumClassCount_zero, Nat.cast_zero, Real.log_zero, neg_zero]
      · have hpos : (1 : ℝ) ≤ (cumClassCount (m + n - c₀) : ℝ) := by
          exact_mod_cast cumClassCount_pos (by omega)
        linarith [Real.log_nonneg hpos]
    · have hpos_n : (0 : ℝ) < (cumClassCount (n - c₀) : ℝ) :=
        Nat.cast_pos.mpr (cumClassCount_pos (by omega))
      have hmono : (cumClassCount (n - c₀) : ℝ) ≤ (cumClassCount (m + n - c₀) : ℝ) :=
        Nat.cast_le.mpr (cumClassCount_mono (by omega))
      linarith [Real.log_le_log hpos_n hmono]
  · by_cases hn : n ≤ c₀
    · have hn0 : n - c₀ = 0 := Nat.sub_eq_zero_of_le hn
      rw [hn0, cumClassCount_zero, Nat.cast_zero, Real.log_zero, neg_zero, add_zero]
      have hpos_m : (0 : ℝ) < (cumClassCount (m - c₀) : ℝ) :=
        Nat.cast_pos.mpr (cumClassCount_pos (by omega))
      have hmono : (cumClassCount (m - c₀) : ℝ) ≤ (cumClassCount (m + n - c₀) : ℝ) :=
        Nat.cast_le.mpr (cumClassCount_mono (by omega))
      linarith [Real.log_le_log hpos_m hmono]
    · have hpos_m : (0 : ℝ) < (cumClassCount (m - c₀) : ℝ) :=
        Nat.cast_pos.mpr (cumClassCount_pos (by omega))
      have hpos_n : (0 : ℝ) < (cumClassCount (n - c₀) : ℝ) :=
        Nat.cast_pos.mpr (cumClassCount_pos (by omega))
      have hsuper : (cumClassCount (m - c₀) : ℝ) * (cumClassCount (n - c₀) : ℝ) ≤
          (cumClassCount (m + n - c₀) : ℝ) := by
        have hnat := cumClassCount_supermultiplicative (m - c₀) (n - c₀)
        have hidx : m - c₀ + (n - c₀) + c₀ = m + n - c₀ := by omega
        rw [hidx] at hnat
        exact_mod_cast hnat
      have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) hsuper
      rw [Real.log_mul hpos_m.ne' hpos_n.ne'] at hlog
      linarith

private theorem bddBelow_negLogCumClass_div :
    BddBelow (Set.range fun k : ℕ => negLogCumClass k / (k : ℝ)) := by
  refine ⟨-Real.log (23 / 2), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hlog_pos : 0 < Real.log (23 / 2) := Real.log_pos (by norm_num)
  by_cases hk : k ≤ Term.pair.leafCount
  · simp [negLogCumClass, Nat.sub_eq_zero_of_le hk, cumClassCount_zero]
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : (0 : ℝ) < (cumClassCount (k - Term.pair.leafCount) : ℝ) :=
      Nat.cast_pos.mpr (cumClassCount_pos (by omega))
    have hle : (cumClassCount (k - Term.pair.leafCount) : ℝ) ≤ (23 / 2 : ℝ) ^ k := by
      have h1 := cumClassCount_le_half_pow (k - Term.pair.leafCount)
      have h2 : (23 / 2 : ℝ) ^ (k - Term.pair.leafCount) ≤ (23 / 2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have h3 : (0 : ℝ) ≤ (23 / 2 : ℝ) ^ (k - Term.pair.leafCount) := by positivity
      linarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_pow] at hlog
    dsimp only [negLogCumClass]
    rw [le_div_iff₀ hk_pos]
    linarith

private noncomputable def feketeEntropy : ℝ := -negLogCumClass_subadditive.lim

private theorem tendsto_log_cumClassCount_div_shifted :
    Tendsto (fun n : ℕ => Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ))
      atTop (𝓝 feketeEntropy) := by
  have hbase := negLogCumClass_subadditive.tendsto_lim bddBelow_negLogCumClass_div
  have hneg : Tendsto (fun k : ℕ => -(negLogCumClass k / (k : ℝ))) atTop (𝓝 feketeEntropy) :=
    hbase.neg
  have hshift := (tendsto_add_atTop_iff_nat Term.pair.leafCount).mpr hneg
  refine hshift.congr fun n => ?_
  simp [negLogCumClass, neg_div]

private theorem log_cumClassCount_div_le_feketeEntropy (n : ℕ) :
    Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ) ≤ feketeEntropy := by
  have hne : n + Term.pair.leafCount ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right n Term.pair.leafCount_pos)
  have h := negLogCumClass_subadditive.lim_le_div bddBelow_negLogCumClass_div hne
  simp only [negLogCumClass, Nat.add_sub_cancel, neg_div] at h
  dsimp only [feketeEntropy]
  linarith

private theorem cumClassCount_le_exp_feketeEntropy (n : ℕ) :
    (cumClassCount n : ℝ) ≤ Real.exp (feketeEntropy * ((n + Term.pair.leafCount : ℕ) : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    simp [cumClassCount_zero, (Real.exp_pos _).le]
  · have hpos : (0 : ℝ) < (cumClassCount n : ℝ) := Nat.cast_pos.mpr (cumClassCount_pos (by omega))
    have hden_pos : (0 : ℝ) < ((n + Term.pair.leafCount : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.add_pos_right n Term.pair.leafCount_pos)
    have hdiv := log_cumClassCount_div_le_feketeEntropy n
    have hmul : Real.log (cumClassCount n : ℝ) ≤
        feketeEntropy * ((n + Term.pair.leafCount : ℕ) : ℝ) :=
      (div_le_iff₀ hden_pos).mp hdiv
    exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hmul)

private theorem quotientZeta_summable_and_bound_of_gt_fekete {β : ℝ} (hβ : feketeEntropy < β) :
    Summable (quotientZetaTerm β) ∧
    quotientZeta β ≤
      Real.exp (feketeEntropy * (Term.pair.leafCount : ℝ)) /
        (1 - Real.exp (-(β - feketeEntropy))) := by
  classical
  let c₀ : ℕ := Term.pair.leafCount
  let r : ℝ := Real.exp (-(β - feketeEntropy))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom_sum : Summable (fun n : ℕ => Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left _
  have hgeom_tsum :
      ∑' n : ℕ, Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n =
        Real.exp (feketeEntropy * (c₀ : ℝ)) / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one, div_eq_mul_inv]
  have hfiber : ∀ n : ℕ,
      ∑' c : (fun c : RepresentedBehavior => minLeafCount c.1) ⁻¹' {n},
        ENNReal.ofReal (quotientZetaTerm β c.1) ≤
      ENNReal.ofReal (Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n) := by
    intro n
    let slice : Finset RepresentedBehavior :=
      (cumClassFinset n).filter (fun c => minLeafCount c.1 = n)
    have hsub_eq :
        ∑' c : (fun c : RepresentedBehavior => minLeafCount c.1) ⁻¹' {n},
          ENNReal.ofReal (quotientZetaTerm β c.1) =
        ∑ c ∈ slice, ENNReal.ofReal (Real.exp (-β * (n : ℝ))) := by
      let S : Set RepresentedBehavior := (fun c : RepresentedBehavior => minLeafCount c.1) ⁻¹' {n}
      have hS_eq : S = (slice : Set RepresentedBehavior) := by
        ext c
        simp only [S, slice, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          Finset.mem_filter, mem_cumClassFinset_iff]
        exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
      rw [tsum_subtype S (fun c => ENNReal.ofReal (quotientZetaTerm β c)), hS_eq,
        tsum_eq_sum (s := slice) (fun c hc => by simp [Set.indicator, hc])]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hmin : minLeafCount c.1 = n := (Finset.mem_filter.mp hc).2
      simp [Set.indicator, hc, quotientZetaTerm, hmin]
    rw [hsub_eq, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_le : (slice.card : ℝ) ≤ (cumClassCount n : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    calc
      (slice.card : ℝ) * Real.exp (-β * (n : ℝ))
          ≤ (cumClassCount n : ℝ) * Real.exp (-β * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ ≤ Real.exp (feketeEntropy * ((n + c₀ : ℕ) : ℝ)) * Real.exp (-β * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (cumClassCount_le_exp_feketeEntropy n) (Real.exp_pos _).le
      _ = Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n := by
            dsimp only [r]
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
  have htsum_enn :
      ∑' c : RepresentedBehavior, ENNReal.ofReal (quotientZetaTerm β c) ≤
        ENNReal.ofReal (Real.exp (feketeEntropy * (c₀ : ℝ)) / (1 - r)) := by
    rw [← ENNReal.tsum_fiberwise (fun c : RepresentedBehavior => ENNReal.ofReal (quotientZetaTerm β c))
      (fun c => minLeafCount c.1)]
    calc
      ∑' n : ℕ, ∑' c : (fun c : RepresentedBehavior => minLeafCount c.1) ⁻¹' {n},
          ENNReal.ofReal (quotientZetaTerm β c.1)
          ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n) :=
            ENNReal.tsum_le_tsum hfiber
      _ = ENNReal.ofReal (∑' n : ℕ, Real.exp (feketeEntropy * (c₀ : ℝ)) * r ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom_sum).symm
      _ = ENNReal.ofReal (Real.exp (feketeEntropy * (c₀ : ℝ)) / (1 - r)) := by rw [hgeom_tsum]
  have hsum : Summable (quotientZetaTerm β) :=
    (ENNReal.summable_toReal (lt_of_le_of_lt htsum_enn ENNReal.ofReal_lt_top).ne).congr fun c =>
      ENNReal.toReal_ofReal (quotientZetaTerm_nonneg β c)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (quotientZetaTerm_nonneg β) hsum] at htsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hr_lt_one).le)).mp
    htsum_enn

private theorem feketeEntropy_eq_betaCritHstar : feketeEntropy = betaCritHstar := by
  apply le_antisymm
  · -- feketeEntropy ≤ betaCritHstar
    by_contra! hgt
    obtain ⟨β, hβ_lt, hβ_gt⟩ : ∃ β : ℝ, betaCritHstar < β ∧ β < feketeEntropy :=
      exists_between hgt
    have hsum : Summable (quotientZetaTerm β) := summable_quotientZetaTerm_of_gt hβ_lt
    have hβ_pos : 0 < β := betaCritHstar_pos.trans hβ_lt
    let ε : ℝ := (feketeEntropy - β) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        feketeEntropy - ε < Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ) :=
      tendsto_log_cumClassCount_div_shifted.eventually (lt_mem_nhds (by linarith))
    have hterm_bound : ∀ᶠ n : ℕ in atTop,
        Real.exp (β * (Term.pair.leafCount : ℝ)) * Real.exp (ε * ((n + Term.pair.leafCount : ℕ) : ℝ)) ≤
          quotientZeta β := by
      refine (hev.and (eventually_ge_atTop 1)).mono fun n ⟨hn_log, hn1⟩ => ?_
      have hden_pos : (0 : ℝ) < ((n + Term.pair.leafCount : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.add_pos_right n Term.pair.leafCount_pos)
      have hlog_gt : (feketeEntropy - ε) * ((n + Term.pair.leafCount : ℕ) : ℝ) <
          Real.log (cumClassCount n : ℝ) := (lt_div_iff₀ hden_pos).mp hn_log
      have hpos_card : (0 : ℝ) < (cumClassCount n : ℝ) :=
        Nat.cast_pos.mpr (cumClassCount_pos hn1)
      have hcard_ge : Real.exp ((feketeEntropy - ε) * ((n + Term.pair.leafCount : ℕ) : ℝ)) ≤
          (cumClassCount n : ℝ) :=
        (Real.exp_le_exp.mpr hlog_gt.le).trans_eq (Real.exp_log hpos_card)
      have hsum_ge : (cumClassCount n : ℝ) * Real.exp (-β * (n : ℝ)) ≤ quotientZeta β := by
        calc
          (cumClassCount n : ℝ) * Real.exp (-β * (n : ℝ))
              = ∑ _c ∈ cumClassFinset n, Real.exp (-β * (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
          _ ≤ ∑ c ∈ cumClassFinset n, quotientZetaTerm β c := by
                refine Finset.sum_le_sum fun c hc => ?_
                rw [quotientZetaTerm]
                exact Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_cumClassFinset_iff.mp hc))
                    (neg_nonpos.mpr hβ_pos.le))
          _ ≤ quotientZeta β :=
                hsum.sum_le_tsum (cumClassFinset n) (fun c _ => quotientZetaTerm_nonneg β c)
      calc
        Real.exp (β * (Term.pair.leafCount : ℝ)) *
            Real.exp (ε * ((n + Term.pair.leafCount : ℕ) : ℝ))
            = Real.exp ((feketeEntropy - ε) * ((n + Term.pair.leafCount : ℕ) : ℝ)) *
                Real.exp (-β * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; dsimp only [ε]; push_cast; ring
        _ ≤ (cumClassCount n : ℝ) * Real.exp (-β * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_ge (Real.exp_pos _).le
        _ ≤ quotientZeta β := hsum_ge
    have hdiv : Tendsto (fun n : ℕ =>
        Real.exp (β * (Term.pair.leafCount : ℝ)) *
          Real.exp (ε * ((n + Term.pair.leafCount : ℕ) : ℝ))) atTop atTop := by
      refine Tendsto.const_mul_atTop (Real.exp_pos _) ?_
      refine Real.tendsto_exp_atTop.comp ?_
      refine Tendsto.const_mul_atTop hε_pos ?_
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + (Term.pair.leafCount : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact hnat.congr fun n => by push_cast; rfl
    obtain ⟨n, hn_le, hn_gt⟩ :=
      (hterm_bound.and (tendsto_atTop.mp hdiv (quotientZeta β + 1))).exists
    linarith
  · -- betaCritHstar ≤ feketeEntropy
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hsum := (quotientZeta_summable_and_bound_of_gt_fekete (β := feketeEntropy + ε) (by linarith)).1
    exact csInf_le bddBelow_summable_quotientZetaTerm hsum

/-- **Fekete limit (shifted form):**
`log (cumClassCount n) / (n + Term.pair.leafCount) → betaCritHstar`. -/
theorem tendsto_log_cumClassCount_div_add_pair :
    Tendsto (fun n : ℕ => Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ))
      atTop (𝓝 betaCritHstar) :=
  feketeEntropy_eq_betaCritHstar ▸ tendsto_log_cumClassCount_div_shifted

/-- **Existence of the exact semantic entropy limit (Fekete's lemma):**
`log (cumClassCount n) / n → betaCritHstar` as `n → ∞`. -/
theorem tendsto_log_cumClassCount_div :
    Tendsto (fun n : ℕ => Real.log (cumClassCount n : ℝ) / (n : ℝ))
      atTop (𝓝 betaCritHstar) := by
  have hratio : Tendsto (fun n : ℕ => ((n + Term.pair.leafCount : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + (Term.pair.leafCount : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    rw [add_div, div_self hn']
  have hprod := tendsto_log_cumClassCount_div_add_pair.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ((eventually_ne_atTop 0).mono fun n _ => ?_)
  have hne : ((n + Term.pair.leafCount : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right n Term.pair.leafCount_pos))
  field_simp [hne]

/-- If the quotient series is summable at a positive exponent, its normalized
cumulative count tends to zero. At the critical exponent this rules out a
uniform positive lower exponential prefactor under boundary summability. -/
theorem tendsto_cumClassCount_exp_neg_of_summable {β : ℝ} (hβ : 0 < β)
    (hs : Summable (quotientZetaTerm β)) :
    Tendsto (fun n : ℕ => (cumClassCount n : ℝ) * Real.exp (-β * (n : ℝ)))
      atTop (𝓝 0) := by
  classical
  let f (n : ℕ) (c : RepresentedBehavior) :=
    if c ∈ cumClassFinset n then Real.exp (-β * (n : ℝ)) else 0
  have hpoint (c : RepresentedBehavior) : Tendsto (fun n => f n c) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-β * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hβ) tendsto_natCast_atTop_atTop)
    refine he.congr' (eventually_atTop.mpr ⟨minLeafCount c.1, fun n hn => ?_⟩)
    exact (ite_eq_left (mem_cumClassFinset_iff.mpr hn)).symm
  have hbound (n : ℕ) (c : RepresentedBehavior) : ‖f n c‖ ≤ quotientZetaTerm β c := by
    unfold f
    split
    · rename_i hc
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, quotientZetaTerm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (by exact_mod_cast mem_cumClassFinset_iff.mp hc) (neg_nonpos.mpr hβ.le))
    · simpa using quotientZetaTerm_nonneg β c
  have hsum := tendsto_tsum_of_dominated_convergence hs hpoint
    (Eventually.of_forall hbound)
  simp only [tsum_zero] at hsum
  convert hsum using 1
  funext n
  rw [tsum_eq_sum (s := cumClassFinset n)]
  · simp [f, cumClassCount]
  · intro c hc
    simp [f, hc]

/-- Injective Church pairing gives a uniform bound on the quotient series
throughout the region of summability. -/
theorem quotientZeta_le_exp_pair_of_summable {β : ℝ} (hβ : 0 ≤ β)
    (hs : Summable (quotientZetaTerm β)) :
    quotientZeta β ≤ Real.exp (β * (Term.pair.leafCount : ℝ)) := by
  let f := quotientZetaTerm β
  let p : ℝ := Term.pair.leafCount
  let F (q : RepresentedBehavior × RepresentedBehavior) := f q.1 * f q.2
  have hF : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun q =>
      mul_nonneg (quotientZetaTerm_nonneg β q.1) (quotientZetaTerm_nonneg β q.2))).mpr ⟨?_, ?_⟩
    · exact fun c => hs.mul_left (f c)
    · simpa only [F, tsum_mul_left] using hs.mul_right (∑' c, f c)
  have hpair := hs.comp_injective pairRepresented_injective
  have hle (q : RepresentedBehavior × RepresentedBehavior) :
      Real.exp (-β * p) * F q ≤ f (pairRepresented q) := by
    dsimp only [F, f, quotientZetaTerm, p]
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsize : (minLeafCount (pairRepresented q).1 : ℝ) ≤
        (minLeafCount q.1.1 : ℝ) + (minLeafCount q.2.1 : ℝ) + (Term.pair.leafCount : ℝ) := by
      exact_mod_cast minLeafCount_pairRepresented_le q
    linarith only [mul_le_mul_of_nonpos_left hsize (neg_nonpos.mpr hβ)]
  have hmul := (hF.mul_left (Real.exp (-β * p))).tsum_le_tsum hle hpair
  rw [tsum_mul_left, ← hs.tsum_mul_tsum hs hF] at hmul
  have hinj := Summable.tsum_le_tsum_of_inj pairRepresented pairRepresented_injective
    (fun c _ => quotientZetaTerm_nonneg β c) (fun _ => le_rfl) hpair hs
  have hquad := hmul.trans hinj
  have hpos : 0 < quotientZeta β := by
    let c : RepresentedBehavior := ⟨Algebra.denote .k, ⟨.k, rfl⟩⟩
    exact (quotientZetaTerm_pos β c).trans_le (hs.le_tsum c fun a _ => quotientZetaTerm_nonneg β a)
  change Real.exp (-β * p) * (quotientZeta β * quotientZeta β) ≤ quotientZeta β at hquad
  have hcancel : Real.exp (-β * p) * quotientZeta β ≤ 1 := by
    by_contra! h
    have hstrict := mul_lt_mul_of_pos_right h hpos
    rw [one_mul, mul_assoc] at hstrict
    exact hstrict.not_ge hquad
  have hmult := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos (β * p)).le
  rw [← mul_assoc, ← Real.exp_add, show β * p + -β * p = 0 by ring,
    Real.exp_zero, one_mul, mul_one] at hmult
  exact hmult

/-- The semantic quotient series converges at its critical exponent. -/
theorem summable_quotientZetaTerm_critical : Summable (quotientZetaTerm betaCritHstar) := by
  apply summable_of_sum_le (c := Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)))
    (quotientZetaTerm_nonneg _)
  intro s
  let β := betaCritHstar
  have hs : Continuous (fun t : ℝ => ∑ c ∈ s, quotientZetaTerm t c) :=
    continuous_finsetSum _ fun c _ =>
      Real.continuous_exp.comp (continuous_neg.mul continuous_const)
  have hb : Continuous (fun t : ℝ => Real.exp (t * (Term.pair.leafCount : ℝ))) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  let _ : (𝓝[Set.Ioi β] β).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hm : ∀ᶠ t in 𝓝[Set.Ioi β] β, t ∈ Set.Ioi β := self_mem_nhdsWithin
  refine le_of_tendsto_of_tendsto hs.continuousAt.continuousWithinAt
    hb.continuousAt.continuousWithinAt (hm.mono fun t ht => ?_)
  have ht' : β < t := ht
  have htSum := summable_quotientZetaTerm_of_gt ht'
  exact (htSum.sum_le_tsum s fun c _ => quotientZetaTerm_nonneg t c).trans
    (quotientZeta_le_exp_pair_of_summable (betaCritHstar_pos.le.trans ht'.le) htSum)

/-- The normalized cumulative class count vanishes at the critical exponent. -/
theorem tendsto_cumClassCount_exp_neg_critical :
    Tendsto (fun n : ℕ => (cumClassCount n : ℝ) * Real.exp (-betaCritHstar * (n : ℝ)))
      atTop (𝓝 0) :=
  tendsto_cumClassCount_exp_neg_of_summable betaCritHstar_pos summable_quotientZetaTerm_critical

/-- A uniform positive lower prefactor at the critical exponent implies
boundary divergence. -/
theorem not_summable_quotientZetaTerm_critical_of_lower {a : ℝ} (ha : 0 < a)
    (hlow : ∀ᶠ n : ℕ in atTop, a * Real.exp (betaCritHstar * n) ≤ (cumClassCount n : ℝ)) :
    ¬ Summable (quotientZetaTerm betaCritHstar) := by
  intro hs
  have hlim := tendsto_cumClassCount_exp_neg_of_summable betaCritHstar_pos hs
  have hle : a ≤ 0 := ge_of_tendsto hlim (hlow.mono fun n hn => by
    have hm := mul_le_mul_of_nonneg_right hn (Real.exp_pos (-betaCritHstar * n)).le
    rw [mul_assoc, ← Real.exp_add, show betaCritHstar * n + -betaCritHstar * n = 0 by ring,
      Real.exp_zero, mul_one] at hm
    exact hm)
  exact ha.not_ge hle

/-- The two-sided pure exponential envelope cannot hold for the semantic
quotient. Its exponent would have to be at least the entropy limit by the
upper estimate, contradicting the vanishing critical prefactor. -/
theorem not_eventually_cumClassCount_exp_band {b lo hi : ℝ}
    (hb : 1 < b) (hlo : 0 < lo) (hhi : 0 < hi) :
    ¬ (∀ᶠ n : ℕ in atTop,
      lo * b ^ n ≤ (cumClassCount n : ℝ) ∧ (cumClassCount n : ℝ) ≤ hi * b ^ n) := by
  intro hband
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hlog : Tendsto (fun n : ℕ => Real.log hi / (n : ℝ) + Real.log b) atTop
      (𝓝 (Real.log b)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := Real.log b) (f := atTop))
  have hrate : betaCritHstar ≤ Real.log b := by
    refine le_of_tendsto_of_tendsto tendsto_log_cumClassCount_div hlog ?_
    filter_upwards [hband, eventually_ge_atTop 1] with n hn h1
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h1)
    have hq0 : 0 < (cumClassCount n : ℝ) := by exact_mod_cast cumClassCount_pos h1
    have hle := Real.log_le_log hq0 hn.2
    rw [Real.log_mul hhi.ne' (pow_pos hb0 _).ne', Real.log_pow] at hle
    apply (div_le_iff₀ hn0).mpr
    convert hle using 1
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', mul_comm (Real.log b)]
  apply not_summable_quotientZetaTerm_critical_of_lower hlo _ summable_quotientZetaTerm_critical
  filter_upwards [hband] with n hn
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))) hlo.le).trans ?_
  simpa only [mul_comm (Real.log b) (n : ℝ), Real.exp_nat_mul, Real.exp_log hb0] using hn.1

/-- Exact exponential upper bound for every `n : ℕ`:
`cumClassCount n ≤ exp (betaCritHstar * (n + Term.pair.leafCount))`. -/
theorem cumClassCount_le_exp_betaCritHstar (n : ℕ) :
    (cumClassCount n : ℝ) ≤ Real.exp (betaCritHstar * ((n + Term.pair.leafCount : ℕ) : ℝ)) :=
  feketeEntropy_eq_betaCritHstar ▸ cumClassCount_le_exp_feketeEntropy n

/-- Supremum characterization of the semantic entropy rate:
`betaCritHstar = ⨆ n : ℕ, log (cumClassCount n) / (n + Term.pair.leafCount)`. -/
theorem betaCritHstar_eq_iSup_log_cumClassCount :
    betaCritHstar =
      ⨆ n : ℕ, Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ) := by
  have hle : ∀ n : ℕ,
      Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ) ≤ betaCritHstar :=
    fun n => feketeEntropy_eq_betaCritHstar ▸ log_cumClassCount_div_le_feketeEntropy n
  have hbdd : BddAbove (Set.range fun n : ℕ =>
      Real.log (cumClassCount n : ℝ) / ((n + Term.pair.leafCount : ℕ) : ℝ)) :=
    ⟨betaCritHstar, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  refine le_antisymm ?_ (ciSup_le hle)
  exact le_of_tendsto tendsto_log_cumClassCount_div_add_pair
    (Eventually.of_forall fun n => le_ciSup hbdd n)

/-- **Exact geometric-series singularity bound:** For all `β > betaCritHstar`,
`quotientZeta β ≤ exp (betaCritHstar * Term.pair.leafCount) / (1 - exp (-(β - betaCritHstar)))`. -/
theorem quotientZeta_le_geometric {β : ℝ} (hβ : betaCritHstar < β) :
    quotientZeta β ≤
      Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)) /
        (1 - Real.exp (-(β - betaCritHstar))) := by
  rw [← feketeEntropy_eq_betaCritHstar] at hβ ⊢
  exact (quotientZeta_summable_and_bound_of_gt_fekete hβ).2

/-- **At-most-simple-pole singularity bound:** For all `β > betaCritHstar`,
`quotientZeta β ≤ exp (betaCritHstar * Term.pair.leafCount) * (1 / (β - betaCritHstar) + 1)`.
In particular, `(β - betaCritHstar) * quotientZeta β` remains bounded as `β → betaCritHstar⁺`. -/
theorem quotientZeta_le_simple_pole {β : ℝ} (hβ : betaCritHstar < β) :
    quotientZeta β ≤
      Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)) *
        (1 / (β - betaCritHstar) + 1) := by
  have hx : 0 < β - betaCritHstar := sub_pos.mpr hβ
  have hexp_ge : 1 + (β - betaCritHstar) ≤ Real.exp (β - betaCritHstar) := by
    linarith [Real.add_one_le_exp (β - betaCritHstar)]
  have hexp_neg_le : Real.exp (-(β - betaCritHstar)) ≤ (1 + (β - betaCritHstar))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have h1m_ge : (β - betaCritHstar) / (1 + (β - betaCritHstar)) ≤
      1 - Real.exp (-(β - betaCritHstar)) := by
    have h1 : (β - betaCritHstar) / (1 + (β - betaCritHstar)) =
        1 - (1 + (β - betaCritHstar))⁻¹ := by
      have hne : (1 + (β - betaCritHstar)) ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  have hinv_le : (1 - Real.exp (-(β - betaCritHstar)))⁻¹ ≤ 1 / (β - betaCritHstar) + 1 := by
    have hpos_l : 0 < (β - betaCritHstar) / (1 + (β - betaCritHstar)) :=
      div_pos hx (by linarith)
    have hinv := inv_anti₀ hpos_l h1m_ge
    have heq : ((β - betaCritHstar) / (1 + (β - betaCritHstar)))⁻¹ =
        1 / (β - betaCritHstar) + 1 := by
      have hne : (β - betaCritHstar) ≠ 0 := hx.ne'
      field_simp [hne]
    rwa [heq] at hinv
  calc
    quotientZeta β
        ≤ Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)) /
            (1 - Real.exp (-(β - betaCritHstar))) := quotientZeta_le_geometric hβ
    _ = Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)) *
            (1 - Real.exp (-(β - betaCritHstar)))⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp (betaCritHstar * (Term.pair.leafCount : ℝ)) *
            (1 / (β - betaCritHstar) + 1) :=
          mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le

end Hstar.Diffusion
