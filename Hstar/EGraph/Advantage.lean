module

public import Hstar.Diffusion.LevinCoding
public import Hstar.Diffusion.Quadratic.LevinSearch
public import Hstar.EGraph.Atlas

/-!
# Quantitative E-graph advantages: quotient Levin speedup and congruence amplification

Proves two quantitative separation theorems supporting persistent extensional
E-graph atlases (Targets **E1** and **E3** in `doc/extensional-atlas.md`):

1. **E1 — Quotient vs. raw Levin universal search speedup:**
   For any normalizable combinatory grammar `G : GrammarWeights`
   (`4 * G.app * G.leafWeight ≤ 1`), compare Levin universal search over raw
   syntax (`rawPrior G t = G.weight t / G.totalWeight`) against Levin universal
   search over the behavioral quotient (`quotientPrior G c = G.fiberWeight c.1 / G.totalWeight`):
   - **Exact ratio (`quotient_levinWork_ratio`):**
     `levinWork (rawPrior G) T t = (G.fiberWeight c.1 / G.weight t) * levinWork (quotientPrior G) T c`.
   - **Universal exponential neutral-wrapping speedup
     (`quotient_levinSearch_neutral_speedup`):** For every term `t` denoting `c`
     and every runtime `T`, quotient Levin search reaches allowance `T + 1` on
     `c` in cumulative work at most
     `4 * (1 - G.delta)^t.leafCount * levinWork (rawPrior G) T t`.
   - **Factorial right-core speedup (`quotient_levinSearch_factorial_speedup`):**
     For every `k ≥ 2`, there exists a high-complexity behavior `c`
     (`k * 2^k / 4 ≤ minLeafCount c.1`) and a right-core representative `t` of
     `c` such that for every normalizable `G` and every runtime `T`, quotient
     Levin search beats raw Levin work on `t` by a factor of at least
     `(2^k)! / 4`.
2. **E3 — Exponential congruence amplification from a single external equality:**
   Importing one externally certified equality `u = v` (`u ≠ v`, `denoteTerm u = denoteTerm v`)
   into an `Atlas` (`Atlas.ofEq huv`) collapses a `Finset Term` of cardinality
   `2^n` into a single congruence class (`congruence_amplification_exp`),
   simultaneously resolving `(2^n)^2 = 4^n` ordered queries in `PosClosure`.
   Instantiated concretely with the extensional identity `S K K = S K S` in
   `congruence_amplification_extensional_concrete`.
-/

@[expose] public section
noncomputable section

namespace Hstar.EGraph

open Hstar.Diffusion
open Hstar.Diffusion.Quadratic
open Hstar.Observation (Behavior)

/-! ### E1: Quotient vs. raw Levin universal search speedup -/

/-- Normalized raw syntax prior `G.weight t / G.totalWeight` on `Term`. -/
def rawPrior (G : GrammarWeights) (t : Term) : ℝ :=
  G.weight t / G.totalWeight

/-- Normalized behavioral quotient prior `G.fiberWeight c.1 / G.totalWeight`
on `RepresentedBehavior`. -/
def quotientPrior (G : GrammarWeights) (c : RepresentedBehavior) : ℝ :=
  G.fiberWeight c.1 / G.totalWeight

theorem rawPrior_pos (G : GrammarWeights) (critical : 4 * G.app * G.leafWeight ≤ 1)
    (t : Term) : 0 < rawPrior G t :=
  div_pos (G.weight_pos t) (G.totalWeight_pos critical)

theorem quotientPrior_nonneg (G : GrammarWeights) (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : RepresentedBehavior) : 0 ≤ quotientPrior G c :=
  div_nonneg (G.fiberWeight_nonneg c.1) (G.totalWeight_pos critical).le

theorem quotientPrior_pos (G : GrammarWeights) (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : RepresentedBehavior) : 0 < quotientPrior G c :=
  div_pos (G.fiberWeight_pos critical c.2) (G.totalWeight_pos critical)

theorem quotientPrior_summable (G : GrammarWeights) (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (quotientPrior G) :=
  (G.summable_fiberWeight_represented critical).div_const G.totalWeight

theorem quotientPrior_tsum_eq_one (G : GrammarWeights)
    (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' c : RepresentedBehavior, quotientPrior G c = 1 := by
  unfold quotientPrior
  rw [tsum_div_const, G.tsum_fiberWeight_represented critical,
    div_self (G.totalWeight_pos critical).ne']

/-- Exact quotient-vs-raw Levin work identity: raw Levin work on a
representative `t` of `c` equals the fiber degeneracy `Z_c / w(t)` times
quotient Levin work on `c`. -/
theorem quotient_levinWork_ratio (G : GrammarWeights)
    (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : RepresentedBehavior} {t : Term} (ht : (Algebra.denote t : Behavior) = c.1)
    (T : ℕ) :
    levinWork (rawPrior G) T t =
      (G.fiberWeight c.1 / G.weight t) * levinWork (quotientPrior G) T c := by
  unfold levinWork rawPrior quotientPrior
  have hZ : G.totalWeight ≠ 0 := (G.totalWeight_pos critical).ne'
  have hw : G.weight t ≠ 0 := (G.weight_pos t).ne'
  have hfib : G.fiberWeight c.1 ≠ 0 := (G.fiberWeight_pos critical ⟨t, ht⟩).ne'
  field_simp [hZ, hw, hfib]

/-- **E1 (Universal exponential quotient speedup):** For every normalizable
grammar `G`, every term `t` denoting `c`, and every runtime `T`, Levin universal
search on the behavioral quotient reaches allowance `T + 1` on `c` in cumulative
work at most `4 * (1 - G.delta)^t.leafCount * levinWork (rawPrior G) T t`. -/
theorem quotient_levinSearch_neutral_speedup (G : GrammarWeights)
    (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : RepresentedBehavior} {t : Term} (ht : (Algebra.denote t : Behavior) = c.1)
    (T : ℕ) :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance (quotientPrior G) m c ∧
      cumulWork (quotientPrior G) m ≤
        4 * (1 - G.delta) ^ t.leafCount * levinWork (rawPrior G) T t := by
  obtain ⟨m, hall, hwork⟩ := levinSearch_optimal
    (quotientPrior_nonneg G critical)
    (quotientPrior_summable G critical)
    (quotientPrior_tsum_eq_one G critical).le
    (quotientPrior_pos G critical c) T
  refine ⟨m, hall, hwork.trans ?_⟩
  rw [quotient_levinWork_ratio G critical ht T]
  have h1md_pos : 0 < 1 - G.delta := G.one_sub_delta_pos critical
  have hpow_pos : 0 < (1 - G.delta) ^ t.leafCount := pow_pos h1md_pos _
  have hdeg := G.fiber_degeneracy_ratio_ge critical ht
  rw [zpow_neg, zpow_natCast] at hdeg
  have hmul_one : (1 : ℝ) ≤ (1 - G.delta) ^ t.leafCount * (G.fiberWeight c.1 / G.weight t) := by
    have h := mul_le_mul_of_nonneg_left hdeg hpow_pos.le
    rwa [mul_inv_cancel₀ hpow_pos.ne'] at h
  have hq_nonneg : 0 ≤ levinWork (quotientPrior G) T c := by
    unfold levinWork
    exact div_nonneg (Nat.cast_nonneg _) (quotientPrior_nonneg G critical c)
  have h1 : levinWork (quotientPrior G) T c ≤
      ((1 - G.delta) ^ t.leafCount * (G.fiberWeight c.1 / G.weight t)) *
        levinWork (quotientPrior G) T c := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hmul_one hq_nonneg
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
  simpa [mul_assoc] using h2

/-- **E1 (Factorial right-core quotient speedup):** For every `k ≥ 2`, there
exists a high-complexity behavior `c` (`k * 2^k / 4 ≤ minLeafCount c.1`) and a
right-core representative `t` of `c` such that for every normalizable grammar
`G` and every runtime `T`, quotient Levin search beats raw Levin work on `t` by
a factor of at least `(2^k)! / 4`. -/
theorem quotient_levinSearch_factorial_speedup (k : ℕ) (hk : 2 ≤ k) :
    ∃ (c : RepresentedBehavior) (t : Term),
      k * 2 ^ k / 4 ≤ minLeafCount c.1 ∧
      t.IsRightCore ∧
      (Algebra.denote t : Behavior) = c.1 ∧
      ∀ (G : GrammarWeights) (_critical : 4 * G.app * G.leafWeight ≤ 1) (T : ℕ),
        ∃ m : ℕ,
          T + 1 ≤ phaseAllowance (quotientPrior G) m c ∧
          ((2 ^ k).factorial : ℝ) * cumulWork (quotientPrior G) m ≤
            4 * levinWork (rawPrior G) T t := by
  obtain ⟨c, L, S, hmin, _, hS_mem, hS_wt, hfact, _⟩ :=
    BitstringAntichain.exists_highComplexity_exp_rightCore_multiplicity k hk
  have hS_pos : 0 < S.card := lt_of_lt_of_le (Nat.factorial_pos _) hfact
  obtain ⟨t, htS⟩ := Finset.card_pos.mp hS_pos
  have ht_info := hS_mem t htS
  refine ⟨c, t, hmin, ht_info.1, ht_info.2.1, fun G critical T => ?_⟩
  obtain ⟨m, hall, hwork⟩ := levinSearch_optimal
    (quotientPrior_nonneg G critical)
    (quotientPrior_summable G critical)
    (quotientPrior_tsum_eq_one G critical).le
    (quotientPrior_pos G critical c) T
  refine ⟨m, hall, ?_⟩
  have hsum_le : ∑ r ∈ S, G.fiberTermWeight c.1 r ≤ G.fiberWeight c.1 :=
    (G.summable_fiberTermWeight critical c.1).sum_le_tsum S fun r _ =>
      G.fiberTermWeight_nonneg c.1 r
  have hsum_eq : ∑ r ∈ S, G.fiberTermWeight c.1 r = (S.card : ℝ) * G.weight t := by
    have hconst : ∀ r ∈ S, G.fiberTermWeight c.1 r = G.weight t := fun r hr => by
      have hden := (hS_mem r hr).2.1
      rw [GrammarWeights.fiberTermWeight, ite_eq_left hden]
      exact hS_wt G hr htS
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum_le
  have hfact_real : ((2 ^ k).factorial : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hfact
  have hdeg : ((2 ^ k).factorial : ℝ) ≤ G.fiberWeight c.1 / G.weight t := by
    rw [le_div_iff₀ (G.weight_pos t)]
    exact (mul_le_mul_of_nonneg_right hfact_real (G.weight_pos t).le).trans hsum_le
  rw [quotient_levinWork_ratio G critical ht_info.2.1 T]
  have hq_nonneg : 0 ≤ levinWork (quotientPrior G) T c := by
    unfold levinWork
    exact div_nonneg (Nat.cast_nonneg _) (quotientPrior_nonneg G critical c)
  have h1 := mul_le_mul_of_nonneg_left hwork (Nat.cast_nonneg ((2 ^ k).factorial))
  have h2 := mul_le_mul_of_nonneg_right hdeg hq_nonneg
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
  have hrew : ((2 ^ k).factorial : ℝ) * (4 * levinWork (quotientPrior G) T c) =
      4 * (((2 ^ k).factorial : ℝ) * levinWork (quotientPrior G) T c) :=
    mul_left_comm _ _ _
  rw [hrew] at h1
  exact h1.trans h3

/-! ### E3: Exponential congruence amplification from a single imported equality -/

/-- Binary choice spine of length `n`: at each position, applies either `u`
(`false`) or `v` (`true`) to the suffix spine ending at `.s`. -/
def choiceSpine (u v : Term) : {n : ℕ} → (Fin n → Bool) → Term
  | 0, _ => .s
  | _ + 1, bs => .app (if bs 0 then v else u) (choiceSpine u v (fun i => bs i.succ))

theorem choiceSpine_injective {u v : Term} (hne : u ≠ v) (n : ℕ) :
    Function.Injective (choiceSpine u v (n := n)) := by
  induction n with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro a b hab
    simp only [choiceSpine, Term.app.injEq] at hab
    have h0 : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      · rfl
      · exact (hne hab.1).elim
      · exact (hne hab.1.symm).elim
      · rfl
    have hrest : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) := ih hab.2
    funext i
    refine Fin.cases h0 (fun j => congrFun hrest j) i

/-- Importing a single equality `u = v` into an atlas derives equality between
every pair of `choiceSpine u v` terms of length `n`. -/
theorem choiceSpine_derivesEq {u v : Term} (huv : denoteTerm u = denoteTerm v) (n : ℕ)
    (a b : Fin n → Bool) :
    DerivesEq (Atlas.ofEq huv).pos (choiceSpine u v a) (choiceSpine u v b) := by
  have huv_eq : DerivesEq (Atlas.ofEq huv).pos u v :=
    ⟨.base (Or.inl rfl), .base (Or.inr rfl)⟩
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    have hhead : DerivesEq (Atlas.ofEq huv).pos (if a 0 then v else u) (if b 0 then v else u) := by
      cases a 0 <;> cases b 0
      · exact .refl _ _
      · exact huv_eq
      · exact huv_eq.symm
      · exact .refl _ _
    exact hhead.app (ih (fun i => a i.succ) (fun i => b i.succ))

/-- **E3 (Exponential congruence amplification):** For any two syntactically
distinct terms `u ≠ v` with equal `H*` denotation, importing the single equality
`Atlas.ofEq huv` collapses a `Finset Term` of cardinality `2^n` into a single
equivalence class, resolving all `4^n` ordered pairs in `S ×ˢ S` via congruence. -/
theorem congruence_amplification_exp {u v : Term} (hne : u ≠ v)
    (huv : denoteTerm u = denoteTerm v) (n : ℕ) :
    ∃ S : Finset Term,
      S.card = 2 ^ n ∧
      (S ×ˢ S).card = 4 ^ n ∧
      ∀ p ∈ S ×ˢ S, DerivesEq (Atlas.ofEq huv).pos p.1 p.2 := by
  classical
  let S : Finset Term := Finset.univ.image (choiceSpine u v (n := n))
  have hcard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (choiceSpine_injective hne n),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine ⟨S, hcard, ?_, ?_⟩
  · rw [Finset.card_product, hcard, ← mul_pow]; rfl
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_image.mp hp1 with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hb⟩
    rw [← ha, ← hb]
    exact choiceSpine_derivesEq huv n a b

/-- Concrete `H*` extensional identity witness: `S K K = S K S` (both denote the
identity combinator, yet they are syntactically distinct). -/
def skkTerm : Term := .app (.app .s .k) .k
def sksTerm : Term := .app (.app .s .k) .s

theorem skkTerm_ne_sksTerm : skkTerm ≠ sksTerm := by
  intro h
  cases h

theorem denoteTerm_skk_eq_sks : denoteTerm skkTerm = denoteTerm sksTerm := by
  apply Observation.Behavior.ext
  intro x
  change Behavior.app (denoteTerm (.app (.app .s .k) .k)) x =
    Behavior.app (denoteTerm (.app (.app .s .k) .s)) x
  have h1 : Behavior.app (denoteTerm (.app (.app .s .k) .k)) x = x := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) CombinatoryAlgebra.k) x = x
    rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
  have h2 : Behavior.app (denoteTerm (.app (.app .s .k) .s)) x = x := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.s : Behavior) CombinatoryAlgebra.k) CombinatoryAlgebra.s) x = x
    rw [CombinatoryAlgebra.app_s, CombinatoryAlgebra.app_k]
  rw [h1, h2]

/-- Concrete instantiation of **E3**: importing the single extensional identity
`S K K = S K S` collapses `2^n` pairwise distinct SKJ terms into one equivalence
class and resolves `4^n` ordered queries in `Atlas.PosClosure`. -/
theorem congruence_amplification_extensional_concrete (n : ℕ) :
    ∃ S : Finset Term,
      S.card = 2 ^ n ∧
      (S ×ˢ S).card = 4 ^ n ∧
      ∀ p ∈ S ×ˢ S, DerivesEq (Atlas.ofEq denoteTerm_skk_eq_sks).pos p.1 p.2 :=
  congruence_amplification_exp skkTerm_ne_sksTerm denoteTerm_skk_eq_sks n

end Hstar.EGraph
