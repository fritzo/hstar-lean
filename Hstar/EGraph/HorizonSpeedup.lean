module

public import Hstar.EGraph.KnuthBendix
public import Hstar.EGraph.BottomUp
public import Hstar.Diffusion.QuotientZeta

/-!
# Linear-complexity horizon deduplication speedup

Formalizes Target 1C from `doc/enumeration-speedup.md`: comparing enumeration up
to complexity `C = d₂` deduplicated by `KBStep kSchematic G₁` (covering depth
`d₁ < d₂`) against `KBStep kSchematic G₂` (covering depth `d₂`), where both
E-graphs sit within a 10% compaction band of the semantic optimum
`cumClassCount`.

Main results:
1. **`termWeight_eq_leafCount` & `kbBall_card_le_of_covers`:**
   Every `KBStep R G`-normal form represented in `G` is a canonical
   `extractMin` representative, so covering horizon `d₂` caps the deduplicated
   search space at `m₂` classes (without requiring confluence).
2. **`sum_nonK_weighted_lower` (summation by parts):**
   Because every `K`-application canonical rep `.app .k a` of leaf count `i`
   extracts a canonical rep `a` of leaf count `i - 1`, the weighted non-`K`
   canonical-rep series satisfies
   `∑ i ≤ M, n_nonK(i) * b⁻¹^i ≥ (1 - 1/b)^2 * ∑ k < M, N(k) * b⁻¹^k`.
   No shell-smoothness assumption on `q(i)` is needed.
3. **`horizon_convolution_speedup` & `horizon_two_x_speedup`:**
   Under exponential cumulative growth `c₁ * b^k ≤ cumClassCount k ≤ c₂ * b^k`
   (`b > 1`), whenever `G₁` covers `≤ d₁` with max distilled-rule LHS weight
   `≤ d₁` and `G₂` covers `≤ d₂` (`d₂ - d₁ ≥ Δ` with `(11/10) * c₂ * b⁻¹^Δ < c₁`),
   enumerating up to `C = d₂` with `G₁` visits `Ω(d₁) * cumClassCount d₂`
   irreducible normal forms versus at most `(11/10) * cumClassCount d₂` for
   `G₂`—yielding a sustained `≥ 2×` (in fact `Ω(d₁)`) marginal speedup.
4. **`rawShell_convolution_ratio_one` (Catalan caveat):**
   On Catalan-like tree counts (`rawShell`), single-shell convolution has exact
   ratio `1` rather than `Ω(d)`, explaining why the `Ω(d)` blowup is linked to
   the divergence of `∑ q(i) b_*⁻¹^i` (the boundary behavior of
   `quotientZeta betaCritHstar`).
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)
open Hstar.Diffusion
open scoped BigOperators

/-! ### 1. Leaf-count balls and `KBStep`-irreducible normal forms -/

theorem termWeight_eq_leafCount (t : Term) : termWeight t = t.leafCount := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx => simp [termWeight, Term.leafCount_app, ihf, ihx]

theorem leafCount_le_of_termLe {t₁ t₂ : Term} (h : termLe t₁ t₂) :
    t₁.leafCount ≤ t₂.leafCount := by
  rw [← termWeight_eq_leafCount, ← termWeight_eq_leafCount]
  rcases h with hlt | rfl
  · exact termWeight_le_of_termLt hlt
  · exact le_rfl

/-- All raw SKJ terms with leaf count at most `d`. -/
def rawBall (d : ℕ) : Finset Term :=
  (Finset.range d).biUnion rawShell

theorem mem_rawBall_iff (d : ℕ) (t : Term) :
    t ∈ rawBall d ↔ t.leafCount ≤ d := by
  unfold rawBall
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_rawShell_iff]
  constructor
  · rintro ⟨k, hk, hleaf⟩
    omega
  · intro hle
    have hpos := t.leafCount_pos
    exact ⟨t.leafCount - 1, by omega, by omega⟩

open Classical in
/-- All `KBStep R G`-irreducible terms of leaf count at most `d`. -/
noncomputable def kbBall (R : SchematicSystem) {m : Nat} (G : FiniteEGraph m) (d : ℕ) :
    Finset Term :=
  (rawBall d).filter fun t => KBIrreducible R G t

theorem mem_kbBall_iff {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {d : ℕ} {t : Term} :
    t ∈ kbBall R G d ↔ t.leafCount ≤ d ∧ KBIrreducible R G t := by
  classical
  simp [kbBall, mem_rawBall_iff]

/-- E-graph `G` covers all terms up to leaf count `d`. -/
def CoversHorizon {m : Nat} (G : FiniteEGraph m) (d : ℕ) : Prop :=
  ∀ t : Term, t.leafCount ≤ d → ∃ c : Fin m, Represents G t c

/-- Every distilled rule in `G` has LHS leaf count at most `d`. -/
def MaxRuleWeight {m : Nat} (G : FiniteEGraph m) (d : ℕ) : Prop :=
  ∀ r ∈ distillRules G, r.1.1.leafCount + r.1.2.leafCount ≤ d

/-- If `G` covers leaf count `≤ d`, then `kbBall R G d` has at most `m` terms. -/
theorem kbBall_card_le_of_covers {R : SchematicSystem} {m : Nat} {G : FiniteEGraph m} {d : ℕ}
    (hcov : CoversHorizon G d) : (kbBall R G d).card ≤ m :=
  kbIrreducible_represented_card_le G (kbBall R G d)
    (fun _ ht => (mem_kbBall_iff.mp ht).2)
    (fun t ht => hcov t (mem_kbBall_iff.mp ht).1)

/-! ### 2. Canonical representatives by leaf count and summation by parts -/

/-- All canonical `extractMin` representatives of `G`. -/
def canonReps {m : Nat} (G : FiniteEGraph m) : Finset Term :=
  (Finset.univ : Finset (Fin m)).biUnion fun c => (extractMin G c).toFinset

theorem mem_canonReps_iff {m : Nat} {G : FiniteEGraph m} {t : Term} :
    t ∈ canonReps G ↔ ∃ c : Fin m, extractMin G c = some t := by
  simp [canonReps]

/-- Canonical representatives of `G` with leaf count exactly `i`. -/
def canonRepsAt {m : Nat} (G : FiniteEGraph m) (i : ℕ) : Finset Term :=
  (canonReps G).filter fun t => t.leafCount = i

/-- Canonical representatives of `G` with leaf count at most `k`. -/
def canonRepsLe {m : Nat} (G : FiniteEGraph m) (k : ℕ) : Finset Term :=
  (canonReps G).filter fun t => t.leafCount ≤ k

/-- At covered sizes every irreducible candidate is one of the extracted
representatives of that size or smaller. -/
theorem kbBall_subset_canonRepsLe_of_covers {R : SchematicSystem} {m : ℕ}
    {G : FiniteEGraph m} {d j : ℕ} (hcov : CoversHorizon G d) (hj : j ≤ d) :
    kbBall R G j ⊆ canonRepsLe G j := by
  intro t ht
  obtain ⟨hsize, hirr⟩ := mem_kbBall_iff.mp ht
  obtain ⟨c, hc⟩ := hcov t (hsize.trans hj)
  exact Finset.mem_filter.mpr
    ⟨mem_canonReps_iff.mpr ⟨c, eq_extractMin_of_kbIrreducible_represents hirr hc⟩, hsize⟩

/-- Non-`K`-application canonical representatives of `G` with leaf count `i`. -/
def canonNonKAt {m : Nat} (G : FiniteEGraph m) (i : ℕ) : Finset Term :=
  (canonRepsAt G i).filter fun t => isKApp t = false

theorem canonRepsAt_zero {m : Nat} (G : FiniteEGraph m) :
    (canonRepsAt G 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have hleaf : t.leafCount = 0 := (Finset.mem_filter.mp ht).2
  have hpos := t.leafCount_pos
  omega

theorem canonRepsLe_card_eq_sum {m : Nat} (G : FiniteEGraph m) (k : ℕ) :
    (canonRepsLe G k).card = ∑ i ∈ Finset.range (k + 1), (canonRepsAt G i).card := by
  have heq : canonRepsLe G k = (Finset.range (k + 1)).biUnion (canonRepsAt G) := by
    ext t
    simp only [canonRepsLe, canonRepsAt, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨ht, hle⟩
      exact ⟨t.leafCount, by omega, ht, rfl⟩
    · rintro ⟨i, hi, ht, hleaf⟩
      exact ⟨ht, by omega⟩
  rw [heq, Finset.card_biUnion]
  intro i _ j _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t h1 h2
  have e1 := (Finset.mem_filter.mp h1).2
  have e2 := (Finset.mem_filter.mp h2).2
  exact hne (e1.symm.trans e2)

/-- Soundness + horizon coverage implies `cumClassCount k ≤ (canonRepsLe G k).card`
for every `k ≤ d`. -/
theorem cumClassCount_le_canonRepsLe {m : Nat} {G : FiniteEGraph m} {d k : ℕ}
    (hcov : CoversHorizon G d) (hk : k ≤ d) :
    cumClassCount k ≤ (canonRepsLe G k).card := by
  classical
  have hex : ∀ c ∈ cumClassFinset k,
      ∃ r ∈ canonRepsLe G k, denoteTerm r = c.1 := by
    intro c hc
    have hmin : minLeafCount c.1 ≤ k := mem_cumClassFinset_iff.mp hc
    obtain ⟨t, ht_den, ht_leaf⟩ := exists_minLeafCount_rep c.2
    obtain ⟨e, he_rep⟩ := hcov t (by omega)
    obtain ⟨r, hr_eq, hr_rep, hr_le, _⟩ := extractMin_of_represents G he_rep
    refine ⟨r, Finset.mem_filter.mpr ⟨mem_canonReps_iff.mpr ⟨e, hr_eq⟩, ?_⟩, ?_⟩
    · exact (leafCount_le_of_termLe hr_le).trans (by omega)
    · exact (hr_rep.sound.trans he_rep.sound.symm).trans ht_den
  let f : {c // c ∈ cumClassFinset k} → Term := fun x => Classical.choose (hex x.1 x.2)
  have hf_mem : ∀ x, f x ∈ canonRepsLe G k := fun x => (Classical.choose_spec (hex x.1 x.2)).1
  have hf_den : ∀ x, denoteTerm (f x) = x.1.1 := fun x => (Classical.choose_spec (hex x.1 x.2)).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    rw [← hf_den x, ← hf_den y, hxy]
  calc
    cumClassCount k = (cumClassFinset k).card := rfl
    _ = (cumClassFinset k).attach.card := (Finset.card_attach).symm
    _ = ((cumClassFinset k).attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (canonRepsLe G k).card := by
      refine Finset.card_le_card ?_
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      exact hf_mem x

/-- Every `K`-application canonical rep of leaf count `i` has a canonical child
of leaf count `i - 1`, giving `n(i) ≤ n_nonK(i) + n(i - 1)`. -/
theorem canonRepsAt_card_le_nonK_add_prev {m : Nat} (G : FiniteEGraph m) {i : ℕ} (hi : 1 ≤ i) :
    (canonRepsAt G i).card ≤ (canonNonKAt G i).card + (canonRepsAt G (i - 1)).card := by
  let kSet := (canonRepsAt G i).filter fun t => isKApp t = true
  have hpart : (canonRepsAt G i).card = (canonNonKAt G i).card + kSet.card := by
    have hunion : canonRepsAt G i = canonNonKAt G i ∪ kSet := by
      ext t
      simp only [canonNonKAt, kSet, Finset.mem_union, Finset.mem_filter]
      cases isKApp t <;> simp
    have hdisj : Disjoint (canonNonKAt G i) kSet := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; cases e2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hk_le : kSet.card ≤ (canonRepsAt G (i - 1)).card := by
    have hsub : kSet ⊆ (canonRepsAt G (i - 1)).image (Term.app .k) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_at, ht_k⟩
      rcases Finset.mem_filter.mp ht_at with ⟨ht_rep, ht_leaf⟩
      cases t with
      | s | k | j => simp [isKApp] at ht_k
      | app f a =>
        cases f with
        | s | j | app _ _ => simp [isKApp] at ht_k
        | k =>
          obtain ⟨c, hc⟩ := mem_canonReps_iff.mp ht_rep
          obtain ⟨_, ca, _, _, hca⟩ := extractMin_subterm_closed G hc
          refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
            ⟨mem_canonReps_iff.mpr ⟨ca, hca⟩, ?_⟩, rfl⟩
          simp only [Term.leafCount_app, Term.leafCount_k] at ht_leaf
          omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Summation by parts for weighted `canonRepsAt` counts:
`∑_{i=0}^M n(i) b⁻¹^i = N(M) b⁻¹^M + (1 - 1/b) ∑_{k=0}^{M-1} N(k) b⁻¹^k`. -/
theorem sum_canonRepsAt_weighted_eq {m : Nat} (G : FiniteEGraph m) (b : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i =
      ((canonRepsLe G M).card : ℝ) * b⁻¹ ^ M +
        (1 - b⁻¹) * ∑ k ∈ Finset.range M, ((canonRepsLe G k).card : ℝ) * b⁻¹ ^ k := by
  induction M with
  | zero =>
    simp [canonRepsLe_card_eq_sum]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hdiff : ((canonRepsAt G (M + 1)).card : ℝ) =
        ((canonRepsLe G (M + 1)).card : ℝ) - ((canonRepsLe G M).card : ℝ) := by
      have h1 := canonRepsLe_card_eq_sum G (M + 1)
      have h2 := canonRepsLe_card_eq_sum G M
      rw [Finset.sum_range_succ] at h1
      have : (canonRepsLe G (M + 1)).card = (canonRepsLe G M).card + (canonRepsAt G (M + 1)).card := by
        omega
      have hcast : ((canonRepsLe G (M + 1)).card : ℝ) =
          ((canonRepsLe G M).card : ℝ) + ((canonRepsAt G (M + 1)).card : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hdiff, pow_succ]
    ring

/-- Weighted lower bound for non-`K` canonical reps via summation by parts. -/
theorem sum_nonK_weighted_lower {m : Nat} (G : FiniteEGraph m) {b : ℝ} (hb : 1 < b) (M : ℕ) :
    (1 - b⁻¹) ^ 2 * (∑ k ∈ Finset.range M, ((canonRepsLe G k).card : ℝ) * b⁻¹ ^ k) ≤
      ∑ i ∈ Finset.range (M + 1), ((canonNonKAt G i).card : ℝ) * b⁻¹ ^ i := by
  have hb0 : 0 < b := by linarith
  have h1mb : 0 ≤ 1 - b⁻¹ := by
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.le
    linarith
  have hstep :
      (1 - b⁻¹) * (∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i) ≤
        ∑ i ∈ Finset.range (M + 1), ((canonNonKAt G i).card : ℝ) * b⁻¹ ^ i := by
    have hsum_le :
        ∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i ≤
          (∑ i ∈ Finset.range (M + 1), ((canonNonKAt G i).card : ℝ) * b⁻¹ ^ i) +
            b⁻¹ * (∑ i ∈ Finset.range M, ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i) := by
      rw [Finset.sum_range_succ' (f := fun i => ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i),
        Finset.sum_range_succ' (f := fun i => ((canonNonKAt G i).card : ℝ) * b⁻¹ ^ i)]
      have h0 : (canonRepsAt G 0).card = 0 := canonRepsAt_zero G
      have h0_nk : (canonNonKAt G 0).card = 0 := by
        have hle : (canonNonKAt G 0).card ≤ (canonRepsAt G 0).card :=
          Finset.card_le_card (Finset.filter_subset (fun t => isKApp t = false) (canonRepsAt G 0))
        omega
      simp only [h0, h0_nk, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hcard : ((canonRepsAt G (k + 1)).card : ℝ) ≤
          ((canonNonKAt G (k + 1)).card : ℝ) + ((canonRepsAt G k).card : ℝ) := by
        exact_mod_cast canonRepsAt_card_le_nonK_add_prev G (i := k + 1) (by omega)
      have hpow : 0 ≤ b⁻¹ ^ (k + 1) := by positivity
      calc
        ((canonRepsAt G (k + 1)).card : ℝ) * b⁻¹ ^ (k + 1)
            ≤ (((canonNonKAt G (k + 1)).card : ℝ) + ((canonRepsAt G k).card : ℝ)) *
                b⁻¹ ^ (k + 1) := mul_le_mul_of_nonneg_right hcard hpow
        _ = ((canonNonKAt G (k + 1)).card : ℝ) * b⁻¹ ^ (k + 1) +
              b⁻¹ * (((canonRepsAt G k).card : ℝ) * b⁻¹ ^ k) := by rw [pow_succ']; ring
    have htail :
        ∑ i ∈ Finset.range M, ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i ≤
          ∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i := by
      rw [Finset.sum_range_succ]
      linarith [show (0 : ℝ) ≤ ((canonRepsAt G M).card : ℝ) * b⁻¹ ^ M by positivity]
    have hmul := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hb0.le)
    linarith
  have hsbp := sum_canonRepsAt_weighted_eq G b M
  have hle_sbp :
      (1 - b⁻¹) * ∑ k ∈ Finset.range M, ((canonRepsLe G k).card : ℝ) * b⁻¹ ^ k ≤
        ∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i := by
    rw [hsbp]
    linarith [show (0 : ℝ) ≤ ((canonRepsLe G M).card : ℝ) * b⁻¹ ^ M by positivity]
  calc
    (1 - b⁻¹) ^ 2 * (∑ k ∈ Finset.range M, ((canonRepsLe G k).card : ℝ) * b⁻¹ ^ k)
        = (1 - b⁻¹) * ((1 - b⁻¹) *
            ∑ k ∈ Finset.range M, ((canonRepsLe G k).card : ℝ) * b⁻¹ ^ k) := by ring
    _ ≤ (1 - b⁻¹) * (∑ i ∈ Finset.range (M + 1), ((canonRepsAt G i).card : ℝ) * b⁻¹ ^ i) :=
          mul_le_mul_of_nonneg_left hle_sbp h1mb
    _ ≤ ∑ i ∈ Finset.range (M + 1), ((canonNonKAt G i).card : ℝ) * b⁻¹ ^ i := hstep

/-! ### 3. Unmerged top-level pair convolution above horizon `d₁` -/

private theorem kbIrreducible_of_canonRep {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {t : Term} (ht : t ∈ canonReps G) :
    KBIrreducible kSchematic G t := by
  obtain ⟨c, hc⟩ := mem_canonReps_iff.mp ht
  intro u hu
  rcases hu with hr | hd
  · exact extractMin_R_irreducible hsat hc u hr
  · have hirr := extractMin_irreducible G t c hc
    have hne : canonBottomUp (distillLookup G) u = canonBottomUp (distillLookup G) t :=
      hd.preserves_canonBottomUp
    have hcan : canonBottomUp (distillLookup G) t = t := canonBottomUp_of_irreducible hirr
    have hlt : termLt u t := hd.distill_termLt
    -- Every `RewriteStep` from an irreducible term is impossible:
    have hno : ∀ {a b : Term}, Irreducible (distillLookup G) a →
        ¬ RewriteStep (distillLookup G) a b := by
      intro a b ha hstep
      induction hstep with
      | root hl => cases ha with | app _ _ hn => rw [hn] at hl; cases hl
      | appL _ ih => cases ha with | app hf _ _ => exact ih hf
      | appR _ ih => cases ha with | app _ hx _ => exact ih hx
    exact hno hirr hd

/-- Unmerged top-level pairs `(f, x)` drawn from `G`'s canonical representatives
with `d₁ < f.leafCount + x.leafCount ≤ d₂` and `isKApp f = false` are pairwise
distinct `KBStep kSchematic G`-irreducible terms in `kbBall kSchematic G d₂`. -/
theorem kbBall_card_ge_convolution_Icc {m : Nat} {G : FiniteEGraph m}
    (hsat : EGraphSaturated G kSchematic) {d₁ d₂ a M : ℕ}
    (hmax : MaxRuleWeight G d₁) (hM : M ≤ d₁) (hd : d₁ ≤ d₂) :
    ∑ i ∈ Finset.Icc a M,
        (canonNonKAt G i).card * ((canonRepsLe G (d₂ - i)).card - (canonRepsLe G (d₁ - i)).card) ≤
      (kbBall kSchematic G d₂).card := by
  let slice : ℕ → Finset Term := fun i =>
    (canonNonKAt G i ×ˢ (canonRepsLe G (d₂ - i) \ canonRepsLe G (d₁ - i))).image
      fun p => Term.app p.1 p.2
  have hsub : (Finset.Icc a M).biUnion slice ⊆ kbBall kSchematic G d₂ := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨i, hi, ht_s⟩
    have hi_le : i ≤ M := (Finset.mem_Icc.mp hi).2
    rcases Finset.mem_image.mp ht_s with ⟨⟨f, x⟩, hfx, rfl⟩
    rcases Finset.mem_product.mp hfx with ⟨hf, hx⟩
    rcases Finset.mem_filter.mp hf with ⟨hf_at, hf_nonk⟩
    rcases Finset.mem_filter.mp hf_at with ⟨hf_rep, hf_leaf⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hx_le2, hx_nle1⟩
    rcases Finset.mem_filter.mp hx_le2 with ⟨hx_rep, hx_leaf2⟩
    dsimp only at hf_nonk hf_leaf hx_leaf2 hx_nle1 hx_rep
    have hx_gt1 : d₁ - i < x.leafCount := by
      by_contra hle
      exact hx_nle1 (Finset.mem_filter.mpr ⟨hx_rep, by omega⟩)
    rw [mem_kbBall_iff]
    refine ⟨by simp only [Term.leafCount_app]; omega, ?_⟩
    have hf_irr := kbIrreducible_of_canonRep hsat hf_rep
    have hx_irr := kbIrreducible_of_canonRep hsat hx_rep
    intro u hu
    rcases hu with hr | hdist
    · cases hr with
      | root _ _ => simp [isKApp] at hf_nonk
      | appL hrf => exact hf_irr _ (Or.inl hrf)
      | appR hrx => exact hx_irr _ (Or.inl hrx)
    · cases hdist with
      | root hl =>
        have hmem := (distillLookup_eq_some_iff G).mp hl
        have hwt := hmax _ hmem
        simp only at hwt
        omega
      | appL hdf => exact hf_irr _ (Or.inr hdf)
      | appR hdx => exact hx_irr _ (Or.inr hdx)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc a M : Set ℕ) slice := by
    intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨⟨f₁, x₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨⟨f₂, x₂⟩, h2, heq⟩
    simp only [Term.app.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1).2
    exact hne (e1.symm.trans e2)
  have hcard : ∀ i ∈ Finset.Icc a M,
      (slice i).card =
        (canonNonKAt G i).card * ((canonRepsLe G (d₂ - i)).card - (canonRepsLe G (d₁ - i)).card) := by
    intro i _
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_sdiff]
      have hsub_le : canonRepsLe G (d₁ - i) ⊆ canonRepsLe G (d₂ - i) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_l⟩
        exact Finset.mem_filter.mpr ⟨hx_r, by omega⟩
      rw [Finset.inter_eq_left.mpr hsub_le]
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Term.app.injEq] at h
      exact Prod.ext h.1 h.2
  calc
    ∑ i ∈ Finset.Icc a M,
        (canonNonKAt G i).card * ((canonRepsLe G (d₂ - i)).card - (canonRepsLe G (d₁ - i)).card)
        = ∑ i ∈ Finset.Icc a M, (slice i).card :=
          Finset.sum_congr rfl fun i hi => (hcard i hi).symm
    _ = ((Finset.Icc a M).biUnion slice).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (kbBall kSchematic G d₂).card := Finset.card_le_card hsub

/-! ### Counts above the distilled rule limit -/

/-- Once distilled rules cannot reach the root, an application is irreducible
exactly when both children are irreducible and the function is not a
partially applied constant combinator. -/
theorem kbIrreducible_app_iff_of_maxRuleWeight {m : ℕ} {G : FiniteEGraph m}
    {d : ℕ} (hmax : MaxRuleWeight G d) {f x : Term} (hsize : d < f.leafCount + x.leafCount) :
    KBIrreducible kSchematic G (.app f x) ↔
      KBIrreducible kSchematic G f ∧ KBIrreducible kSchematic G x ∧ isKApp f = false := by
  constructor
  · intro h
    refine ⟨fun _ hf => h _ (KBStep.appL hf), fun _ hx => h _ (KBStep.appR hx), ?_⟩
    cases f with
    | s | k | j => rfl
    | app a b =>
      cases a with
      | s | j | app => rfl
      | k => exact (h b (Or.inl (KRuleStep.root b x))).elim
  · rintro ⟨hf, hx, hnon⟩ u (hr | hg)
    · cases hr with
      | root => simp [isKApp] at hnon
      | appL he => exact hf _ (Or.inl he)
      | appR he => exact hx _ (Or.inl he)
    · cases hg with
      | root he => exact hsize.not_ge (hmax _ ((distillLookup_eq_some_iff G).mp he))
      | appL he => exact hf _ (Or.inr he)
      | appR he => exact hx _ (Or.inr he)

/-- Exact next-shell count above the distilled rule limit. Each term newly
visited at leaf count n + 1 comes from one ordered pair of previously
irreducible children. The formula can be iterated at every uncovered shell. -/
theorem kbBall_succ_card_of_maxRuleWeight {m : ℕ} {G : FiniteEGraph m}
    {d n : ℕ} (hmax : MaxRuleWeight G d) (hd : d ≤ n) (hn : 1 ≤ n) :
    (kbBall kSchematic G (n + 1)).card =
      (kbBall kSchematic G n).card +
        (((kbBall kSchematic G n ×ˢ kbBall kSchematic G n).filter fun p =>
          p.1.leafCount + p.2.leafCount = n + 1 ∧ isKApp p.1 = false)).card := by
  let prev := kbBall kSchematic G n
  let next := kbBall kSchematic G (n + 1)
  let ps := (prev ×ˢ prev).filter fun p =>
    p.1.leafCount + p.2.leafCount = n + 1 ∧ isKApp p.1 = false
  let join (p : Term × Term) := Term.app p.1 p.2
  have hinj : Function.Injective join := by
    intro a b h
    exact Prod.ext (Term.app.inj h).1 (Term.app.inj h).2
  have hprev : prev ⊆ next := by
    intro t ht
    obtain ⟨hsize, hirr⟩ := mem_kbBall_iff.mp ht
    exact mem_kbBall_iff.mpr ⟨by omega, hirr⟩
  have hs : next \ prev = ps.image join := by
    ext t
    constructor
    · intro ht
      obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨hle, hirr⟩ := mem_kbBall_iff.mp hm
      have heq : t.leafCount = n + 1 := by
        by_contra hne
        exact hnot (mem_kbBall_iff.mpr ⟨by omega, hirr⟩)
      cases t with
      | s | k | j => change 1 = n + 1 at heq; omega
      | app f x =>
        rw [Term.leafCount_app] at heq
        have hf := f.leafCount_pos
        have hx := x.leafCount_pos
        obtain ⟨hf', hx', hk⟩ := (kbIrreducible_app_iff_of_maxRuleWeight hmax (by omega)).mp hirr
        have hfm : f ∈ prev := mem_kbBall_iff.mpr ⟨by omega, hf'⟩
        have hxm : x ∈ prev := mem_kbBall_iff.mpr ⟨by omega, hx'⟩
        exact Finset.mem_image.mpr ⟨(f, x), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hfm, hxm⟩, heq, hk⟩, rfl⟩
    · intro ht
      obtain ⟨⟨f, x⟩, hp, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hp', heq, hk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hf, hx⟩ := Finset.mem_product.mp hp'
      change f.leafCount + x.leafCount = n + 1 at heq
      change Term.app f x ∈ next \ prev
      refine Finset.mem_sdiff.mpr ⟨mem_kbBall_iff.mpr ⟨by simp [heq], ?_⟩, ?_⟩
      · exact (kbIrreducible_app_iff_of_maxRuleWeight hmax (by omega)).mpr
          ⟨(mem_kbBall_iff.mp hf).2, (mem_kbBall_iff.mp hx).2, hk⟩
      · intro hm
        have hle := (mem_kbBall_iff.mp hm).1
        change (Term.app f x).leafCount ≤ n at hle
        rw [Term.leafCount_app, heq] at hle
        omega
  have hcard := Finset.card_sdiff_add_card_eq_card hprev
  rw [hs, Finset.card_image_of_injective _ hinj, add_comm] at hcard
  exact hcard.symm

/-- An exponential envelope for all previous balls bounds the next shell
by the same exponential times the number of possible child-size splits. -/
theorem kbBall_succ_card_le_of_envelope {m : ℕ} {G : FiniteEGraph m}
    {d n : ℕ} (hmax : MaxRuleWeight G d) (hd : d ≤ n) (hn : 1 ≤ n)
    {A β : ℝ} (hβ : 0 ≤ β)
    (hprev : ∀ j ≤ n, ((kbBall kSchematic G j).card : ℝ) ≤ A * Real.exp (β * j)) :
    ((kbBall kSchematic G (n + 1)).card : ℝ) ≤
      (A + (n : ℝ) * A ^ 2) * Real.exp (β * (n + 1)) := by
  classical
  let prev := kbBall kSchematic G n
  let ps := (prev ×ˢ prev).filter fun p =>
    p.1.leafCount + p.2.leafCount = n + 1 ∧ isKApp p.1 = false
  let splitAt (i : ℕ) := kbBall kSchematic G (i + 1) ×ˢ kbBall kSchematic G (n - i)
  have hsub : ps ⊆ (Finset.range n).biUnion splitAt := by
    intro p hp
    obtain ⟨hp', heq, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hf, hx⟩ := Finset.mem_product.mp hp'
    have hpos := p.1.leafCount_pos
    have hpos' := p.2.leafCount_pos
    refine Finset.mem_biUnion.mpr ⟨p.1.leafCount - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_product.mpr
      ⟨mem_kbBall_iff.mpr ⟨by omega, (mem_kbBall_iff.mp hf).2⟩,
        mem_kbBall_iff.mpr ⟨by omega, (mem_kbBall_iff.mp hx).2⟩⟩
  have hsplit (i : ℕ) (hi : i ∈ Finset.range n) :
      ((splitAt i).card : ℝ) ≤ A ^ 2 * Real.exp (β * (n + 1)) := by
    have hi' := Finset.mem_range.mp hi
    simp only [splitAt, Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ (A * Real.exp (β * ↑(i + 1))) * (A * Real.exp (β * ↑(n - i))) :=
        mul_le_mul (hprev _ (by omega)) (hprev _ (by omega)) (Nat.cast_nonneg _)
          ((Nat.cast_nonneg _).trans (hprev _ (by omega)))
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, pow_two, ← mul_add, ← Nat.cast_add,
          show i + 1 + (n - i) = n + 1 by omega, Nat.cast_add, Nat.cast_one]
  have hcard : (ps.card : ℝ) ≤ (n : ℝ) * (A ^ 2 * Real.exp (β * (n + 1))) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ((splitAt i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
      _ ≤ _ := by simpa using Finset.sum_le_sum (fun i hi => hsplit i hi)
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans (hprev n le_rfl)) (Real.exp_pos _)
  have hcovered : (prev.card : ℝ) ≤ A * Real.exp (β * (n + 1)) :=
    (hprev n le_rfl).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hA)
  rw [kbBall_succ_card_of_maxRuleWeight hmax hd hn, Nat.cast_add]
  change (prev.card : ℝ) + ps.card ≤ _
  rw [add_mul, mul_assoc]
  exact add_le_add hcovered hcard

/-- Any fixed number of uncovered shells preserves an exponential upper
bound at any strictly larger exponent, with a constant independent of the
cache horizon. The covered balls must obey the original envelope at every
covered size. -/
theorem kbBall_card_le_exp_of_fixed_overshoot {β γ : ℝ} (hβ : 0 ≤ β) (hγ : β < γ)
    (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m d : ℕ} {G : FiniteEGraph m}, 1 ≤ d → MaxRuleWeight G d →
      (∀ j ≤ d, ((kbBall kSchematic G j).card : ℝ) ≤ A * Real.exp (β * j)) →
      ∀ j ≤ d + k, ((kbBall kSchematic G j).card : ℝ) ≤ D * Real.exp (γ * j) := by
  induction k generalizing γ with
  | zero =>
    refine ⟨A, hA, fun hd hmax hcover j hj => (hcover j (by omega)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hγ.le (Nat.cast_nonneg _))) hA
  | succ k ih =>
    let θ := (β + γ) / 2
    have hβθ : β < θ := by dsimp [θ]; linarith
    have hθγ : θ < γ := by dsimp [θ]; linarith
    let δ := γ - θ
    have hδ : 0 < δ := sub_pos.mpr hθγ
    obtain ⟨D, hD, hbound⟩ := ih hβθ
    refine ⟨D + D ^ 2 / δ, by positivity, fun {m d} {G} hd hmax hcover j hj => ?_⟩
    by_cases h : j ≤ d + k
    · exact (hbound hd hmax hcover j h).trans
        (mul_le_mul ((le_add_of_nonneg_right (by positivity)))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθγ.le (Nat.cast_nonneg _)))
          (Real.exp_pos _).le (by positivity))
    · have heq : j = d + k + 1 := by omega
      subst j
      have hstep := kbBall_succ_card_le_of_envelope hmax (n := d + k) (by omega) (by omega)
        (hβ.trans hβθ.le) (hbound hd hmax hcover)
      refine hstep.trans ?_
      have ht : (0 : ℝ) ≤ ↑(d + k) + 1 := by positivity
      let t : ℝ := ↑(d + k) + 1
      change (D + ↑(d + k) * D ^ 2) * Real.exp (θ * t) ≤
        (D + D ^ 2 / δ) * Real.exp (γ * (↑(d + (k + 1)) : ℝ))
      have hcast : (↑(d + (k + 1)) : ℝ) = t := by simp [t, Nat.cast_add, add_assoc]
      rw [hcast, show γ * t = δ * t + θ * t by dsimp [δ]; ring, Real.exp_add, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (mul_nonneg hδ.le ht)
      have hn : (↑(d + k) : ℝ) ≤ Real.exp (δ * t) / δ := by
        apply (le_div_iff₀ hδ).2
        have he := Real.add_one_le_exp (δ * t)
        dsimp [t] at he
        nlinarith only [he, hδ]
      rw [add_mul]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 hD)
        (by simpa only [div_mul_eq_mul_div, mul_comm (D ^ 2)] using
          mul_le_mul_of_nonneg_right hn (sq_nonneg D))

/-! ### 4. Parametric linear-`C` horizon deduplication theorem -/

/-- **Linear-`C` horizon deduplication speedup (Target 1C):**
Under exponential cumulative growth `c₁ * b^k ≤ cumClassCount k ≤ c₂ * b^k`
(`0 < c₁`, `1 < b`), suppose `G₁` covers horizon `d₁` (saturated under
`kSchematic`, max distilled-rule LHS weight `≤ d₁`, within 10% of optimal on
covered shells) and `G₂` covers `d₂ = d₁ + Δ` (`1 ≤ Δ ≤ d₁`) within 10% of
optimal (`m₂ ≤ (11/10) * Q(d₂)`), where `c₃ := c₁ - (11 / 10) * c₂ * b⁻¹^Δ ≥ 0`.
Then at horizon `C = d₂`, `KBStep kSchematic G₁` visits at least
`c₃ * ((1 - b⁻¹)^2 * c₁ * (d₁ - 1) - Δ * (11 / 10) * c₂) * b^d₂` irreducible
normal forms, whereas `G₂` visits at most `(11 / 10) * c₂ * b^d₂`—an `Ω(d₁)`
marginal speedup. -/
theorem horizon_convolution_speedup {m₁ m₂ : Nat}
    {G₁ : FiniteEGraph m₁} {G₂ : FiniteEGraph m₂}
    {d₁ Δ : ℕ} {b c₁ c₂ : ℝ}
    (hb : 1 < b)
    (hQ_lo : ∀ k, 1 ≤ k → c₁ * b ^ k ≤ (cumClassCount k : ℝ))
    (hQ_hi : ∀ k, (cumClassCount k : ℝ) ≤ c₂ * b ^ k)
    (hsat₁ : EGraphSaturated G₁ kSchematic)
    (hcov₁ : CoversHorizon G₁ d₁)
    (hmax₁ : MaxRuleWeight G₁ d₁)
    (hband₁ : ∀ k ≤ d₁, ((canonRepsLe G₁ k).card : ℝ) ≤ (11 / 10 : ℝ) * (cumClassCount k : ℝ))
    (hcov₂ : CoversHorizon G₂ (d₁ + Δ))
    (hband₂ : (m₂ : ℝ) ≤ (11 / 10 : ℝ) * (cumClassCount (d₁ + Δ) : ℝ))
    (hΔ : 1 ≤ Δ) (hd₁ : Δ ≤ d₁)
    (hc₃ : 0 ≤ c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) :
    (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) *
        ((1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) - (Δ : ℝ) * (11 / 10 : ℝ) * c₂) *
        b ^ (d₁ + Δ) ≤ ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) ∧
      ((kbBall kSchematic G₂ (d₁ + Δ)).card : ℝ) ≤ (11 / 10 : ℝ) * c₂ * b ^ (d₁ + Δ) := by
  have hb0 : 0 < b := by linarith
  have hconv : (∑ i ∈ Finset.Icc Δ d₁,
      ((canonNonKAt G₁ i).card : ℝ) *
        (((canonRepsLe G₁ (d₁ + Δ - i)).card : ℝ) - ((canonRepsLe G₁ (d₁ - i)).card : ℝ))) ≤
      ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) := by
    have hnat := kbBall_card_ge_convolution_Icc hsat₁ (d₂ := d₁ + Δ) (a := Δ) (M := d₁)
      hmax₁ le_rfl (by omega)
    have hcast : (∑ i ∈ Finset.Icc Δ d₁,
        ((canonNonKAt G₁ i).card : ℝ) *
          (((canonRepsLe G₁ (d₁ + Δ - i)).card - (canonRepsLe G₁ (d₁ - i)).card : ℕ) : ℝ)) ≤
        ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) := by
      exact_mod_cast hnat
    refine le_trans ?_ hcast
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : canonRepsLe G₁ (d₁ - i) ⊆ canonRepsLe G₁ (d₁ + Δ - i) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hr, hl⟩
      exact Finset.mem_filter.mpr ⟨hr, by omega⟩
    rw [Nat.cast_sub (Finset.card_le_card hsub)]
  have hdiff_lo : ∀ i ∈ Finset.Icc Δ d₁,
      (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) * b⁻¹ ^ i ≤
        ((canonRepsLe G₁ (d₁ + Δ - i)).card : ℝ) - ((canonRepsLe G₁ (d₁ - i)).card : ℝ) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi_ge, hi_le⟩
    have hlo1 : c₁ * b ^ (d₁ + Δ - i) ≤ ((canonRepsLe G₁ (d₁ + Δ - i)).card : ℝ) := by
      have hcov_i : cumClassCount (d₁ + Δ - i) ≤ (canonRepsLe G₁ (d₁ + Δ - i)).card :=
        cumClassCount_le_canonRepsLe hcov₁ (k := d₁ + Δ - i) (by omega)
      exact (hQ_lo (d₁ + Δ - i) (by omega)).trans (by exact_mod_cast hcov_i)
    have hhi1 : ((canonRepsLe G₁ (d₁ - i)).card : ℝ) ≤ (11 / 10 : ℝ) * c₂ * b ^ (d₁ - i) := by
      calc
        ((canonRepsLe G₁ (d₁ - i)).card : ℝ) ≤ (11 / 10 : ℝ) * (cumClassCount (d₁ - i) : ℝ) :=
          hband₁ (d₁ - i) (by omega)
        _ ≤ (11 / 10 : ℝ) * (c₂ * b ^ (d₁ - i)) :=
          mul_le_mul_of_nonneg_left (hQ_hi (d₁ - i)) (by norm_num)
        _ = (11 / 10 : ℝ) * c₂ * b ^ (d₁ - i) := by ring
    have hpow1 : b ^ (d₁ + Δ) * b⁻¹ ^ i = b ^ (d₁ + Δ - i) := by
      have hexp : d₁ + Δ = (d₁ + Δ - i) + i := by omega
      conv_lhs => rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow, mul_one]
    have hpow2 : b⁻¹ ^ Δ * (b ^ (d₁ + Δ) * b⁻¹ ^ i) = b ^ (d₁ - i) := by
      rw [hpow1]
      have hexp : d₁ + Δ - i = (d₁ - i) + Δ := by omega
      rw [hexp, pow_add]
      calc
        b⁻¹ ^ Δ * (b ^ (d₁ - i) * b ^ Δ) = b ^ (d₁ - i) * (b⁻¹ ^ Δ * b ^ Δ) := by ring
        _ = b ^ (d₁ - i) * (b⁻¹ * b) ^ Δ := by rw [← mul_pow]
        _ = b ^ (d₁ - i) := by rw [inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    have hrew : (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) * b⁻¹ ^ i =
        c₁ * b ^ (d₁ + Δ - i) - (11 / 10 : ℝ) * c₂ * b ^ (d₁ - i) := by
      rw [← hpow1, ← hpow2]
      ring
    linarith
  have hsum_Icc :
      ((1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) - (Δ : ℝ) * (11 / 10 : ℝ) * c₂) ≤
        ∑ i ∈ Finset.Icc Δ d₁, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i := by
    have hsplit :
        ∑ i ∈ Finset.range (d₁ + 1), ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i =
          (∑ i ∈ Finset.range Δ, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i) +
            (∑ i ∈ Finset.Icc Δ d₁, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i) := by
      have hunion : Finset.range (d₁ + 1) = Finset.range Δ ∪ Finset.Icc Δ d₁ := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range Δ) (Finset.Icc Δ d₁) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have := Finset.mem_range.mp h1
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hhead_le :
        ∑ i ∈ Finset.range Δ, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i ≤
          (Δ : ℝ) * (11 / 10 : ℝ) * c₂ := by
      have hterm : ∀ i ∈ Finset.range Δ,
          ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i ≤ (11 / 10 : ℝ) * c₂ := by
        intro i hi
        have hi_lt : i < Δ := Finset.mem_range.mp hi
        have hsub : canonNonKAt G₁ i ⊆ canonRepsLe G₁ i := by
          intro t ht
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp ht).1 with ⟨hr, hl⟩
          exact Finset.mem_filter.mpr ⟨hr, hl.le⟩
        have hcard : ((canonNonKAt G₁ i).card : ℝ) ≤ (11 / 10 : ℝ) * c₂ * b ^ i := by
          calc
            ((canonNonKAt G₁ i).card : ℝ) ≤ ((canonRepsLe G₁ i).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            _ ≤ (11 / 10 : ℝ) * (cumClassCount i : ℝ) := hband₁ i (by omega)
            _ ≤ (11 / 10 : ℝ) * (c₂ * b ^ i) :=
              mul_le_mul_of_nonneg_left (hQ_hi i) (by norm_num)
            _ = (11 / 10 : ℝ) * c₂ * b ^ i := by ring
        calc
          ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i
              ≤ ((11 / 10 : ℝ) * c₂ * b ^ i) * b⁻¹ ^ i :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (11 / 10 : ℝ) * c₂ * (b * b⁻¹) ^ i := by rw [mul_assoc, ← mul_pow]
          _ = (11 / 10 : ℝ) * c₂ := by rw [mul_inv_cancel₀ hb0.ne', one_pow, mul_one]
      calc
        ∑ i ∈ Finset.range Δ, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i
            ≤ ∑ _i ∈ Finset.range Δ, (11 / 10 : ℝ) * c₂ := Finset.sum_le_sum hterm
        _ = (Δ : ℝ) * (11 / 10 : ℝ) * c₂ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hfull_lo :
        (1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range (d₁ + 1), ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i := by
      have hsbp := sum_nonK_weighted_lower G₁ hb d₁
      have hcum : c₁ * ((d₁ - 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range d₁, ((canonRepsLe G₁ k).card : ℝ) * b⁻¹ ^ k := by
        have hsub : Finset.Icc 1 (d₁ - 1) ⊆ Finset.range d₁ := by
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, h2⟩
          exact Finset.mem_range.mpr (by omega)
        have h1 : ∑ k ∈ Finset.Icc 1 (d₁ - 1), c₁ ≤
            ∑ k ∈ Finset.Icc 1 (d₁ - 1), ((canonRepsLe G₁ k).card : ℝ) * b⁻¹ ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          have hcov_k : cumClassCount k ≤ (canonRepsLe G₁ k).card :=
            cumClassCount_le_canonRepsLe hcov₁ (by omega)
          have hlo_k : c₁ * b ^ k ≤ ((canonRepsLe G₁ k).card : ℝ) :=
            (hQ_lo k hk1).trans (by exact_mod_cast hcov_k)
          calc
            c₁ = c₁ * (b * b⁻¹) ^ k := by rw [mul_inv_cancel₀ hb0.ne', one_pow, mul_one]
            _ = (c₁ * b ^ k) * b⁻¹ ^ k := by rw [mul_pow]; ring
            _ ≤ ((canonRepsLe G₁ k).card : ℝ) * b⁻¹ ^ k :=
              mul_le_mul_of_nonneg_right hlo_k (by positivity)
        have hcard_Icc : (Finset.Icc 1 (d₁ - 1)).card = d₁ - 1 := by
          rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, mul_comm] at h1
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      calc
        (1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ)
            = (1 - b⁻¹) ^ 2 * (c₁ * ((d₁ - 1 : ℕ) : ℝ)) := by ring
        _ ≤ (1 - b⁻¹) ^ 2 *
              (∑ k ∈ Finset.range d₁, ((canonRepsLe G₁ k).card : ℝ) * b⁻¹ ^ k) :=
            mul_le_mul_of_nonneg_left hcum (sq_nonneg _)
        _ ≤ ∑ i ∈ Finset.range (d₁ + 1), ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i := hsbp
    linarith
  refine ⟨?_, ?_⟩
  · have hstep1 :
        (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) *
            (∑ i ∈ Finset.Icc Δ d₁, ((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i) ≤
          ∑ i ∈ Finset.Icc Δ d₁,
            ((canonNonKAt G₁ i).card : ℝ) *
              (((canonRepsLe G₁ (d₁ + Δ - i)).card : ℝ) - ((canonRepsLe G₁ (d₁ - i)).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmul := mul_le_mul_of_nonneg_left (hdiff_lo i hi)
        (Nat.cast_nonneg (canonNonKAt G₁ i).card)
      refine le_trans ?_ hmul
      linarith [show (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) *
          (((canonNonKAt G₁ i).card : ℝ) * b⁻¹ ^ i) =
          ((canonNonKAt G₁ i).card : ℝ) *
            ((c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) * b⁻¹ ^ i) by ring]
    have hcoeff_nn : 0 ≤ (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) :=
      mul_nonneg hc₃ (pow_nonneg hb0.le _)
    have hstep2 := mul_le_mul_of_nonneg_left hsum_Icc hcoeff_nn
    calc
      (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) *
          ((1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) - (Δ : ℝ) * (11 / 10 : ℝ) * c₂) *
          b ^ (d₁ + Δ)
          = (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) * b ^ (d₁ + Δ) *
              ((1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) - (Δ : ℝ) * (11 / 10 : ℝ) * c₂) := by ring
      _ ≤ _ := hstep2
      _ ≤ _ := hstep1
      _ ≤ ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) := hconv
  · calc
      ((kbBall kSchematic G₂ (d₁ + Δ)).card : ℝ) ≤ (m₂ : ℝ) := by
        exact_mod_cast kbBall_card_le_of_covers (R := kSchematic) hcov₂
      _ ≤ (11 / 10 : ℝ) * (cumClassCount (d₁ + Δ) : ℝ) := hband₂
      _ ≤ (11 / 10 : ℝ) * (c₂ * b ^ (d₁ + Δ)) :=
        mul_le_mul_of_nonneg_left (hQ_hi (d₁ + Δ)) (by norm_num)
      _ = (11 / 10 : ℝ) * c₂ * b ^ (d₁ + Δ) := by ring

/-- **Sustained `≥ 2×` marginal speedup corollary:** Under the hypotheses of
`horizon_convolution_speedup`, once `d₁` exceeds the explicit constant threshold
where `c₃ * ((1 - b⁻¹)^2 * c₁ * (d₁ - 1) - Δ * (11/10) * c₂) ≥ (11/5) * c₂`,
deduplicating by `G₂` visits at least `2×` fewer candidates than `G₁` at
complexity `C = d₁ + Δ`. -/
theorem horizon_two_x_speedup {m₁ m₂ : Nat}
    {G₁ : FiniteEGraph m₁} {G₂ : FiniteEGraph m₂}
    {d₁ Δ : ℕ} {b c₁ c₂ : ℝ}
    (hb : 1 < b)
    (hQ_lo : ∀ k, 1 ≤ k → c₁ * b ^ k ≤ (cumClassCount k : ℝ))
    (hQ_hi : ∀ k, (cumClassCount k : ℝ) ≤ c₂ * b ^ k)
    (hsat₁ : EGraphSaturated G₁ kSchematic)
    (hcov₁ : CoversHorizon G₁ d₁)
    (hmax₁ : MaxRuleWeight G₁ d₁)
    (hband₁ : ∀ k ≤ d₁, ((canonRepsLe G₁ k).card : ℝ) ≤ (11 / 10 : ℝ) * (cumClassCount k : ℝ))
    (hcov₂ : CoversHorizon G₂ (d₁ + Δ))
    (hband₂ : (m₂ : ℝ) ≤ (11 / 10 : ℝ) * (cumClassCount (d₁ + Δ) : ℝ))
    (hΔ : 1 ≤ Δ) (hd₁ : Δ ≤ d₁)
    (hc₃ : 0 ≤ c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ)
    (hfactor : (11 / 5 : ℝ) * c₂ ≤
      (c₁ - (11 / 10 : ℝ) * c₂ * b⁻¹ ^ Δ) *
        ((1 - b⁻¹) ^ 2 * c₁ * ((d₁ - 1 : ℕ) : ℝ) - (Δ : ℝ) * (11 / 10 : ℝ) * c₂)) :
    2 * (kbBall kSchematic G₂ (d₁ + Δ)).card ≤ (kbBall kSchematic G₁ (d₁ + Δ)).card := by
  obtain ⟨hlo, hhi⟩ := horizon_convolution_speedup hb hQ_lo hQ_hi hsat₁ hcov₁ hmax₁ hband₁
    hcov₂ hband₂ hΔ hd₁ hc₃
  have hb0 : 0 ≤ b ^ (d₁ + Δ) := pow_nonneg (by linarith) _
  have h2 : (2 : ℝ) * ((kbBall kSchematic G₂ (d₁ + Δ)).card : ℝ) ≤
      ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) := by
    calc
      (2 : ℝ) * ((kbBall kSchematic G₂ (d₁ + Δ)).card : ℝ)
          ≤ (2 : ℝ) * ((11 / 10 : ℝ) * c₂ * b ^ (d₁ + Δ)) :=
            mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = ((11 / 5 : ℝ) * c₂) * b ^ (d₁ + Δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hb0
      _ ≤ ((kbBall kSchematic G₁ (d₁ + Δ)).card : ℝ) := hlo
  exact_mod_cast h2

/-- **Catalan caveat:** On raw binary trees (`rawShell`), single-shell
convolution has exact ratio `1` rather than `Ω(n)`. -/
theorem rawShell_convolution_ratio_one (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (rawShell p.1).card * (rawShell p.2).card =
      (rawShell (n + 1)).card := by
  simp only [rawShell_card, catalan_succ', Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpm := Finset.mem_antidiagonal.mp hp
  have hexp : p.1 + 1 + (p.2 + 1) = n + 1 + 1 := by omega
  calc
    catalan p.1 * 3 ^ (p.1 + 1) * (catalan p.2 * 3 ^ (p.2 + 1))
        = catalan p.1 * catalan p.2 * (3 ^ (p.1 + 1) * 3 ^ (p.2 + 1)) := by ring
    _ = catalan p.1 * catalan p.2 * 3 ^ (n + 1 + 1) := by rw [← pow_add, hexp]

end Hstar.EGraph
