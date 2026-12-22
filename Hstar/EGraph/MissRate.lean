module

public import Hstar.Diffusion.Quadratic.ShellRedundancy
public import Hstar.EGraph.Atlas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Distributional miss-rate and space–time scaling laws for extensional atlases

Connects the amortized hybrid query cost in `Hstar.EGraph.Atlas` to concrete
query distributions over `SKJ / H*` and free binary grammars:

1. **Exact i.i.d. stream expectation bounds (`expectStream_hybridRunCost_le_tail`,
   `expectStream_hybridRunCost_le_band`):**
   Over `N` independent queries drawn from a finite-support distribution
   `p : Law Q`, the expected hybrid cost satisfies both the pure bulk-cache
   bound `N * c_hit + N * tailProb * W_miss` and the sharper band-split bound
   `N * c_hit + (band.card + N * farTailProb) * W_miss` capturing one-time
   fallback learning on a finite medium band.
2. **Subcritical regime — polynomial decay in atlas size
   (`subcritical_missProb_le`, `subcritical_missProb_rpow_atlasSize`):**
   Whenever `p` has a finite exponential moment `E[s ^ d(x)] ≤ C` (`s > 1`, as
   certified for subcritical PCFGs in `ExpMoment.lean` and `SKJTransfer.lean`),
   an atlas covering depth `< B` with size `S ≤ A * b^B` (`b > 1`) achieves
   miss probability `≤ C * s^(-B) ≤ C * (S / A)^(-log s / log b)`, with explicit
   break-even query volume (`expectedHybrid_beats_online_of_gt`).
3. **Critical regime — exact two-sided heavy-tail law
   (`crit_capturedMass_eq`, `critMissProb_bounds`, `critMissProb_ge_of_atlasSize`):**
   At exact criticality (`p = 1/2` on `Expr Unit Unit`), the Catalan shell
   masses telescope identically to `centralBinomProb n - centralBinomProb (n + 1)`
   (`shellMass_crit_eq_diff`), so the exact miss probability at depth `B` equals
   `centralBinomProb B = (2B).choose B / 4^B`, bounded on both sides by
   `1 / √(4B + 1) ≤ critMissProb B ≤ 1 / √(2B + 1)`. For an atlas of size
   `S ≥ b^B`, this establishes the sharp polylogarithmic scaling
   `Θ((log S)^(-1/2))` at criticality, contrasting with polynomial `S^(-α)`
   decay in the subcritical regime.
-/

@[expose] public section
noncomputable section

namespace Hstar.EGraph

open Hstar.Diffusion.Quadratic
open scoped BigOperators

/-! ### 1. Expected hybrid cost over i.i.d. query streams and break-even volume -/

/-- Expected per-query hybrid cost `W_bulk / Q + c_hit + ε * W_miss` for a
query stream of length `Q` with per-query miss probability `ε`. -/
def expectedHybridPerQuery (W_bulk c_hit W_miss : ℝ) (Q : ℕ) (ε : ℝ) : ℝ :=
  W_bulk / (Q : ℝ) + c_hit + ε * W_miss

/-- Break-even query volume: whenever the per-query savings
`(1 - ε) * W_miss - c_hit` are positive and `Q` exceeds
`W_bulk / ((1 - ε) * W_miss - c_hit)`, the expected per-query hybrid cost
strictly beats pure online proving `W_miss`. -/
theorem expectedHybrid_beats_online_of_gt {W_bulk c_hit W_miss ε : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hsav : 0 < (1 - ε) * W_miss - c_hit)
    (hgt : W_bulk / ((1 - ε) * W_miss - c_hit) < (Q : ℝ)) :
    expectedHybridPerQuery W_bulk c_hit W_miss Q ε < W_miss := by
  unfold expectedHybridPerQuery
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h1 : W_bulk < (Q : ℝ) * ((1 - ε) * W_miss - c_hit) := (div_lt_iff₀ hsav).mp hgt
  have h2 : W_bulk / (Q : ℝ) < (1 - ε) * W_miss - c_hit := by
    rw [div_lt_iff₀ hQr, mul_comm]
    exact h1
  linarith

section StreamExpectation

variable {Q C : Type} [DecidableEq C]

/-- Expectation over `N` independent draws from a finite-support law `p : Law Q`. -/
def expectStream (p : Law Q) : (N : ℕ) → (List Q → ℝ) → ℝ
  | 0, f => f []
  | N + 1, f => p.expect fun q => expectStream p N fun qs => f (q :: qs)

theorem expectStream_mono (p : Law Q) :
    ∀ {N : ℕ} {f g : List Q → ℝ}, (∀ qs, qs.length = N → f qs ≤ g qs) →
      expectStream p N f ≤ expectStream p N g
  | 0, _, _, h => h [] rfl
  | N + 1, _, _, h =>
    Law.mono p fun q => expectStream_mono p fun qs hlen =>
      h (q :: qs) (by simp [hlen])

theorem expectStream_const (p : Law Q) (N : ℕ) (c : ℝ) :
    expectStream p N (fun _ => c) = c := by
  induction N with
  | zero => rfl
  | succ N ih => simp [expectStream, ih, Law.expect_const]

private theorem law_expect_add {X : Type} (u : Law X) (f g : X → ℝ) :
    u.expect (fun x => f x + g x) = u.expect f + u.expect g := by
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => mul_add _ _ _

private theorem law_expect_mul_right {X : Type} (u : Law X) (f : X → ℝ) (c : ℝ) :
    u.expect (fun x => f x * c) = u.expect f * c := by
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

theorem expectStream_add (p : Law Q) :
    ∀ (N : ℕ) (f g : List Q → ℝ),
      expectStream p N (fun qs => f qs + g qs) = expectStream p N f + expectStream p N g
  | 0, _, _ => rfl
  | N + 1, f, g => by
    simp only [expectStream]
    have hstep : (fun q => expectStream p N fun qs => f (q :: qs) + g (q :: qs)) =
        (fun q => expectStream p N (fun qs => f (q :: qs)) +
          expectStream p N (fun qs => g (q :: qs))) :=
      funext fun q => expectStream_add p N (fun qs => f (q :: qs)) (fun qs => g (q :: qs))
    rw [hstep, law_expect_add]

theorem expectStream_mul_const (p : Law Q) :
    ∀ (N : ℕ) (f : List Q → ℝ) (c : ℝ),
      expectStream p N (fun qs => f qs * c) = expectStream p N f * c
  | 0, _, _ => rfl
  | N + 1, f, c => by
    simp only [expectStream]
    have hstep : (fun q => expectStream p N fun qs => f (q :: qs) * c) =
        (fun q => expectStream p N (fun qs => f (q :: qs)) * c) :=
      funext fun q => expectStream_mul_const p N (fun qs => f (q :: qs)) c
    rw [hstep, law_expect_mul_right]

/-- Expected count of queries in an `N`-query i.i.d. stream satisfying `pred`
equals `N * p.expect (indicator pred)`. -/
theorem expectStream_count_eq (p : Law Q) (pred : Q → Bool) (N : ℕ) :
    expectStream p N (fun qs => ((qs.filter pred).length : ℝ)) =
      (N : ℝ) * p.expect (fun q => if pred q then 1 else 0) := by
  induction N with
  | zero => simp [expectStream]
  | succ N ih =>
    simp only [expectStream]
    have hstep : ∀ q,
        expectStream p N (fun qs => (((q :: qs).filter pred).length : ℝ)) =
          (if pred q then (1 : ℝ) else 0) +
            expectStream p N (fun qs => ((qs.filter pred).length : ℝ)) := by
      intro q
      have hfn : (fun qs : List Q => (((q :: qs).filter pred).length : ℝ)) =
          (fun qs => (if pred q then (1 : ℝ) else 0) + ((qs.filter pred).length : ℝ)) := by
        funext qs
        cases hq : pred q <;> simp [hq, add_comm]
      rw [hfn, expectStream_add, expectStream_const]
    simp_rw [hstep, ih]
    rw [law_expect_add, Law.expect_const]
    push_cast
    ring

/-- Deterministic band-split upper bound on distinct uncached classes:
every distinct miss either lies inside `band` (charged at most once across the
entire stream, contributing at most `band.card`) or falls outside
`cached₀ ∪ band` (counted individually). -/
theorem uncached_card_le_band_add_far (equiv : Q → C) (cached₀ band : Finset C) (qs : List Q) :
    ((qs.map equiv).toFinset \ cached₀).card ≤
      band.card + (qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).length := by
  have hsub : (qs.map equiv).toFinset \ cached₀ ⊆
      band ∪ ((qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).map equiv).toFinset := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc_mem, hc_not⟩
    rw [List.mem_toFinset, List.mem_map] at hc_mem
    rcases hc_mem with ⟨q, hq, rfl⟩
    by_cases hband : equiv q ∈ band
    · exact Finset.mem_union_left _ hband
    · apply Finset.mem_union_right
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩
      simp [hc_not, hband]
  calc
    ((qs.map equiv).toFinset \ cached₀).card
      ≤ (band ∪ ((qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).map equiv).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ band.card +
          (((qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).map equiv).toFinset).card :=
        Finset.card_union_le _ _
    _ ≤ band.card +
          (qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).length := by
        have hlen : (((qs.filter fun q =>
            decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).map equiv).toFinset).card ≤
            (qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).length := by
          calc
            _ ≤ ((qs.filter fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)).map equiv).length :=
              List.toFinset_card_le _
            _ = _ := List.length_map _
        omega

/-- **Expected hybrid cost (band-split form):** Over `N` i.i.d. queries from
`p`, expected hybrid cost is at most
`N * c_hit + (band.card + N * farTailProb) * W_miss`. -/
theorem expectStream_hybridRunCost_le_band (p : Law Q) (equiv : Q → C)
    (cached₀ band : Finset C) {c_hit W_miss : ℝ} (hW : 0 ≤ W_miss) (N : ℕ) :
    expectStream p N (hybridRunCost equiv cached₀ c_hit W_miss) ≤
      (N : ℝ) * c_hit +
        ((band.card : ℝ) +
          (N : ℝ) * p.expect (fun q => if equiv q ∉ cached₀ ∧ equiv q ∉ band then 1 else 0)) *
          W_miss := by
  let farPred : Q → Bool := fun q => decide (equiv q ∉ cached₀ ∧ equiv q ∉ band)
  have hpt : ∀ qs : List Q, qs.length = N →
      hybridRunCost equiv cached₀ c_hit W_miss qs ≤
        (N : ℝ) * c_hit + ((band.card : ℝ) + ((qs.filter farPred).length : ℝ)) * W_miss := by
    intro qs hlen
    rw [hybridRunCost_eq, hlen]
    have hcard : (((qs.map equiv).toFinset \ cached₀).card : ℝ) ≤
        (band.card : ℝ) + ((qs.filter farPred).length : ℝ) := by
      exact_mod_cast uncached_card_le_band_add_far equiv cached₀ band qs
    linarith [mul_le_mul_of_nonneg_right hcard hW]
  have hle := expectStream_mono p hpt
  rw [expectStream_add, expectStream_const, expectStream_mul_const, expectStream_add,
    expectStream_const, expectStream_count_eq] at hle
  refine hle.trans_eq ?_
  have heq : (fun q => if farPred q = true then (1 : ℝ) else 0) =
      (fun q => if equiv q ∉ cached₀ ∧ equiv q ∉ band then (1 : ℝ) else 0) := by
    funext q; simp [farPred]
  rw [heq]

/-- **Expected hybrid cost (pure bulk-cache form):** Setting `band = ∅`,
expected hybrid cost over `N` i.i.d. queries is at most
`N * c_hit + N * missProb * W_miss`. -/
theorem expectStream_hybridRunCost_le_tail (p : Law Q) (equiv : Q → C)
    (cached₀ : Finset C) {c_hit W_miss : ℝ} (hW : 0 ≤ W_miss) (N : ℕ) :
    expectStream p N (hybridRunCost equiv cached₀ c_hit W_miss) ≤
      (N : ℝ) * c_hit +
        ((N : ℝ) * p.expect (fun q => if equiv q ∉ cached₀ then 1 else 0)) * W_miss := by
  have h := expectStream_hybridRunCost_le_band p equiv cached₀ ∅ (c_hit := c_hit) hW N
  simpa using h

end StreamExpectation

/-! ### 2. Subcritical regime: exponential depth tail & polynomial decay in atlas size -/

/-- Markov exponential-moment tail bound for any query law `p : Law X` and
complexity function `d : X → ℕ`: if `E[s ^ d(x)] ≤ C` with `1 < s`, then
`P(d(x) ≥ B) ≤ C * s^(-B)`. -/
theorem subcritical_missProb_le {X : Type} (p : Law X) (d : X → ℕ)
    {s C : ℝ} (hs : 1 < s) (hmom : p.expect (fun x => s ^ d x) ≤ C) (B : ℕ) :
    p.expect (fun x => if B ≤ d x then (1 : ℝ) else 0) ≤ C * s ^ (-(B : ℤ)) := by
  have hs0 : 0 < s := by linarith
  have hsB : 0 < s ^ B := pow_pos hs0 B
  have hpt : ∀ x : X, (if B ≤ d x then (1 : ℝ) else 0) * s ^ B ≤ s ^ d x := by
    intro x
    by_cases hB : B ≤ d x
    · rw [ite_eq_left hB, one_mul]
      exact pow_le_pow_right₀ hs.le hB
    · rw [ite_eq_right hB, zero_mul]
      exact pow_nonneg hs0.le _
  have hle : p.expect (fun x => if B ≤ d x then (1 : ℝ) else 0) * s ^ B ≤ C := by
    rw [← law_expect_mul_right]
    exact (Law.mono p hpt).trans hmom
  have hinv := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hsB.le)
  rw [mul_assoc, mul_inv_cancel₀ hsB.ne', mul_one] at hinv
  rw [zpow_neg, zpow_natCast]
  exact hinv

/-- **Subcritical space–miss scaling law:** Under an exponential moment bound
`E[s ^ d(x)] ≤ C` (`s > 1`), if an atlas of depth `B` has size `S ≤ A * b^B`
(`b > 1`, `A > 0`, `S > 0`), then its miss probability decays polynomially in
atlas size `S` with exponent `α = log s / log b > 0`:
`P(d(x) ≥ B) ≤ C * (S / A)^(-(log s / log b))`. -/
theorem subcritical_missProb_rpow_atlasSize {X : Type} (p : Law X) (d : X → ℕ)
    {s C A b S : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hA : 0 < A) (hb : 1 < b) (hS : 0 < S)
    (hmom : p.expect (fun x => s ^ d x) ≤ C) {B : ℕ} (hsize : S ≤ A * b ^ B) :
    p.expect (fun x => if B ≤ d x then (1 : ℝ) else 0) ≤
      C * (S / A) ^ (-(Real.log s / Real.log b)) := by
  have htail := subcritical_missProb_le p d hs hmom B
  refine htail.trans ?_
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hSA : 0 < S / A := div_pos hS hA
  have hSA_le : S / A ≤ b ^ B := (div_le_iff₀ hA).mpr (by linarith)
  have hlog_le : Real.log (S / A) ≤ (B : ℝ) * Real.log b := by
    have h := Real.log_le_log hSA hSA_le
    rwa [Real.log_pow] at h
  have halpha_le : (Real.log s / Real.log b) * Real.log (S / A) ≤ (B : ℝ) * Real.log s := by
    have h := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hlogs.le hlogb.le)
    refine h.trans_eq ?_
    field_simp [hlogb.ne']
  have hneg_le : -(B : ℝ) * Real.log s ≤ -(Real.log s / Real.log b) * Real.log (S / A) := by
    linarith
  have hexp : s ^ (-(B : ℤ)) ≤ (S / A) ^ (-(Real.log s / Real.log b)) := by
    rw [Real.rpow_def_of_pos hSA]
    have hleft : s ^ (-(B : ℤ)) = Real.exp (-(B : ℝ) * Real.log s) := by
      rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs0]
    rw [hleft, mul_comm (Real.log (S / A))]
    exact Real.exp_le_exp.mpr hneg_le
  exact mul_le_mul_of_nonneg_left hexp hC

/-! ### 3. Critical regime: exact telescoping tail & two-sided `Θ(B^(-1/2))` law -/

/-- Exact critical binary grammar (`p = 1 / 2`) on the free magma `Expr Unit Unit`. -/
def critUnitGrammar : Grammar Unit Unit where
  p := 1 / 2
  valid := ⟨by norm_num, by norm_num⟩
  generators := Law.point ()
  operations := Law.point ()

/-- Central binomial probability `u_n = (2n).choose n / 4^n`. -/
def centralBinomProb (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n

theorem centralBinomProb_zero : centralBinomProb 0 = 1 := by
  simp [centralBinomProb]

theorem centralBinomProb_pos (n : ℕ) : 0 < centralBinomProb n := by
  unfold centralBinomProb
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  positivity

private theorem centralBinom_succ_eq (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h := Nat.succ_mul_centralBinom_succ n
  simpa [Nat.centralBinom, Nat.mul_add] using h

/-- Exact step ratio `u_{n+1} = ((2n + 1) / (2n + 2)) * u_n`. -/
theorem centralBinomProb_succ (n : ℕ) :
    centralBinomProb (n + 1) =
      (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) * centralBinomProb n := by
  unfold centralBinomProb
  have hcb : (((n + 1 : ℕ) : ℝ)) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) =
      2 * ((2 * n + 1 : ℕ) : ℝ) * (((2 * n).choose n : ℕ) : ℝ) := by
    exact_mod_cast centralBinom_succ_eq n
  have h4pos : (4 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2n2 : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [pow_succ, h2n2]
  field_simp [h4pos, hn1]
  linarith

/-- Exact telescoping identity: at criticality (`p = 1/2`), the `n`-th Catalan
shell mass equals `centralBinomProb n - centralBinomProb (n + 1)`. -/
theorem shellMass_crit_eq_diff (n : ℕ) :
    shellMass (freeWeight critUnitGrammar) (unitShell n) =
      centralBinomProb n - centralBinomProb (n + 1) := by
  rw [free_unit_shellMass, centralBinomProb_succ]
  have hp : critUnitGrammar.p = 1 / 2 := rfl
  rw [hp]
  have hcat : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = ((2 * n).choose n : ℝ) := by
    have hdvd : (n + 1) ∣ (2 * n).choose n := by
      simpa [Nat.centralBinom] using Nat.succ_dvd_centralBinom n
    have hnat : (n + 1) * catalan n = (2 * n).choose n := by
      rw [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.mul_div_cancel' hdvd]
    exact_mod_cast hnat
  unfold centralBinomProb
  have h4pos : (4 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
  have h2n2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2n2_eq : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2n1_eq : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  have hpow : ((1 / 2 : ℝ) ^ n * (1 - 1 / 2 : ℝ) ^ (n + 1)) = 1 / (2 * (4 : ℝ) ^ n) := by
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h12, pow_succ, ← mul_assoc, ← mul_pow]
    have h14 : ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ n = 1 / (4 : ℝ) ^ n := by
      rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    rw [h14]
    ring
  rw [mul_assoc, hpow]
  field_simp [h4pos, h2n2]
  rw [h2n2_eq, h2n1_eq]
  push_cast at hcat ⊢
  nlinarith [hcat]

/-- Exact probability mass captured by an atlas storing shells `0, ..., B - 1`
under the critical grammar: `1 - centralBinomProb B`. -/
theorem crit_capturedMass_eq (B : ℕ) :
    ∑ n ∈ Finset.range B, shellMass (freeWeight critUnitGrammar) (unitShell n) =
      1 - centralBinomProb B := by
  induction B with
  | zero => simp [centralBinomProb_zero]
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, shellMass_crit_eq_diff]
    ring

/-- Exact critical miss probability at depth `B` (complement of the captured
shells `0, ..., B - 1`). -/
def critMissProb (B : ℕ) : ℝ :=
  1 - ∑ n ∈ Finset.range B, shellMass (freeWeight critUnitGrammar) (unitShell n)

theorem critMissProb_eq (B : ℕ) : critMissProb B = centralBinomProb B := by
  unfold critMissProb
  rw [crit_capturedMass_eq]
  ring

private theorem centralBinomProb_sq_le (B : ℕ) :
    (centralBinomProb B) ^ 2 ≤ 1 / ((2 * B + 1 : ℕ) : ℝ) := by
  induction B with
  | zero => simp [centralBinomProb_zero]
  | succ B ih =>
    rw [centralBinomProb_succ, mul_pow]
    have h1 : ((((2 * B + 1 : ℕ) : ℝ) / ((2 * B + 2 : ℕ) : ℝ)) ^ 2) * (centralBinomProb B) ^ 2 ≤
        ((((2 * B + 1 : ℕ) : ℝ) / ((2 * B + 2 : ℕ) : ℝ)) ^ 2) * (1 / ((2 * B + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine h1.trans ?_
    have h21 : (0 : ℝ) < ((2 * B + 1 : ℕ) : ℝ) := by positivity
    have h22 : (0 : ℝ) < ((2 * B + 2 : ℕ) : ℝ) := by positivity
    have h23 : (0 : ℝ) < ((2 * (B + 1) + 1 : ℕ) : ℝ) := by positivity
    rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (mul_pos (pow_pos h22 2) h21) h23]
    push_cast
    nlinarith

private theorem centralBinomProb_sq_ge (B : ℕ) :
    1 / ((4 * B + 1 : ℕ) : ℝ) ≤ (centralBinomProb B) ^ 2 := by
  induction B with
  | zero => simp [centralBinomProb_zero]
  | succ B ih =>
    rw [centralBinomProb_succ, mul_pow]
    have h1 :
        ((((2 * B + 1 : ℕ) : ℝ) / ((2 * B + 2 : ℕ) : ℝ)) ^ 2) * (1 / ((4 * B + 1 : ℕ) : ℝ)) ≤
        ((((2 * B + 1 : ℕ) : ℝ) / ((2 * B + 2 : ℕ) : ℝ)) ^ 2) * (centralBinomProb B) ^ 2 :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine le_trans ?_ h1
    have h41 : (0 : ℝ) < ((4 * B + 1 : ℕ) : ℝ) := by positivity
    have h22 : (0 : ℝ) < ((2 * B + 2 : ℕ) : ℝ) := by positivity
    have h45 : (0 : ℝ) < ((4 * (B + 1) + 1 : ℕ) : ℝ) := by positivity
    rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ h45 (mul_pos (pow_pos h22 2) h41)]
    push_cast
    nlinarith

/-- **Exact two-sided critical miss-rate scaling law:** At criticality (`p = 1/2`),
an atlas storing shells `0, ..., B - 1` has miss probability bounded on both
sides by `1 / √(4B + 1) ≤ critMissProb B ≤ 1 / √(2B + 1)`. -/
theorem critMissProb_bounds (B : ℕ) :
    1 / Real.sqrt ((4 * B + 1 : ℕ) : ℝ) ≤ critMissProb B ∧
    critMissProb B ≤ 1 / Real.sqrt ((2 * B + 1 : ℕ) : ℝ) := by
  rw [critMissProb_eq]
  have hpos := centralBinomProb_pos B
  refine ⟨?_, ?_⟩
  · have hge := centralBinomProb_sq_ge B
    have h41 : (0 : ℝ) < ((4 * B + 1 : ℕ) : ℝ) := by positivity
    have hsq := Real.sqrt_le_sqrt hge
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le] at hsq
    exact hsq
  · have hle := centralBinomProb_sq_le B
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le] at hsq
    exact hsq

/-- **Honest polylogarithmic floor at criticality:** If an atlas of depth `B`
has size `S ≥ b^B` (`b > 1`), then its critical miss probability is at least
`1 / √(4 * (log S / log b) + 1)`, proving that under a heavy-tailed critical
prior miss probability decays only polylogarithmically in atlas size `S`
(in contrast to polynomial `S^(-α)` decay in the subcritical regime). -/
theorem critMissProb_ge_of_atlasSize {b S : ℝ} (hb : 1 < b)
    {B : ℕ} (hsize : b ^ B ≤ S) :
    1 / Real.sqrt (4 * (Real.log S / Real.log b) + 1) ≤ critMissProb B := by
  have hlb := (critMissProb_bounds B).1
  refine le_trans ?_ hlb
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlog_le : (B : ℝ) * Real.log b ≤ Real.log S := by
    have h := Real.log_le_log (pow_pos hb0 B) hsize
    rwa [Real.log_pow] at h
  have hB_le : (B : ℝ) ≤ Real.log S / Real.log b := (le_div_iff₀ hlogb).mpr hlog_le
  have h41_pos : (0 : ℝ) < ((4 * B + 1 : ℕ) : ℝ) := by positivity
  have hrad_le : ((4 * B + 1 : ℕ) : ℝ) ≤ 4 * (Real.log S / Real.log b) + 1 := by
    push_cast; linarith
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h41_pos) (Real.sqrt_le_sqrt hrad_le)

end Hstar.EGraph
