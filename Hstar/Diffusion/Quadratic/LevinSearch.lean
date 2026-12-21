module

public import Hstar.Diffusion.Quadratic.MarginMixture

/-!
# Levin universal search, $Kt$-complexity, and margin-mixture optimality

Formalizes Levin's universal dovetailing search over any hypothesis space
equipped with a sub-probability prior `μ` and step-cost `T`:

1. **Universal dovetailing optimality (`levinSearch_optimal`):** In phase `m`
   (budget `2^m`), each hypothesis `x` receives `⌊2^m * μ x⌋` steps. The total
   work in phase `m` is at most `2^m` (`phaseWork_le`), cumulative work through
   phase `m` is at most `2^(m + 1) - 1` (`cumulWork_le`), and every hypothesis
   `x` with `0 < μ x` and runtime `T` is reached with allowance `≥ T + 1` in
   total cumulative work at most `4 * (T + 1) / μ x`.
2. **Levin complexity (`levinKt`):** `exp (levinKt μ T x) = levinWork μ T x`.
3. **Subcritical margin-mixture instantiation (`ladderMix_levinSearch_le`):**
   Combining `levinSearch_optimal` with `MarginMixture.ladderMix` (whose
   components all have bounded entropy) discovers any size-`n` binary tree
   taking `T` steps in cumulative work at most
   `(32 / 3) * (Nat.log 4 n + 3)^2 * 4^n * (T + 1)`, whereas every fixed
   subcritical PCFG (`0 < p < 1/2`) incurs an exponential penalty
   `≥ (1 / (1 - p)) * 4^n * exp (n * (1 - 2p)^2) * (T + 1)`
   (`subcritical_levinWork_ge_exp`, `levin_marginMixture_exponential_separation`).
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open scoped BigOperators

section AbstractLevin

variable {α : Type*}

/-- Levin step allowance assigned to hypothesis `x` in phase `m` (budget `2^m`). -/
def phaseAllowance (μ : α → ℝ) (m : ℕ) (x : α) : ℕ :=
  Nat.floor ((2 : ℝ) ^ m * μ x)

/-- Total steps executed across all hypotheses in phase `m`. -/
def phaseWork (μ : α → ℝ) (m : ℕ) : ℝ :=
  ∑' x : α, (phaseAllowance μ m x : ℝ)

/-- Cumulative steps executed across phases `0, 1, ..., m`. -/
def cumulWork (μ : α → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), phaseWork μ j

/-- Levin work `(T + 1) / μ x` for a hypothesis `x` with prior `μ x` and runtime `T`. -/
def levinWork (μ : α → ℝ) (T : ℕ) (x : α) : ℝ :=
  ((T + 1 : ℕ) : ℝ) / μ x

/-- Logarithmic Levin complexity `Kt(x) = -log (μ x) + log (T + 1)`. -/
def levinKt (μ : α → ℝ) (T : ℕ) (x : α) : ℝ :=
  -Real.log (μ x) + Real.log ((T + 1 : ℕ) : ℝ)

theorem exp_levinKt_eq_levinWork {μ : α → ℝ} {x : α} (hpos : 0 < μ x) (T : ℕ) :
    Real.exp (levinKt μ T x) = levinWork μ T x := by
  unfold levinKt levinWork
  rw [Real.exp_add, Real.exp_neg, Real.exp_log hpos, Real.exp_log (by positivity),
    div_eq_mul_inv, mul_comm]

theorem phaseAllowance_le_mul {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (m : ℕ) (x : α) :
    (phaseAllowance μ m x : ℝ) ≤ (2 : ℝ) ^ m * μ x :=
  Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) m) (hnonneg x))

theorem phaseAllowance_summable {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsum : Summable μ)
    (m : ℕ) : Summable (fun x => (phaseAllowance μ m x : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ => Nat.cast_nonneg _)
    (phaseAllowance_le_mul hnonneg m) (hsum.mul_left ((2 : ℝ) ^ m))

/-- Total work executed in phase `m` is at most `2^m` for any sub-probability prior. -/
theorem phaseWork_le {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsum : Summable μ)
    (hle1 : ∑' x, μ x ≤ 1) (m : ℕ) :
    phaseWork μ m ≤ (2 : ℝ) ^ m := by
  unfold phaseWork
  have hle : ∑' x, (phaseAllowance μ m x : ℝ) ≤ ∑' x, (2 : ℝ) ^ m * μ x :=
    (phaseAllowance_summable hnonneg hsum m).tsum_le_tsum
      (phaseAllowance_le_mul hnonneg m) (hsum.mul_left _)
  rw [tsum_mul_left] at hle
  exact hle.trans (mul_le_of_le_one_right (pow_nonneg (by norm_num) m) hle1)

/-- Cumulative work across phases `0, ..., m` is at most `2^(m + 1) - 1`. -/
theorem cumulWork_le {μ : α → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) (hsum : Summable μ)
    (hle1 : ∑' x, μ x ≤ 1) (m : ℕ) :
    cumulWork μ m ≤ (2 : ℝ) ^ (m + 1) - 1 := by
  unfold cumulWork
  have h1 : ∑ j ∈ Finset.range (m + 1), phaseWork μ j ≤
      ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ => phaseWork_le hnonneg hsum hle1 j
  have hgeom : ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (m + 1) - 1 := by
    have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
    linarith
  linarith

private theorem exists_pow_two_mul_ge {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ m : ℕ, B ≤ (2 : ℝ) ^ m * r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (B / r)
  refine ⟨k, ?_⟩
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have hbr : B ≤ (k : ℝ) * r := by
    have := mul_le_mul_of_nonneg_right hk.le hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  exact hbr.trans (mul_le_mul_of_nonneg_right hpow hr.le)

/-- **Levin Universal Search Optimality:** For any sub-probability prior `μ`,
any hypothesis `x` with `0 < μ x`, and any step budget `T`, there exists a phase
`m` in which `x` receives at least `T + 1` steps while the cumulative work across
all hypotheses in phases `0, ..., m` is at most `4 * (T + 1) / μ x`. -/
theorem levinSearch_optimal {μ : α → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsum : Summable μ) (hle1 : ∑' x, μ x ≤ 1)
    {x : α} (hpos : 0 < μ x) (T : ℕ) :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance μ m x ∧
      cumulWork μ m ≤ 4 * levinWork μ T x := by
  classical
  have hex : ∃ m : ℕ, ((T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * μ x :=
    exists_pow_two_mul_ge hpos ((T + 1 : ℕ) : ℝ)
  let m := Nat.find hex
  have hm : ((T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * μ x := Nat.find_spec hex
  refine ⟨m, Nat.le_floor hm, ?_⟩
  have hcum := cumulWork_le hnonneg hsum hle1 m
  have hle_pow : (2 : ℝ) ^ (m + 1) ≤ 4 * levinWork μ T x := by
    unfold levinWork
    cases hm0 : m with
    | zero =>
      have hmx_le : μ x ≤ 1 := (hsum.le_tsum x fun y _ => hnonneg y).trans hle1
      have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
      have hdiv : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / μ x :=
        (one_le_div hpos).mpr (hmx_le.trans hT1)
      have hpow : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
      rw [hpow]
      linarith
    | succ k =>
      have hk_lt : (2 : ℝ) ^ k * μ x < ((T + 1 : ℕ) : ℝ) :=
        lt_of_not_ge (Nat.find_min hex (by omega : k < m))
      have hk_div : (2 : ℝ) ^ k ≤ ((T + 1 : ℕ) : ℝ) / μ x :=
        (le_div_iff₀ hpos).mpr hk_lt.le
      have hpow : (2 : ℝ) ^ (k + 1 + 1) = 4 * (2 : ℝ) ^ k := by
        rw [pow_succ, pow_succ]; ring
      rw [hpow]
      linarith
  linarith

end AbstractLevin

section MarginMixtureLevin

/-- On the free magma, every subcritical or critical grammar sums to `1`. -/
theorem freeWeight_hasSum_one (G : Grammar Unit Unit) (hp : 2 * G.p ≤ 1) :
    HasSum (freeWeight G) 1 := by
  have hret : retention G = 1 := by
    unfold retention; exact ite_eq_left hp
  have hlm := lowerMass_hasSum G (free Unit Unit)
  rw [hret] at hlm
  refine hlm.congr_fun fun t => ?_
  exact (lowerMass_free_eq_freeWeight G hp t).symm

/-- The subcritical margin mixture `ladderMix` is a nonnegative sub-probability
distribution (`Summable` with total mass `≤ 1`). -/
theorem ladderMix_nonneg (t : Expr Unit Unit) : 0 ≤ ladderMix t := by
  unfold ladderMix
  refine tsum_nonneg fun k => ?_
  have hp := ladderP_subcritical k
  have hpos : Positive (unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])) := by
    refine ⟨hp.1, by change ladderP k < 1; linarith [hp.2], fun () => ?_, fun () => ?_⟩ <;>
      simp [unitGrammar, Law.mass, Law.point]
  exact mul_nonneg (ladderWeight_pos k).le (freeWeight_pos hpos t).le

private theorem ladderTerm_summable' (t : Expr Unit Unit) :
    Summable (fun k : ℕ => ladderWeight k *
      freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
        (by linarith [(ladderP_subcritical k).2])) t) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) ladderWeight_hasSum.summable
  · have hp := ladderP_subcritical k
    have hpos : Positive (unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])) := by
      refine ⟨hp.1, by change ladderP k < 1; linarith [hp.2], fun () => ?_, fun () => ?_⟩ <;>
        simp [unitGrammar, Law.mass, Law.point]
    exact mul_nonneg (ladderWeight_pos k).le (freeWeight_pos hpos t).le
  · have hp := ladderP_subcritical k
    let G := unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])
    have hfw1 : freeWeight G t ≤ 1 := by
      have hhs := freeWeight_hasSum_one G (by change 2 * ladderP k ≤ 1; linarith [hp.2])
      have hpos : Positive G := by
        refine ⟨hp.1, by change ladderP k < 1; linarith [hp.2], fun () => ?_, fun () => ?_⟩ <;>
          simp [G, unitGrammar, Law.mass, Law.point]
      exact (hhs.summable.le_tsum t fun u _ => (freeWeight_pos hpos u).le).trans_eq hhs.tsum_eq
    exact mul_le_of_le_one_right (ladderWeight_pos k).le hfw1

theorem ladderMix_finset_sum_le_one (s : Finset (Expr Unit Unit)) :
    ∑ t ∈ s, ladderMix t ≤ 1 := by
  unfold ladderMix
  rw [← Summable.tsum_finsetSum (fun t _ => ladderTerm_summable' t)]
  have hle : ∀ k : ℕ,
      ∑ t ∈ s, ladderWeight k *
        freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
          (by linarith [(ladderP_subcritical k).2])) t ≤ ladderWeight k := by
    intro k
    rw [← Finset.mul_sum]
    have hp := ladderP_subcritical k
    let G := unitGrammar (ladderP k) hp.1.le (by linarith [hp.2])
    have hhs := freeWeight_hasSum_one G (by change 2 * ladderP k ≤ 1; linarith [hp.2])
    have hpos : Positive G := by
      refine ⟨hp.1, by change ladderP k < 1; linarith [hp.2], fun () => ?_, fun () => ?_⟩ <;>
        simp [G, unitGrammar, Law.mass, Law.point]
    have hsum_le : ∑ t ∈ s, freeWeight G t ≤ 1 :=
      (hhs.summable.sum_le_tsum s fun u _ => (freeWeight_pos hpos u).le).trans_eq hhs.tsum_eq
    exact mul_le_of_le_one_right (ladderWeight_pos k).le hsum_le
  have hs_sum : Summable (fun k : ℕ => ∑ t ∈ s, ladderWeight k *
      freeWeight (unitGrammar (ladderP k) (ladderP_subcritical k).1.le
        (by linarith [(ladderP_subcritical k).2])) t) :=
    summable_sum fun t _ => ladderTerm_summable' t
  exact (hs_sum.tsum_le_tsum hle ladderWeight_hasSum.summable).trans_eq ladderWeight_hasSum.tsum_eq

theorem ladderMix_summable : Summable ladderMix :=
  summable_of_sum_le ladderMix_nonneg ladderMix_finset_sum_le_one

theorem ladderMix_tsum_le_one : ∑' t, ladderMix t ≤ 1 :=
  le_of_tendsto ladderMix_summable.hasSum
    (Filter.Eventually.of_forall ladderMix_finset_sum_le_one)

private theorem labelWeight_unitGrammar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Expr Unit Unit) :
    labelWeight (unitGrammar p hp0 hp1) v = 1 := by
  induction v with
  | const a => cases a; simp [labelWeight, unitGrammar, Law.mass, Law.point]
  | node b _ _ ih1 ih2 =>
    cases b
    rw [labelWeight, ih1, ih2]
    simp [unitGrammar, Law.mass, Law.point]

/-- Every individual tree in `unitShell n` receives the exact same weight under
`ladderMix`, bounded below by `(3 / (8 * (Nat.log 4 n + 3)^2)) * (1 / 4^n)`. -/
theorem ladderMix_const_on_unitShell (n : ℕ) {t u : Expr Unit Unit}
    (ht : t ∈ unitShell n) (hu : u ∈ unitShell n) :
    ladderMix t = ladderMix u := by
  unfold ladderMix
  refine tsum_congr fun k => ?_
  congr 1
  rw [freeWeight_eq_pow_mul_labelWeight, freeWeight_eq_pow_mul_labelWeight,
    labelWeight_unitGrammar, labelWeight_unitGrammar,
    (mem_unitShell_iff n t).mp ht, (mem_unitShell_iff n u).mp hu]

theorem ladderMix_ge_of_mem_unitShell {n : ℕ} {t : Expr Unit Unit} (ht : t ∈ unitShell n) :
    (3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ n) ≤ ladderMix t := by
  have hshell := ladderMix_shellMass_ge n
  have hconst : shellMass ladderMix (unitShell n) = (catalan n : ℝ) * ladderMix t := by
    unfold shellMass
    rw [Finset.sum_congr rfl fun u hu => ladderMix_const_on_unitShell n hu ht,
      Finset.sum_const, nsmul_eq_mul, unitShell_card]
  rw [hconst] at hshell
  have hcat_pos : (0 : ℝ) < (catalan n : ℝ) := by
    have hne := unitShell_nonempty n
    rw [← Finset.card_pos, unitShell_card] at hne
    exact_mod_cast hne
  have hrew : (3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * ((catalan n : ℝ) / (4 : ℝ) ^ n) =
      (catalan n : ℝ) * ((3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ n)) := by
    ring
  rw [hrew] at hshell
  exact le_of_mul_le_mul_left hshell hcat_pos

/-- **Margin-mixture Levin search upper bound:** Every size-`n` tree taking `T`
evaluation steps is discovered by Levin universal search under `ladderMix` in
cumulative work at most `(32 / 3) * (Nat.log 4 n + 3)^2 * 4^n * (T + 1)`. -/
theorem ladderMix_levinSearch_le {n : ℕ} {t : Expr Unit Unit} (ht : t ∈ unitShell n) (T : ℕ) :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance ladderMix m t ∧
      cumulWork ladderMix m ≤
        (32 / 3 : ℝ) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ n * ((T + 1 : ℕ) : ℝ) := by
  have hlb := ladderMix_ge_of_mem_unitShell ht
  have hpos_lb : 0 < (3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ n) := by
    positivity
  have hpos : 0 < ladderMix t := lt_of_lt_of_le hpos_lb hlb
  obtain ⟨m, hall, hwork⟩ := levinSearch_optimal ladderMix_nonneg ladderMix_summable
    ladderMix_tsum_le_one hpos T
  refine ⟨m, hall, hwork.trans ?_⟩
  unfold levinWork
  have hinv : (ladderMix t)⁻¹ ≤
      ((3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ n))⁻¹ :=
    inv_anti₀ hpos_lb hlb
  have hcalc :
      4 * (((T + 1 : ℕ) : ℝ) / ladderMix t) ≤
        4 * (((T + 1 : ℕ) : ℝ) *
          ((3 / (8 * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ n))⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)
  refine hcalc.trans_eq ?_
  have h4pos : (4 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
  have hlogpos : ((Nat.log 4 n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h4pos, hlogpos]
  ring

/-- Every fixed subcritical PCFG (`0 < p < 1/2`) incurs an exponential Levin
work lower bound `(1 / (1 - p)) * 4^n * exp (n * (1 - 2p)^2) * (T + 1)` on
every size-`n` tree `t ∈ unitShell n`. -/
theorem subcritical_levinWork_ge_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} {t : Expr Unit Unit} (ht : t ∈ unitShell n) (T : ℕ) :
    (1 / (1 - p)) * (4 : ℝ) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) * ((T + 1 : ℕ) : ℝ) ≤
      levinWork (freeWeight (unitGrammar p hp0.le (by linarith))) T t := by
  let G := unitGrammar p hp0.le (by linarith)
  have hlw : labelWeight G t = 1 := labelWeight_unitGrammar p hp0.le (by linarith) t
  have hfw : freeWeight G t = p ^ n * (1 - p) ^ (n + 1) := by
    rw [freeWeight_eq_pow_mul_labelWeight, hlw, mul_one, (mem_unitShell_iff n t).mp ht]
    simp [G, unitGrammar]
  have h1p : 0 < 1 - p := by linarith
  have h4p : 0 < 4 * p * (1 - p) := by positivity
  have hfw_pos : 0 < freeWeight G t := by
    rw [hfw]; exact mul_pos (pow_pos hp0 n) (pow_pos h1p (n + 1))
  have hfactor : freeWeight G t = (1 - p) * (4 * p * (1 - p)) ^ n / (4 : ℝ) ^ n := by
    rw [hfw, mul_pow, mul_pow, pow_succ]
    have h4pos : (4 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
    field_simp [h4pos]
  have hexp_le : 4 * p * (1 - p) ≤ Real.exp (-(1 - 2 * p) ^ 2) := by
    have h1 : 4 * p * (1 - p) = -(1 - 2 * p) ^ 2 + 1 := by ring
    rw [h1]
    exact Real.add_one_le_exp _
  have hpow_le : (4 * p * (1 - p)) ^ n ≤ Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) := by
    calc
      (4 * p * (1 - p)) ^ n ≤ Real.exp (-(1 - 2 * p) ^ 2) ^ n :=
        pow_le_pow_left₀ h4p.le hexp_le n
      _ = Real.exp ((n : ℝ) * -(1 - 2 * p) ^ 2) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) := by congr 1; ring
  have hfw_le : freeWeight G t ≤
      (1 - p) * Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) / (4 : ℝ) ^ n := by
    rw [hfactor]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1p.le) (by positivity)
  have hinv := inv_anti₀ hfw_pos hfw_le
  unfold levinWork
  rw [div_eq_mul_inv]
  have hstep := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
  refine le_trans ?_ hstep
  have h4pos : (4 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
  rw [inv_div, Real.exp_neg]
  field_simp [h1p.ne', h4pos, (Real.exp_pos ((n : ℝ) * (1 - 2 * p) ^ 2)).ne']
  exact le_rfl

/-- **Exponential separation in Levin search:** For any fixed subcritical PCFG
(`0 < p < 1/2`), every size-`n` tree `t ∈ unitShell n`, and every runtime `T`,
the margin mixture `ladderMix` discovers `t` in cumulative work bounded above by
`((32 / 3) * (1 - p) * (Nat.log 4 n + 3)^2 * exp (-n * (1 - 2p)^2))` times the
fixed subcritical PCFG's Levin work `levinWork (freeWeight G) T t`. -/
theorem levin_marginMixture_exponential_separation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} {t : Expr Unit Unit} (ht : t ∈ unitShell n) (T : ℕ) :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance ladderMix m t ∧
      cumulWork ladderMix m ≤
        ((32 / 3 : ℝ) * (1 - p) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 *
          Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2))) *
          levinWork (freeWeight (unitGrammar p hp0.le (by linarith))) T t := by
  obtain ⟨m, hall, hmix⟩ := ladderMix_levinSearch_le ht T
  have hsub := subcritical_levinWork_ge_exp hp0 hp1 ht T
  have h1p : 0 < 1 - p := by linarith
  have hcoef : 0 ≤ (32 / 3 : ℝ) * (1 - p) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 *
      Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) := by positivity
  refine ⟨m, hall, hmix.trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsub hcoef
  refine le_trans ?_ hmul
  have hexp_cancel :
      Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrew :
      ((32 / 3 : ℝ) * (1 - p) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 *
        Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2))) *
        ((1 / (1 - p)) * (4 : ℝ) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) *
          ((T + 1 : ℕ) : ℝ)) =
      (32 / 3 : ℝ) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ n * ((T + 1 : ℕ) : ℝ) := by
    have h1p_cancel : (1 - p) * (1 / (1 - p)) = 1 := by field_simp [h1p.ne']
    calc
      ((32 / 3 : ℝ) * (1 - p) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 *
          Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2))) *
          ((1 / (1 - p)) * (4 : ℝ) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) *
            ((T + 1 : ℕ) : ℝ))
        = (32 / 3 : ℝ) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ n * ((T + 1 : ℕ) : ℝ) *
            ((1 - p) * (1 / (1 - p))) *
            (Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2)) := by
          ring
      _ = (32 / 3 : ℝ) * ((Nat.log 4 n + 3 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ n * ((T + 1 : ℕ) : ℝ) := by
          rw [h1p_cancel, hexp_cancel, mul_one, mul_one]
  linarith

end MarginMixtureLevin

end Hstar.Diffusion.Quadratic
