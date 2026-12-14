module

public import Hstar.Diffusion.NoisyProbeDesign
import Hstar.Pair.Enumeration

/-!
# Noisy identification with pooled probes

Given one selective probe per hypothesis, a finite binary decision tree
can attain small worst-case error. We average over all pools to contract
the sum of pairwise square roots of unnormalized posterior weights.
-/

@[expose] public section

namespace Hstar.Diffusion.NoisyProbeDesign

open Observation Behavior

/-- A finite Church-pair list with exactly one nonbottom first field,
at the given zero-based index. -/
def marker : ℕ → Behavior
  | 0 => nestedPair 1
  | i + 1 => Algebra.pair ⊥ (marker i)

/-- Selective probes exist simultaneously at every finite size by
restricting these two families to the desired indices. -/
theorem selective (i j : ℕ) : lhsAccepts (nestedPairProbe i) (marker j) ↔ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (lhsAccepts_nestedPairProbe 0 1).trans (by simp)
    | succ j =>
      rw [lhsAccepts, nestedPairProbe, marker, denote_applyArgTerm, Behavior.pair_apply, Behavior.k_apply]
      simp
  | succ i ih =>
    cases j with
    | zero => rw [marker, lhsAccepts_nestedPairProbe]; simp
    | succ j =>
      rw [lhsAccepts, nestedPairProbe, marker, denote_composeProbeTerm, denote_applyArgTerm,
        Behavior.pair_apply]
      change app _ (app (app (app (Algebra.denote .k) (Algebra.denote .identity)) ⊥)
        (marker j)) ≠ ⊥ ↔ _
      rw [Behavior.k_apply, Behavior.identity_apply, Nat.succ_inj]
      exact ih j

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A depth-indexed policy. Each question joins a list of probes. -/
inductive Policy (H : Type*) : ℕ → Type _ where
  | guess (h : H) : Policy H 0
  | ask {n : ℕ} (cs : List Term) (yes no : Policy H n) : Policy H (n + 1)

/-- Every constituent probe belongs to the supplied family. -/
def Policy.Uses (ps : H → Term) {n : ℕ} (p : Policy H n) : Prop :=
  match p with
  | .guess _ => True
  | .ask cs a b => (∀ c ∈ cs, c ∈ Set.range ps) ∧ a.Uses ps ∧ b.Uses ps

/-- Likelihood of one noisy response, with independent flip probability ε. -/
noncomputable def likelihood (beh : H → Behavior) (ε : ℝ) (cs : List Term) (y : Bool) (i : H) :=
  channelLik ε (1 - ε) (lhsAccepts (probePool cs) (beh i)) y

/-- Error conditional on the true hypothesis. -/
noncomputable def Policy.err (beh : H → Behavior) (ε : ℝ) {n : ℕ} (p : Policy H n) (i : H) : ℝ :=
  match p with
  | .guess h => if i = h then 0 else 1
  | .ask cs a b => likelihood beh ε cs true i * a.err beh ε i +
      likelihood beh ε cs false i * b.err beh ε i

/-- Pairwise overlap, excluding self-pairs. -/
noncomputable def overlap (w : H → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else Real.sqrt (w i * w j)

/-- Mean overlap multiplier when a uniformly random subset is tested. -/
noncomputable def rate (ε : ℝ) : ℝ := 1 / 2 + Real.sqrt (ε * (1 - ε))

theorem rate_mem {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    rate ε ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold rate
  constructor
  · positivity
  · have h : Real.sqrt (ε * (1 - ε)) < 1 / 2 := by
      rw [Real.sqrt_lt (mul_nonneg h0.le (by linarith)) (by norm_num)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1.ne)]
    linarith

variable (beh : H → Behavior) (test : H → Term)
    (sel : ∀ i j, lhsAccepts (test i) (beh j) ↔ i = j)

private noncomputable def pool (bits : H → Bool) : List Term :=
  (Finset.univ.filter fun i => bits i).toList.map test

omit [DecidableEq H] in
include sel in
private theorem pool_iff (bits : H → Bool) (i : H) :
    lhsAccepts (probePool (pool test bits)) (beh i) ↔ bits i = true := by
  simp [lhsAccepts_probePool, pool, sel]

private def flip (i : H) : (H → Bool) ≃ (H → Bool) where
  toFun f j := if j = i then !f j else f j
  invFun f j := if j = i then !f j else f j
  left_inv f := by funext j; by_cases h : j = i <;> simp [h]
  right_inv f := by funext j; by_cases h : j = i <;> simp [h]

omit [Fintype H] [DecidableEq H] in
theorem likelihood_mem {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (cs : List Term)
    (i : H) (y : Bool) : 0 < likelihood beh ε cs y i := by
  unfold likelihood channelLik
  split_ifs <;> linarith

include sel in
private theorem contract {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (w : H → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ cs : List Term, (∀ c ∈ cs, c ∈ Set.range test) ∧
      overlap (fun i => w i * likelihood beh ε cs true i) +
      overlap (fun i => w i * likelihood beh ε cs false i) ≤ rate ε * overlap w := by
  let L := fun (f : H → Bool) => likelihood beh ε (pool test f)
  let pair := fun (f : H → Bool) (i j : H) =>
    if i = j then (0 : ℝ) else
      Real.sqrt (w i * L f true i * (w j * L f true j)) +
      Real.sqrt (w i * L f false i * (w j * L f false j))
  have hav (i j : H) : (∑ f, pair f i j) =
      ∑ _ : H → Bool, rate ε * (if i = j then 0 else Real.sqrt (w i * w j)) := by
    by_cases hij : i = j
    · simp [pair, hij]
    have hpair (f : H → Bool) : pair f i j + pair (flip i f) i j =
        2 * (rate ε * Real.sqrt (w i * w j)) := by
      have hs (a b : ℝ) : Real.sqrt (w i * a * (w j * b)) =
          Real.sqrt (w i * w j) * Real.sqrt (a * b) := by
        rw [← Real.sqrt_mul (mul_nonneg (hw i) (hw j))]
        congr 1
        ring
      have hh : 0 ≤ 1 - ε := by linarith
      simp only [pair, hij, ↓reduceIte, hs, L, likelihood, channelLik, pool_iff beh test sel,
        flip, Equiv.coe_fn_mk, Ne.symm hij, Bool.false_eq_true, Bool.not_eq_true', sub_sub_cancel]
      rcases Bool.eq_false_or_eq_true (f i) with hi | hi <;> rcases Bool.eq_false_or_eq_true (f j) with hj | hj <;>
        simp [hi, hj, rate, Real.sqrt_mul_self h0.le, Real.sqrt_mul_self hh,
          mul_comm (1 - ε) ε] <;> ring
    have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun f _ => hpair f)
    rw [Finset.sum_add_distrib, (flip i).sum_comp (fun f => pair f i j),
      ← Finset.mul_sum] at ht
    simp only [hij, ↓reduceIte]
    linarith
  have htot : (∑ f, ∑ i, ∑ j, pair f i j) = ∑ _ : H → Bool, rate ε * overlap w := by
    rw [Finset.sum_comm]
    simp only [overlap, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [hav]
    rw [Finset.sum_comm]
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot.le
  refine ⟨pool test f, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨i, rfl⟩
  simpa only [overlap, ← Finset.sum_add_distrib, ite_add_ite, add_zero, pair, L] using hf

variable [Nonempty H]

include sel in
theorem pooled_risk {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (n : ℕ)
    (w : H → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Policy H n, p.Uses test ∧ ∑ i, w i * p.err beh ε i ≤ rate ε ^ n * overlap w := by
  induction n generalizing w with
  | zero =>
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    refine ⟨.guess j, trivial, ?_⟩
    rw [pow_zero, one_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hle := Finset.single_le_sum (f := fun k => if i = k then 0 else Real.sqrt (w i * w k))
      (fun _ _ => by split <;> positivity) (Finset.mem_univ j)
    refine le_trans ?_ hle
    by_cases he : i = j
    · simp [Policy.err, he]
    · simp only [Policy.err, he, ↓reduceIte, mul_one]
      exact (Real.le_sqrt (hw i) (mul_nonneg (hw i) (hw j))).mpr
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (hj i hi) (hw i))
  | succ n ih =>
    obtain ⟨cs, hu, hc⟩ := contract beh test sel h0 h1 w hw
    have hn (y i) := mul_nonneg (hw i) (likelihood_mem beh h0 h1 cs i y).le
    obtain ⟨a, hua, ha⟩ := ih _ (hn true)
    obtain ⟨b, hub, hb⟩ := ih _ (hn false)
    refine ⟨.ask cs a b, ⟨hu, hua, hub⟩, ?_⟩
    simp only [Policy.err, mul_add, ← mul_assoc, Finset.sum_add_distrib]
    apply (add_le_add ha hb).trans
    rw [← mul_add, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (pow_nonneg (rate_mem h0 h1).1.le _)

omit [Nonempty H] [Fintype H] in
theorem Policy.err_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    {n : ℕ} (p : Policy H n) (i : H) : 0 ≤ p.err beh ε i := by
  induction p with
  | guess => unfold err; split <;> norm_num
  | ask cs a b ha hb =>
    exact add_nonneg (mul_nonneg (likelihood_mem beh h0 h1 cs i true).le ha)
      (mul_nonneg (likelihood_mem beh h0 h1 cs i false).le hb)

include sel in
theorem weighted_rounds {ε δ : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (hd : 0 < δ)
    (w : H → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (n : ℕ) (hn : 2 * Real.log (Fintype.card H) - Real.log δ ≤ -(n : ℝ) * Real.log (rate ε)) :
    ∃ p : Policy H n, p.Uses test ∧ ∀ i, w i * p.err beh ε i ≤ δ := by
  obtain ⟨p, huse, hp⟩ := pooled_risk beh test sel h0 h1 n w hw
  have hr := (rate_mem h0 h1).1
  have hc : overlap w ≤ (Fintype.card H : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _ : H, ∑ _ : H, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split
        · exact zero_le_one
        · exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_left (hw j) (hu i)).trans (hu j))
      _ = _ := by simp [sq]
  refine ⟨p, huse, fun i => ?_⟩
  apply (Finset.single_le_sum (f := fun j => w j * p.err beh ε j)
    (fun j _ => mul_nonneg (hw j) (p.err_nonneg beh h0 h1 j))
    (Finset.mem_univ i)).trans
  refine hp.trans ((mul_le_mul_of_nonneg_left hc (pow_nonneg hr.le n)).trans ?_)
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← Real.log_le_log_iff (by positivity) hd, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith

include sel in
theorem pooled_rounds {ε δ : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (hd : 0 < δ)
    (n : ℕ) (hn : 2 * Real.log (Fintype.card H) - Real.log δ ≤ -(n : ℝ) * Real.log (rate ε)) :
    ∃ p : Policy H n, p.Uses test ∧ ∀ i, p.err beh ε i ≤ δ := by
  simpa only [one_mul] using weighted_rounds beh test sel h0 h1 hd (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) n hn

/-- A passive schedule tests one named hypothesis each round, independently
of earlier answers. The final guess can use every answer. -/
def Policy.Passive (ps : H → Term) {n : ℕ} (p : Policy H n) (xs : List H) : Prop :=
  match p, xs with
  | .guess _, [] => True
  | .ask cs a b, i :: is => cs = [ps i] ∧ a.Passive ps is ∧ b.Passive ps is
  | _, _ => False

omit [Nonempty H] [Fintype H] in
include sel in
private theorem passive_pair {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    {n : ℕ} (p : Policy H n) (xs : List H) (hp : p.Passive test xs)
    {i j : H} (hi : i ∉ xs) (hj : j ∉ xs) (hne : i ≠ j) :
    1 ≤ p.err beh ε i + p.err beh ε j := by
  induction p generalizing xs with
  | guess k =>
    by_cases he : i = k
    · subst k
      simp [Policy.err, hne.symm]
    · by_cases h : j = k <;> simp [Policy.err, he, h]
  | ask cs a b ha hb =>
    cases xs with
    | nil => exact False.elim hp
    | cons k xs =>
      obtain ⟨rfl, hpa, hpb⟩ := hp
      simp only [List.mem_cons, not_or] at hi hj
      have ha' := ha xs hpa hi.2 hj.2
      have hb' := hb xs hpb hi.2 hj.2
      simp only [Policy.err, likelihood, channelLik, probePool, sel, Ne.symm hi.1,
        Ne.symm hj.1, Bool.false_eq_true, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left ha' h0.le,
        mul_le_mul_of_nonneg_left hb' (show 0 ≤ 1 - ε by linarith)]

omit [Nonempty H] in
include sel in
theorem passive_rounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    {n : ℕ} (p : Policy H n) (xs : List H) (hp : p.Passive test xs)
    (herr : ∀ i, p.err beh ε i < 1 / 2) : Fintype.card H ≤ n + 1 := by
  have hlen : xs.length = n := by
    clear herr
    induction p generalizing xs with
    | guess => cases xs <;> simp [Policy.Passive] at hp ⊢
    | ask cs a b ha hb =>
      cases xs with
      | nil => exact False.elim hp
      | cons k xs => exact congrArg Nat.succ (ha xs hp.2.1)
  have hc : (Finset.univ \ xs.toFinset).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra h
    have hi' : i ∉ xs := by simpa using hi
    have hj' : j ∉ xs := by simpa using hj
    linarith [passive_pair beh test sel h0 h1 p xs hp hi' hj' h, herr i, herr j]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hc
  have := xs.toFinset_card_le
  omega

end Hstar.Diffusion.NoisyProbeDesign
