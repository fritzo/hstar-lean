module

public import Hstar.Diffusion.QuotientZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pushforward zeta and the entropy of represented behaviors

A fiber contains all finite terms denoting one behavior. We temper its normalized
mass by a real exponent and count behaviors by surprisal (negative log mass).
All logarithms are natural. Convergence claims use Summable, since a real
infinite sum defaults to zero off its domain of convergence.
-/

@[expose] public section

open Filter Topology Real

namespace Hstar.Diffusion.GrammarWeights

noncomputable section

variable (G : GrammarWeights) (h : 4 * G.app * G.leafWeight ≤ 1)

def surprisal (c : RepresentedBehavior) : ℝ := -log (G.fiberPrior c.val)

def pushforwardZetaTerm (s : ℝ) (c : RepresentedBehavior) : ℝ :=
  G.fiberPrior c.val ^ s

def pushforwardZeta (s : ℝ) : ℝ := ∑' c, G.pushforwardZetaTerm s c

def sCrit : ℝ := sInf {s | Summable (G.pushforwardZetaTerm s)}

include h

theorem prior_pos (c : RepresentedBehavior) : 0 < G.fiberPrior c.val :=
  div_pos (G.fiberWeight_pos h c.property) (G.totalWeight_pos h)

theorem surprisal_nonneg (c : RepresentedBehavior) : 0 ≤ G.surprisal c :=
  neg_nonneg.mpr (log_nonpos (G.prior_pos h c).le
    ((div_le_one (G.totalWeight_pos h)).mpr (G.fiberWeight_le_totalWeight h _)))

theorem pushforwardZetaTerm_eq (s : ℝ) (c : RepresentedBehavior) :
    G.pushforwardZetaTerm s c = exp (-s * G.surprisal c) := by
  rw [pushforwardZetaTerm, rpow_def_of_pos (G.prior_pos h c), surprisal, neg_mul_neg, mul_comm]

theorem prior_hasSum : HasSum (fun c : RepresentedBehavior => G.fiberPrior c.val) 1 := by
  have H := (G.summable_fiberWeight_represented h).hasSum.div_const G.totalWeight
  rw [G.tsum_fiberWeight_represented h, div_self (G.totalWeight_pos h).ne'] at H
  exact H

theorem summable_pushforward_one : Summable (G.pushforwardZetaTerm 1) := by
  change Summable (fun c => G.pushforwardZetaTerm 1 c)
  simpa [pushforwardZetaTerm] using (G.prior_hasSum h).summable

theorem summable_pushforward_mono {s t : ℝ} (hst : s ≤ t)
    (hs : Summable (G.pushforwardZetaTerm s)) : Summable (G.pushforwardZetaTerm t) := by
  refine hs.of_nonneg_of_le (fun c => (rpow_pos_of_pos (G.prior_pos h c) _).le) fun c => ?_
  rw [G.pushforwardZetaTerm_eq h, G.pushforwardZetaTerm_eq h]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (G.surprisal_nonneg h c))

theorem summable_pushforward_nonneg {s : ℝ} (hs : Summable (G.pushforwardZetaTerm s)) : 0 ≤ s := by
  by_contra! hn
  have H := G.summable_pushforward_mono h hn.le hs
  apply not_summable_quotientZetaTerm_of_lt betaCritHstar_pos
  change Summable (fun c => G.pushforwardZetaTerm 0 c) at H
  change Summable (fun c => quotientZetaTerm 0 c)
  simpa [quotientZetaTerm, pushforwardZetaTerm] using H

theorem sCrit_nonneg : 0 ≤ G.sCrit :=
  le_csInf ⟨1, G.summable_pushforward_one h⟩ fun _ hs => G.summable_pushforward_nonneg h hs

theorem sCrit_le {s : ℝ} (hs : Summable (G.pushforwardZetaTerm s)) : G.sCrit ≤ s :=
  csInf_le ⟨0, fun _ ht => G.summable_pushforward_nonneg h ht⟩ hs

theorem sCrit_le_one : G.sCrit ≤ 1 := G.sCrit_le h (G.summable_pushforward_one h)

theorem not_summable_pushforward_of_lt {s : ℝ} (hs : s < G.sCrit) :
    ¬ Summable (G.pushforwardZetaTerm s) := fun ht => hs.not_ge (G.sCrit_le h ht)

theorem summable_pushforward_of_gt {s : ℝ} (hs : G.sCrit < s) :
    Summable (G.pushforwardZetaTerm s) := by
  obtain ⟨_, ht, hl⟩ := exists_lt_of_csInf_lt
    (show {t | Summable (G.pushforwardZetaTerm t)}.Nonempty from ⟨1, G.summable_pushforward_one h⟩) hs
  exact G.summable_pushforward_mono h hl.le ht

theorem finite_surprisal_le (B : ℝ) : {c | G.surprisal c ≤ B}.Finite := by
  have H := (G.prior_hasSum h).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (exp_pos (-B)))
  apply (show {c : RepresentedBehavior | ¬ G.fiberPrior c.val < exp (-B)}.Finite from H).subset
  intro c hc
  change G.surprisal c ≤ B at hc
  exact not_lt.mpr ((le_log_iff_exp_le (G.prior_pos h c)).mp (neg_le.mp hc))

def surprisalSlice (B : ℝ) := (G.finite_surprisal_le h B).toFinset

def surprisalCount (B : ℝ) := (G.surprisalSlice h B).card

@[simp] theorem mem_surprisalSlice {B : ℝ} {c : RepresentedBehavior} :
    c ∈ G.surprisalSlice h B ↔ G.surprisal c ≤ B := Set.Finite.mem_toFinset _

theorem surprisalCount_mono : Monotone (G.surprisalCount h) :=
  fun _ _ hab => Finset.card_le_card fun _ hc =>
    (G.mem_surprisalSlice h).mpr (((G.mem_surprisalSlice h).mp hc).trans hab)

theorem surprisalCount_le_zeta {s : ℝ} (hs : Summable (G.pushforwardZetaTerm s)) (B : ℝ) :
    (G.surprisalCount h B : ℝ) ≤ G.pushforwardZeta s * exp (s * B) := by
  rw [← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul]
  unfold surprisalCount
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum fun c hc => ?_) (hs.sum_le_tsum _
    (fun c _ => (rpow_pos_of_pos (G.prior_pos h c) _).le))
  rw [G.pushforwardZetaTerm_eq h]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((G.mem_surprisalSlice h).mp hc)
    (neg_nonpos.mpr (G.summable_pushforward_nonneg h hs)))

theorem surprisalCount_le_exp (B : ℝ) : (G.surprisalCount h B : ℝ) ≤ exp B := by
  simpa [pushforwardZeta, pushforwardZetaTerm, (G.prior_hasSum h).tsum_eq] using
    G.surprisalCount_le_zeta h (G.summable_pushforward_one h) B

omit h in
def churchPair (c d : RepresentedBehavior) : RepresentedBehavior :=
  ⟨pairBehavior c.val d.val, by
    obtain ⟨t, ht⟩ := c.property
    obtain ⟨u, hu⟩ := d.property
    exact ⟨.app (.app .pair t) u, by rw [← ht, ← hu]; rfl⟩⟩

def pairFactor : ℝ := G.app ^ 2 * G.weight .pair * G.totalWeight

def pairCost : ℝ := -log G.pairFactor

theorem pairFactor_pos : 0 < G.pairFactor :=
  mul_pos (mul_pos (pow_pos G.app_pos _) (G.weight_pos _)) (G.totalWeight_pos h)

theorem pairFactor_lt_one : G.pairFactor < 1 := by
  have H : G.app * G.totalWeight ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left (G.totalWeight_le h) G.app_pos.le]
  have hw : G.weight .pair ≤ G.totalWeight :=
    (G.summable_weight h).le_tsum .pair (fun t _ => (G.weight_pos t).le)
  calc
    _ ≤ G.app ^ 2 * G.totalWeight * G.totalWeight :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (G.totalWeight_pos h).le
    _ = (G.app * G.totalWeight) ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_pos G.app_pos (G.totalWeight_pos h)).le H _
    _ < 1 := by norm_num

theorem fiberWeight_pair (c d : RepresentedBehavior) :
    G.app ^ 2 * G.weight .pair * (G.fiberWeight c.val * G.fiberWeight d.val) ≤
      G.fiberWeight (churchPair c d).val := by
  let f : Term × Term → Term := fun p => .app (.app .pair p.1) p.2
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    simpa [f] using he
  have H := ((G.summable_fiberTermWeight h c.val).mul_of_nonneg
    (G.summable_fiberTermWeight h d.val) (G.fiberTermWeight_nonneg _)
    (G.fiberTermWeight_nonneg _)).mul_left (G.app ^ 2 * G.weight .pair)
  have L := H.tsum_le_tsum_of_inj f hi (fun t _ => G.fiberTermWeight_nonneg _ t)
    (g := G.fiberTermWeight (churchPair c d).val)
  suffices ∀ p : Term × Term, G.app ^ 2 * G.weight .pair *
      (G.fiberTermWeight c.val p.1 * G.fiberTermWeight d.val p.2) ≤
      G.fiberTermWeight (churchPair c d).val (f p) by
    specialize L this (G.summable_fiberTermWeight h _)
    rw [H.tsum_prod] at L
    simp only [tsum_mul_left, tsum_mul_right] at L
    exact L
  rintro ⟨a,b⟩
  have hn := G.fiberTermWeight_nonneg (churchPair c d).val (f (a,b))
  by_cases ha : Algebra.denote a = c.val
  · by_cases hb : Algebra.denote b = d.val
    · have he : Algebra.denote (f (a,b)) = (churchPair c d).val := by
        change pairBehavior (Algebra.denote a) (Algebra.denote b) = pairBehavior _ _
        rw [ha, hb]
      simp only [fiberTermWeight, ite_eq_left ha, ite_eq_left hb, ite_eq_left he]
      simp only [f, weight]
      exact le_of_eq (by ring)
    · simpa [fiberTermWeight, hb] using hn
  · simpa [fiberTermWeight, ha] using hn

theorem fiberPrior_pair (c d : RepresentedBehavior) :
    G.pairFactor * G.fiberPrior c.val * G.fiberPrior d.val ≤ G.fiberPrior (churchPair c d).val := by
  unfold pairFactor fiberPrior
  have hp := G.totalWeight_pos h
  convert div_le_div_of_nonneg_right (G.fiberWeight_pair h c d) hp.le using 1
  field_simp

theorem surprisal_pair (c d : RepresentedBehavior) :
    G.surprisal (churchPair c d) ≤ G.surprisal c + G.surprisal d + G.pairCost := by
  have H := log_le_log (mul_pos (mul_pos (G.pairFactor_pos h) (G.prior_pos h c))
    (G.prior_pos h d)) (G.fiberPrior_pair h c d)
  rw [log_mul (mul_pos (G.pairFactor_pos h) (G.prior_pos h c)).ne' (G.prior_pos h d).ne',
    log_mul (G.pairFactor_pos h).ne' (G.prior_pos h c).ne'] at H
  unfold surprisal pairCost
  linarith

theorem surprisalCount_supermultiplicative (A B : ℝ) :
    G.surprisalCount h A * G.surprisalCount h B ≤ G.surprisalCount h (A + B + G.pairCost) := by
  unfold surprisalCount
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => churchPair p.1 p.2) ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact (G.mem_surprisalSlice h).mpr ((G.surprisal_pair h _ _).trans
      (add_le_add_left (add_le_add ((G.mem_surprisalSlice h).mp ha)
        ((G.mem_surprisalSlice h).mp hb)) _))
  · intro p _ q _ he
    obtain ⟨ha,hb⟩ := pairBehavior_inj (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)


theorem pairCost_pos : 0 < G.pairCost :=
  neg_pos.mpr (log_neg (G.pairFactor_pos h) (G.pairFactor_lt_one h))

private theorem count_blocks (B : ℝ) {k : ℕ} (hk : 0 < k) :
    G.surprisalCount h B ^ k ≤ G.surprisalCount h (k * (B + G.pairCost) - G.pairCost) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · simp [hz]
    rw [pow_succ, Nat.cast_succ, show ((k : ℝ) + 1) * (B + G.pairCost) - G.pairCost =
      k * (B + G.pairCost) - G.pairCost + B + G.pairCost by ring]
    exact (Nat.mul_le_mul_right _ (ih (Nat.pos_of_ne_zero hz))).trans
      (G.surprisalCount_supermultiplicative h _ _)

private theorem budget_nonneg {B : ℝ} (hp : 0 < G.surprisalCount h B) : 0 ≤ B := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hp
  exact (G.surprisal_nonneg h c).trans ((G.mem_surprisalSlice h).mp hc)

/-- Repeating the same finite slice removes the zeta prefactor. -/
theorem surprisalCount_le_exp_sCrit (B : ℝ) :
    (G.surprisalCount h B : ℝ) ≤ exp (G.sCrit * (B + G.pairCost)) := by
  by_cases hp : 0 < G.surprisalCount h B
  swap
  · simp [Nat.eq_zero_of_not_pos hp, (exp_pos _).le]
  have hd := add_pos_of_nonneg_of_pos (G.budget_nonneg h hp) (G.pairCost_pos h)
  rw [← log_le_iff_le_exp (Nat.cast_pos.mpr hp), ← div_le_iff₀ hd]
  refine le_csInf ⟨1, G.summable_pushforward_one h⟩ ?_
  intro s hs
  change Summable (G.pushforwardZetaTerm s) at hs
  rw [div_le_iff₀ hd, log_le_iff_le_exp (Nat.cast_pos.mpr hp)]
  by_contra! hl
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (exp_pos _)).mpr hl)
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_gt_atTop (G.pushforwardZeta s)))).exists
  rw [div_pow, lt_div_iff₀ (pow_pos (exp_pos _) _), ← exp_nat_mul] at hk'
  apply hk'.not_ge
  rw [mul_left_comm (k : ℝ)]
  have H := (G.count_blocks h B hk).trans (G.surprisalCount_mono h
    (sub_le_self _ (G.pairCost_pos h).le))
  refine le_trans ?_ (G.surprisalCount_le_zeta h hs ((k : ℝ) * (B + G.pairCost)))
  exact_mod_cast H

/-- Unit intervals of surprisal turn a counting bound into a geometric series. -/
private theorem geometric_bound {a s : ℝ} (ha : 0 ≤ a) (hs : a < s)
    (hc : ∀ B, (G.surprisalCount h B : ℝ) ≤ exp (a * (B + G.pairCost))) :
    Summable (G.pushforwardZetaTerm s) ∧
      G.pushforwardZeta s ≤ exp (a * (1 + G.pairCost)) / (1 - exp (-(s - a))) := by
  let r := exp (-(s - a))
  let A := exp (a * (1 + G.pairCost))
  have hr : 0 < r := exp_pos _
  have hl : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have H := (summable_geometric_of_lt_one hr.le hl).mul_left A
  let f := fun c => ⌊G.surprisal c⌋₊
  have bound (u : Finset RepresentedBehavior) :
      ∑ c ∈ u, G.pushforwardZetaTerm s c ≤ A / (1 - r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := u.image f) (g := f)
      (fun c hc' => Finset.mem_image_of_mem f hc')]
    have he : ∑' n : ℕ, A * r ^ n = A / (1 - r) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hl, div_eq_mul_inv]
    rw [← he]
    refine le_trans (Finset.sum_le_sum fun n _ => ?_)
      (H.sum_le_tsum _ (fun n _ => mul_nonneg (exp_pos _).le (pow_nonneg hr.le _)))
    let v := u.filter (fun c => f c = n)
    have hv : v ⊆ G.surprisalSlice h (n + 1) := by
      intro c hm
      rw [G.mem_surprisalSlice h, ← (Finset.mem_filter.mp hm).2]
      exact (Nat.lt_floor_add_one _).le
    calc
      _ ≤ ∑ _c ∈ v, exp (-s * n) := by
        refine Finset.sum_le_sum fun c hm => ?_
        rw [G.pushforwardZetaTerm_eq h, ← (Finset.mem_filter.mp hm).2]
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.floor_le (G.surprisal_nonneg h c))
          (neg_nonpos.mpr (ha.trans hs.le)))
      _ ≤ exp (a * (n + 1 + G.pairCost)) * exp (-s * n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hv)).trans
          (hc _)) (exp_pos _).le
      _ = A * r ^ n := by
        unfold A r
        rw [← exp_nat_mul, ← exp_add, ← exp_add]
        ring_nf
  have Hs := summable_of_sum_le (f := G.pushforwardZetaTerm s)
    (fun c => (rpow_pos_of_pos (G.prior_pos h c) _).le) bound
  exact ⟨Hs, le_of_tendsto Hs.hasSum (Eventually.of_forall bound)⟩

theorem pushforwardZeta_le_geometric {s : ℝ} (hs : G.sCrit < s) :
    G.pushforwardZeta s ≤ exp (G.sCrit * (1 + G.pairCost)) / (1 - exp (-(s - G.sCrit))) :=
  (G.geometric_bound h (G.sCrit_nonneg h) hs (G.surprisalCount_le_exp_sCrit h)).2

theorem pushforwardZeta_le_simple_pole {s : ℝ} (hs : G.sCrit < s) :
    G.pushforwardZeta s ≤ exp (G.sCrit * (1 + G.pairCost)) * (1 / (s - G.sCrit) + 1) := by
  refine (G.pushforwardZeta_le_geometric h hs).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hd := sub_pos.mpr hs
  rw [exp_neg, div_add_one hd.ne', add_comm 1, ← inv_div]
  apply inv_anti₀ (by positivity)
  have he := inv_anti₀ (by positivity) (add_one_le_exp (s - G.sCrit))
  have hid : (s - G.sCrit) / (s - G.sCrit + 1) = 1 - (s - G.sCrit + 1)⁻¹ := by
    field_simp
    ring
  linarith


/-- Fekete's block argument for real budgets. Each block pays one pairing cost.
If no block beats a smaller rate, the geometric estimate contradicts divergence. -/
theorem tendsto_log_surprisalCount_div_real :
    Tendsto (fun x : ℝ => log (G.surprisalCount h x) / x) atTop (𝓝 G.sCrit) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hn : a < 0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      refine hn.trans_le (div_nonneg ?_ hx.le)
      by_cases hz : G.surprisalCount h x = 0
      · simp [hz]
      exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    have ha0 := le_of_not_gt hn
    obtain ⟨s,has,hsc⟩ := exists_between ha
    have hex : ∃ B, exp (a * (B + G.pairCost)) < (G.surprisalCount h B : ℝ) := by
      by_contra! hc
      exact G.not_summable_pushforward_of_lt h hsc (G.geometric_bound h ha0 has hc).1
    obtain ⟨B,hB⟩ := hex
    have hp := (exp_pos _).trans hB
    let D := B + G.pairCost
    have hd : 0 < D := add_pos_of_nonneg_of_pos (G.budget_nonneg h (Nat.cast_pos.mp hp))
      (G.pairCost_pos h)
    have hrate : a < log (G.surprisalCount h B) / D :=
      (lt_div_iff₀ hd).mpr ((lt_log_iff_exp_lt hp).mpr hB)
    have ht := (tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_div_const hd)).mul_const
      (log (G.surprisalCount h B) / D)
    rw [one_mul] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hrate), eventually_ge_atTop D] with x hx hxD
    have hx0 := hd.trans_le hxD
    let k := ⌊x / D⌋₊
    have hk : 0 < k := Nat.floor_pos.mpr ((one_le_div hd).mpr hxD)
    have hu : (k : ℝ) * D ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (div_pos hx0 hd).le)
    have hc := (G.count_blocks h B hk).trans (G.surprisalCount_mono h
      ((sub_le_self _ (G.pairCost_pos h).le).trans hu))
    have hl := log_le_log (pow_pos hp k) (by exact_mod_cast hc :
      (G.surprisalCount h B : ℝ) ^ k ≤ G.surprisalCount h x)
    rw [log_pow] at hl
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hl hx0.le)
    change a < (k : ℝ) / (x / D) * (log (G.surprisalCount h B) / D) at hx
    convert hx using 1
    field_simp
  · intro a ha
    have ht := (tendsto_const_nhds (x := G.sCrit) (f := (atTop : Filter ℝ))).add
      ((tendsto_const_nhds (x := G.sCrit * G.pairCost)).div_atTop tendsto_id)
    rw [add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds ha), eventually_gt_atTop (0 : ℝ)] with x hx hx0
    by_cases hz : G.surprisalCount h x = 0
    · simpa [hz] using (G.sCrit_nonneg h).trans_lt ha
    have hp : 0 < (G.surprisalCount h x : ℝ) := by positivity
    have hl := (log_le_iff_le_exp hp).mpr (G.surprisalCount_le_exp_sCrit h x)
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hl hx0.le) ?_
    rwa [mul_add, add_div, mul_div_cancel_right₀ _ hx0.ne']

theorem tendsto_log_surprisalCount_div :
    Tendsto (fun n : ℕ => log (G.surprisalCount h n) / (n : ℝ)) atTop (𝓝 G.sCrit) :=
  (G.tendsto_log_surprisalCount_div_real h).comp tendsto_natCast_atTop_atTop

/-- A convergent moment below one bounds the Shannon entropy series. -/
theorem summable_entropy_of_sCrit_lt_one (hl : G.sCrit < 1) :
    Summable (fun c => G.fiberPrior c.val * G.surprisal c) := by
  obtain ⟨s,hs,hs1⟩ := exists_between hl
  have hd := sub_pos.mpr hs1
  refine ((G.summable_pushforward_of_gt h hs).div_const (1 - s)).of_nonneg_of_le
    (fun c => mul_nonneg (G.prior_pos h c).le (G.surprisal_nonneg h c)) fun c => ?_
  rw [le_div_iff₀ hd, G.pushforwardZetaTerm_eq h, mul_assoc, mul_comm (G.surprisal c),
    show -s * G.surprisal c = log (G.fiberPrior c.val) + (1 - s) * G.surprisal c by
      unfold surprisal; ring, exp_add, exp_log (G.prior_pos h c)]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((1 - s) * G.surprisal c)])
    (G.prior_pos h c).le


theorem summable_pushforward_iff {s : ℝ} :
    Summable (G.pushforwardZetaTerm s) ↔
      Summable (fun c : RepresentedBehavior => G.fiberWeight c.val ^ s) := by
  have ht := G.totalWeight_pos h
  have he : G.pushforwardZetaTerm s = fun c : RepresentedBehavior =>
      G.fiberWeight c.val ^ s / G.totalWeight ^ s := by
    funext c
    exact div_rpow (G.fiberWeight_nonneg _) ht.le s
  rw [he]
  refine ⟨fun H => ?_, fun H => H.div_const _⟩
  simpa [mul_div_cancel₀ _ (rpow_pos_of_pos ht s).ne'] using H.mul_left (G.totalWeight ^ s)

omit h

section Uniform

variable {β s : ℝ}

local notation "U" => uniformSizeGrammar
local notation "R" => log 12

/-- Below exponent one, distribute the fiber power over the individual terms
using the decreasing multiplier with exponent s - 1. -/
theorem uniform_fiberWeight_rpow_le (hb : R ≤ β) (hs : s ≤ 1) (hr : R ≤ s * β)
    (c : RepresentedBehavior) :
    (U β).fiberWeight c.val ^ s ≤ (U (s * β)).fiberWeight c.val := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  have h₁ := uniformSizeGrammar_critical_of_ge_log_twelve hr
  have hp := (U β).fiberWeight_pos h₀ c.property
  rw [← sub_add_cancel s 1, rpow_add hp, rpow_one, sub_add_cancel]
  unfold fiberWeight
  rw [← tsum_mul_left]
  refine (((U β).summable_fiberTermWeight h₀ _).mul_left _).tsum_le_tsum
    (fun t => ?_) ((U (s * β)).summable_fiberTermWeight h₁ _)
  by_cases ht : Algebra.denote t = c.val
  · have hw := (U β).weight_le_fiberWeight h₀ t
    rw [ht] at hw
    simp only [fiberTermWeight, ite_eq_left ht]
    have htpos := (U β).weight_pos t
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos htpos hw (sub_nonpos.mpr hs))
      htpos.le).trans_eq ?_
    calc
      _ = (U β).weight t ^ s := by
        conv_rhs => rw [← sub_add_cancel s 1, rpow_add htpos, rpow_one]
      _ = _ := by
        rw [rpow_def_of_pos htpos, uniformSizeGrammar_weight, log_exp, uniformSizeGrammar_weight]
        ring_nf
  · simp [fiberTermWeight, ht]

theorem uniform_fiber_power_sum_le (hb : R ≤ β) (hs : s ≤ 1) (hr : R ≤ s * β) :
    Summable (fun c : RepresentedBehavior => (U β).fiberWeight c.val ^ s) ∧
    ∑' c : RepresentedBehavior, (U β).fiberWeight c.val ^ s ≤ (U (s * β)).totalWeight := by
  have h₁ := uniformSizeGrammar_critical_of_ge_log_twelve hr
  have H := (U (s * β)).summable_fiberWeight_represented h₁
  have L := uniform_fiberWeight_rpow_le hb hs hr
  have M := H.of_nonneg_of_le (fun c => rpow_nonneg ((U β).fiberWeight_nonneg _) _) L
  exact ⟨M, (M.tsum_le_tsum L H).trans_eq ((U (s * β)).tsum_fiberWeight_represented h₁)⟩

theorem uniform_sCrit_le_raw (hb : R ≤ β) : (U β).sCrit ≤ R / β := by
  have hp := (log_pos (by norm_num : (1 : ℝ) < 12)).trans_le hb
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  apply (U β).sCrit_le h₀
  rw [(U β).summable_pushforward_iff h₀]
  exact (uniform_fiber_power_sum_le hb ((div_le_one hp).mpr hb)
    (by rw [div_mul_cancel₀ _ hp.ne'])).1

theorem uniform_sCrit_lt_one (hb : R < β) : (U β).sCrit < 1 :=
  (uniform_sCrit_le_raw hb.le).trans_lt ((div_lt_one
    ((log_pos (by norm_num : (1 : ℝ) < 12)).trans hb)).mpr hb)

theorem uniform_summable_entropy (hb : R < β) :
    Summable (fun c => (U β).fiberPrior c.val * (U β).surprisal c) :=
  (U β).summable_entropy_of_sCrit_lt_one (uniformSizeGrammar_critical_of_ge_log_twelve hb.le)
    (uniform_sCrit_lt_one hb)

/-- Factor out the cost of a shortest representative at the excess inverse temperature. -/
theorem uniform_fiberWeight_le_critical (hb : R ≤ β) (c : RepresentedBehavior) :
    (U β).fiberWeight c.val ≤ quotientZetaTerm (β - R) c * (U R).fiberWeight c.val := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  have h₁ := uniformSizeGrammar_critical_of_ge_log_twelve (le_refl R)
  unfold fiberWeight
  rw [← tsum_mul_left]
  refine ((U β).summable_fiberTermWeight h₀ _).tsum_le_tsum (fun t => ?_)
    (((U R).summable_fiberTermWeight h₁ _).mul_left _)
  by_cases ht : Algebra.denote t = c.val
  · simp only [fiberTermWeight, ite_eq_left ht, uniformSizeGrammar_weight, quotientZetaTerm,
      ← exp_add, exp_le_exp]
    have hl : (minLeafCount c.val : ℝ) ≤ t.leafCount := by exact_mod_cast minLeafCount_le ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl)]
  · simp [fiberTermWeight, ht]

theorem uniform_fiberWeight_le_half (hb : R ≤ β) (c : RepresentedBehavior) :
    (U β).fiberWeight c.val ≤ quotientZetaTerm (β - R) c * (1 / 2) :=
  (uniform_fiberWeight_le_critical hb c).trans (mul_le_mul_of_nonneg_left
    (((U R).fiberWeight_le_totalWeight (uniformSizeGrammar_critical_of_ge_log_twelve le_rfl) _).trans
      (uniformSizeGrammar_totalWeight_le_half le_rfl)) (quotientZetaTerm_nonneg _ _))

theorem uniform_sCrit_le_quotient (hb : R < β) :
    (U β).sCrit ≤ betaCritHstar / (β - R) := by
  have hd := sub_pos.mpr hb
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb.le
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have hp := (div_pos betaCritHstar_pos hd).trans ht
  apply (U β).sCrit_le h₀
  rw [(U β).summable_pushforward_iff h₀]
  refine (summable_quotientZetaTerm_of_gt ((div_lt_iff₀ hd).mp ht)).of_nonneg_of_le
    (fun c => rpow_nonneg ((U β).fiberWeight_nonneg _) _) fun c => ?_
  have hl := (uniform_fiberWeight_le_half hb.le c).trans
    (mul_le_of_le_one_right (quotientZetaTerm_nonneg _ _) (by norm_num))
  refine (rpow_le_rpow ((U β).fiberWeight_nonneg _) hl hp.le).trans_eq ?_
  rw [rpow_def_of_pos (quotientZetaTerm_pos _ _), quotientZetaTerm, log_exp, quotientZetaTerm]
  ring_nf


/-- The reduction in leaf cost from freely inserting neutral wrappers. -/
def neutralDiscount (β : ℝ) : ℝ := log ((1 - (U β).delta)⁻¹)

theorem uniform_surprisal_le (hb : R ≤ β) (c : RepresentedBehavior) :
    (U β).surprisal c ≤ (β - neutralDiscount β) * minLeafCount c.val := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  obtain ⟨t,ht,hl⟩ := exists_minLeafCount_rep c.property
  have H := (U β).neg_log_fiber_prior_le h₀ ht
  rw [uniformSizeGrammar_weight, log_exp, hl] at H
  have hz := log_nonpos ((U β).totalWeight_pos h₀).le
    ((uniformSizeGrammar_totalWeight_le_half hb).trans (by norm_num))
  unfold surprisal fiberPrior neutralDiscount
  linarith

private theorem quotient_le_rate (hb : R ≤ β)
    (hs : Summable ((U β).pushforwardZetaTerm s)) :
    betaCritHstar ≤ s * (β - neutralDiscount β) := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  apply csInf_le bddBelow_summable_quotientZetaTerm
  refine hs.of_nonneg_of_le (quotientZetaTerm_nonneg _) fun c => ?_
  rw [(U β).pushforwardZetaTerm_eq h₀, quotientZetaTerm, exp_le_exp, neg_mul, neg_mul, mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (uniform_surprisal_le hb c)
    ((U β).summable_pushforward_nonneg h₀ hs))

theorem uniform_sCrit_lower (hb : R ≤ β) :
    0 < betaCritHstar / (β - neutralDiscount β) ∧
      betaCritHstar / (β - neutralDiscount β) ≤ (U β).sCrit := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  have H := quotient_le_rate hb ((U β).summable_pushforward_one h₀)
  rw [one_mul] at H
  have hd := betaCritHstar_pos.trans_le H
  refine ⟨div_pos betaCritHstar_pos hd, le_csInf ⟨1, (U β).summable_pushforward_one h₀⟩ ?_⟩
  exact fun _ hs => (div_le_iff₀ hd).mpr (quotient_le_rate hb hs)

theorem uniform_sCrit_bounds (hb : R < β) :
    0 < (U β).sCrit ∧ (U β).sCrit < 1 :=
  ⟨(uniform_sCrit_lower hb.le).1.trans_le (uniform_sCrit_lower hb.le).2,
    uniform_sCrit_lt_one hb⟩

theorem uniform_scaled_sCrit_lower (hb : R ≤ β) : betaCritHstar ≤ β * (U β).sCrit := by
  have h₀ := uniformSizeGrammar_critical_of_ge_log_twelve hb
  have hd : 0 ≤ neutralDiscount β := log_nonneg ((one_le_inv₀
    ((U β).one_sub_delta_pos h₀)).mpr (sub_le_self _ ((U β).delta_pos h₀).le))
  have hp := (log_pos (by norm_num : (1 : ℝ) < 12)).trans_le hb
  rw [mul_comm, ← div_le_iff₀ hp]
  refine le_trans ?_ (uniform_sCrit_lower hb).2
  have H := quotient_le_rate hb ((U β).summable_pushforward_one h₀)
  rw [one_mul] at H
  exact div_le_div_of_nonneg_left betaCritHstar_pos.le (betaCritHstar_pos.trans_le H)
    (sub_le_self _ hd)

/-- In the cold limit the rescaled pushforward abscissa recovers the
abscissa for shortest descriptions. -/
theorem tendsto_scaled_sCrit :
    Tendsto (fun β : ℝ => β * (U β).sCrit) atTop (𝓝 betaCritHstar) := by
  have ht : Tendsto (fun β : ℝ => R * betaCritHstar / (β - R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-R) tendsto_id)
  have hu := ht.const_add betaCritHstar
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop R] with β hb using uniform_scaled_sCrit_lower hb
  filter_upwards [eventually_gt_atTop R] with β hb
  have hp := (log_pos (by norm_num : (1 : ℝ) < 12)).trans hb
  refine (mul_le_mul_of_nonneg_left (uniform_sCrit_le_quotient hb) hp.le).trans_eq ?_
  have hd := sub_pos.mpr hb
  field_simp
  ring

end Uniform

end

end Hstar.Diffusion.GrammarWeights
