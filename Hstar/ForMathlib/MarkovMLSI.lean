module

public import Hstar.ForMathlib.MarkovProductEntropy
public import Hstar.ForMathlib.MarkovTilt
import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovHitting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Modified logarithmic Sobolev inequalities of finite reversible chains

The Bobkov–Tetali normalization divides entropy production by twice the
stationary entropy of a positive density. A uniform lower bound by
independent-redraw flow gives a modified constant without a minimum-mass
factor.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β σ : Type*} [Fintype α] [Fintype β] [Fintype σ] (C : ReversibleChain α)

/-- Entropy production for a strictly positive density. -/
noncomputable def entropyProduction (f : α → ℝ) : ℝ :=
  C.dirichlet f (Real.log ∘ f)

/-- The Bobkov–Tetali modified log-Sobolev constant. An empty admissible
family has infimum positive infinity. -/
noncomputable def modifiedLogSobolevConst : EReal :=
  ⨅ f : {f : α → ℝ // (∀ x, 0 < f x) ∧ 0 < C.densityEntropy f},
    ((C.entropyProduction f / (2 * C.densityEntropy f) : ℝ) : EReal)

private theorem log_difference_mul_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total b a with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hb h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.log_le_log ha h))

theorem entropyProduction_nonneg (f : α → ℝ) (hf : ∀ x, 0 < f x) : 0 ≤ C.entropyProduction f :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.flow_nonneg x y) (log_difference_mul_nonneg (hf x) (hf y))) (by norm_num)

theorem entropyProduction_compare_of_flow (D : ReversibleChain α) (a : ℝ)
    (flow : ∀ x y, x ≠ y → a * C.flow x y ≤ D.flow x y)
    (f : α → ℝ) (hf : ∀ x, 0 < f x) : a * C.entropyProduction f ≤ D.entropyProduction f := by
  simp only [entropyProduction, dirichlet, Function.comp_apply, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  by_cases h : x = y
  · simp [h]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (flow x y h) (log_difference_mul_nonneg (hf x) (hf y))

theorem le_modifiedLogSobolevConst_iff {a : ℝ} (ha : 0 ≤ a) :
    (a : EReal) ≤ C.modifiedLogSobolevConst ↔
      ∀ f : α → ℝ, (∀ x, 0 < f x) → 2 * a * C.densityEntropy f ≤ C.entropyProduction f := by
  constructor
  · intro lower f hf
    by_cases pos : 0 < C.densityEntropy f
    · let ratio (g : {g : α → ℝ // (∀ x, 0 < g x) ∧ 0 < C.densityEntropy g}) : EReal :=
        ((C.entropyProduction g / (2 * C.densityEntropy g) : ℝ) : EReal)
      have bound := EReal.coe_le_coe_iff.mp (lower.trans (iInf_le ratio ⟨f, hf, pos⟩))
      have bound' := (le_div_iff₀ (mul_pos (by norm_num) pos)).mp bound
      linarith only [bound']
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt pos)).trans
        (C.entropyProduction_nonneg f hf)
  · intro bound
    refine le_iInf fun f => EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (mul_pos (by norm_num) f.property.2)).mpr ?_)
    have step := bound f.val f.property.1
    linarith only [step]

theorem modifiedLogSobolevConst_nonneg : 0 ≤ C.modifiedLogSobolevConst := by
  simpa only [EReal.coe_zero] using (C.le_modifiedLogSobolevConst_iff (a := 0) le_rfl).mpr
    (fun f hf => by simpa only [mul_zero, zero_mul] using C.entropyProduction_nonneg f hf)

theorem quotient_densityEntropy (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) :
    (C.quotient q hq).densityEntropy f = C.densityEntropy (f ∘ q) := by
  simp only [densityEntropy, C.quotient_mean, Function.comp_def]

theorem quotient_entropyProduction (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) :
    (C.quotient q hq).entropyProduction f = C.entropyProduction (f ∘ q) :=
  C.quotient_dirichlet q hq _ _

theorem modifiedLogSobolevConst_le_quotient (q : α → β) (hq : Function.Surjective q) :
    C.modifiedLogSobolevConst ≤ (C.quotient q hq).modifiedLogSobolevConst := by
  refine le_iInf fun f => ?_
  have pos : 0 < C.densityEntropy (f.val ∘ q) :=
    C.quotient_densityEntropy q hq f.val ▸ f.property.2
  let ratio (g : {g : α → ℝ // (∀ x, 0 < g x) ∧ 0 < C.densityEntropy g}) : EReal :=
    ((C.entropyProduction g / (2 * C.densityEntropy g) : ℝ) : EReal)
  refine (iInf_le ratio ⟨f.val ∘ q, fun x => f.property.1 (q x), pos⟩).trans_eq ?_
  simp only [ratio, C.quotient_entropyProduction, C.quotient_densityEntropy]

/-- The variational entropy cost is minimized at the stationary mean of a
positive density. -/
theorem densityEntropy_eq_sInf_cost (f : α → ℝ) (hf : ∀ x, 0 < f x) :
    C.densityEntropy f = sInf (Set.range (fun t : {t : ℝ // 0 < t} =>
      C.mean (fun x => entropyCost t (f x)))) := by
  have identity (t : ℝ) : C.mean (fun x => entropyCost t (f x)) =
      C.densityEntropy f + entropyCost t (C.mean f) := by
    simpa only [entropy_eq_densityEntropy, Real.sq_sqrt (hf _).le] using
      C.mean_entropyCost t (fun x => Real.sqrt (f x))
  symm
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨⟨C.mean f, C.mean_pos f hf⟩, ?_⟩
    change C.mean (fun x => entropyCost (C.mean f) (f x)) = _
    rw [identity]
    simp [entropyCost, mul_comm]
  · rintro _ ⟨t, rfl⟩
    change _ ≤ C.mean (fun x => entropyCost t (f x))
    rw [identity]
    exact le_add_of_nonneg_right (entropyCost_nonneg t.property (C.mean_pos f hf).le)

theorem densityEntropy_le_of_mass_le (D : ReversibleChain α) {b : ℝ}
    (mass : ∀ x, D.mass x ≤ b * C.mass x) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    D.densityEntropy f ≤ b * C.densityEntropy f := by
  simpa only [entropy_eq_densityEntropy, Real.sq_sqrt (hf _)] using
    C.entropy_le_of_mass_le D mass (fun x => Real.sqrt (f x))

/-- Bounded likelihood comparison for the modified log-Sobolev constant. -/
theorem modifiedLogSobolevConst_reweight (w : α → ℝ) (hw : ∀ x, 0 < w x) {m M : ℝ}
    (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.modifiedLogSobolevConst ≤ (C.reweight w hw).modifiedLogSobolevConst := by
  let D := C.reweight w hw
  have hz := C.mean_pos w hw
  have hM : 0 < M := hz.trans_le
    ((C.mean_mono upper).trans_eq (by simp only [mean, ← Finset.sum_mul, C.mass_sum, one_mul]))
  refine le_iInf fun f => ?_
  change ((m / M : ℝ) : EReal) * C.modifiedLogSobolevConst ≤
    ((D.entropyProduction f.val / (2 * D.densityEntropy f.val) : ℝ) : EReal)
  have bound := C.densityEntropy_le_of_mass_le D (C.reweight_mass_le w hw upper) f.val
    (fun x => (f.property.1 x).le)
  have pos : 0 < C.densityEntropy f.val :=
    pos_of_mul_pos_right (f.property.2.trans_le bound) (div_pos hM hz).le
  let ratio (g : {g : α → ℝ // (∀ x, 0 < g x) ∧ 0 < C.densityEntropy g}) : EReal :=
    ((C.entropyProduction g / (2 * C.densityEntropy g) : ℝ) : EReal)
  refine (mul_le_mul_of_nonneg_left (iInf_le ratio ⟨f.val, f.property.1, pos⟩)
    (EReal.coe_nonneg.mpr (div_nonneg hm.le hM.le))).trans ?_
  simp only [ratio, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have energy : (m / C.mean w) * C.entropyProduction f.val ≤ D.entropyProduction f.val := by
    apply C.entropyProduction_compare_of_flow D _ _ f.val f.property.1
    intro x y h
    change _ ≤ (C.reweight w hw).flow x y
    rw [reweight, C.reweightOn_flow_ne _ _ _ _ _ h, div_mul_eq_mul_div, mul_comm m]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_min (lower x) (lower y)) (C.flow_nonneg x y)) hz.le
  calc
    _ = ((m / C.mean w) * C.entropyProduction f.val) /
        ((M / C.mean w) * (2 * C.densityEntropy f.val)) := by
      rw [← div_mul_div_comm, div_div_div_cancel_right₀ hz.ne']
    _ ≤ ((m / C.mean w) * C.entropyProduction f.val) / (2 * D.densityEntropy f.val) := by
      apply div_le_div_of_nonneg_left
      · exact mul_nonneg (div_nonneg hm.le hz.le) (C.entropyProduction_nonneg _ f.property.1)
      · exact mul_pos (by norm_num) f.property.2
      · linarith only [mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := div_le_div_of_nonneg_right energy (mul_nonneg (by norm_num) f.property.2.le)

theorem modifiedLogSobolevConst_reweightOn (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz)
    {m M : ℝ} (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.modifiedLogSobolevConst ≤ (C.reweightOn w i hw support hz).modifiedLogSobolevConst := by
  have pos (x : α) := hm.trans_le (lower x)
  obtain ⟨q, hq, eq⟩ := C.quotient_reweight_eq_reweightOn w i pos support hz
  rw [← eq]
  exact (C.modifiedLogSobolevConst_reweight w pos hm lower upper).trans
    ((C.reweight w pos).modifiedLogSobolevConst_le_quotient q hq)

private theorem four_sq_sub_le_log_difference_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (a - b) ^ 2 ≤ (a ^ 2 - b ^ 2) * (Real.log (a ^ 2) - Real.log (b ^ 2)) := by
  have ordered (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
      4 * (x - y) ^ 2 ≤ (x ^ 2 - y ^ 2) * (Real.log (x ^ 2) - Real.log (y ^ 2)) := by
    let z := (x - y) / (x + y)
    have denom := add_pos hx hy
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) denom.le
    have hzt : z < 1 := (div_lt_one₀ denom).mpr (by linarith)
    have log := Real.sum_range_le_log_div hz hzt 1
    norm_num at log
    have fraction : (1 + z) / (1 - z) = x / y := by
      have nez : 1 - z ≠ 0 := (sub_pos.mpr hzt).ne'
      apply (div_eq_div_iff nez hy.ne').mpr
      dsimp [z]
      field_simp [denom.ne']
      ring
    rw [fraction, Real.log_div hx.ne' hy.ne'] at log
    have simple := (div_le_iff₀ denom).mp log
    have prod := mul_le_mul_of_nonneg_left simple (show 0 ≤ 4 * (x - y) by linarith)
    rw [Real.log_pow, Real.log_pow]
    push_cast
    nlinarith only [prod]
  rcases le_total b a with h | h
  · exact ordered _ _ ha hb h
  · simpa only [← neg_sub a b, neg_sq, ← neg_sub (a ^ 2) (b ^ 2),
      ← neg_sub (Real.log (a ^ 2)) (Real.log (b ^ 2)), neg_mul_neg] using ordered _ _ hb ha h

/-- In the chosen normalization, twice the usual log-Sobolev constant
is a lower bound for the modified constant. -/
theorem two_mul_logSobolevConst_le_modified :
    (2 : EReal) * C.logSobolevConst ≤ C.modifiedLogSobolevConst := by
  refine le_iInf fun f => ?_
  let g (x : α) := Real.sqrt (f.val x)
  have sqg (x : α) : g x ^ 2 = f.val x := Real.sq_sqrt (f.property.1 x).le
  have entropy : C.entropy g = C.densityEntropy f := by
    simp only [entropy_eq_densityEntropy, sqg]
  have energy : 4 * C.dirichlet g g ≤ C.entropyProduction f := by
    simp only [dirichlet, entropyProduction, Function.comp_apply, ← sq, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
    rw [mul_left_comm 4]
    have bound := four_sq_sub_le_log_difference_mul
      (Real.sqrt_pos_of_pos (f.property.1 x)) (Real.sqrt_pos_of_pos (f.property.1 y))
    rw [← show g x = Real.sqrt (f.val x) from rfl, ← show g y = Real.sqrt (f.val y) from rfl, sqg, sqg] at bound
    exact mul_le_mul_of_nonneg_left bound (C.flow_nonneg x y)
  let ratio (v : {v : α → ℝ // 0 < C.entropy v}) : EReal :=
    ((C.dirichlet v.val v.val / C.entropy v.val : ℝ) : EReal)
  refine (mul_le_mul_of_nonneg_left (iInf_le ratio ⟨g, entropy.symm ▸ f.property.2⟩)
    (by norm_num : (0 : EReal) ≤ 2)).trans ?_
  change (↑(2 : ℝ) : EReal) * ((C.dirichlet g g / C.entropy g : ℝ) : EReal) ≤ _
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff, entropy]
  have pos := f.property.2
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ pos (mul_pos (by norm_num) pos)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right energy pos.le]

private theorem quadratic_entropyCost_le {B u : ℝ} (hB : 1 ≤ B) (hu : 0 < u) (huB : u ≤ B) :
    (u - 1) ^ 2 / (2 * B) ≤ u * Real.log u - u + 1 := by
  let F (x : ℝ) := x * Real.log x - x + 1 - (x - 1) ^ 2 / (2 * B)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have deriv (x : ℝ) (hx : 0 < x) : HasDerivAt F (Real.log x - (x - 1) / B) x := by
    have h := (((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).div_const (2 * B))
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, add_sub_cancel_right]
    field_simp [hBpos.ne']
  have zero : F 1 = 0 := by simp [F]
  suffices h : 0 ≤ F u from sub_nonneg.mp h
  rcases le_total 1 u with hu₁ | hu₁
  · have mono : MonotoneOn F (Set.Icc 1 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (deriv x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        have bounds := Set.mem_Icc.mp (interior_subset hx)
        exact (deriv x (zero_lt_one.trans_le bounds.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have bounds := Set.mem_Icc.mp (interior_subset hx)
        have xp := zero_lt_one.trans_le bounds.1
        rw [(deriv x xp).deriv]
        apply sub_nonneg.mpr
        calc
          _ ≤ (x - 1) / x := div_le_div_of_nonneg_left (sub_nonneg.mpr bounds.1) xp (bounds.2.trans huB)
          _ ≤ Real.log x := by
            rw [sub_div, div_self xp.ne', one_div]
            exact Real.one_sub_inv_le_log_of_pos xp
    exact zero ▸ mono ⟨le_rfl, hu₁⟩ ⟨hu₁, le_rfl⟩ hu₁
  · have anti : AntitoneOn F (Set.Icc u 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (deriv x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        have bounds := Set.mem_Icc.mp (interior_subset hx)
        exact (deriv x (hu.trans_le bounds.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have bounds := Set.mem_Icc.mp (interior_subset hx)
        have xp := hu.trans_le bounds.1
        rw [(deriv x xp).deriv]
        apply sub_nonpos.mpr
        refine (Real.log_le_sub_one_of_pos xp).trans ((le_div_iff₀ hBpos).mpr ?_)
        nlinarith only [mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr hB)]
    exact zero ▸ anti ⟨le_rfl, hu₁⟩ ⟨hu₁, le_rfl⟩ hu₁

private theorem log_difference_mul_le_of_lower {A x y : ℝ} (hA : 0 < A)
    (hx : A ≤ x) (hy : A ≤ y) :
    (x - y) * (Real.log x - Real.log y) ≤ (x - y) ^ 2 / A := by
  have ordered (a b : ℝ) (ha : A ≤ a) (hb : A ≤ b) (ord : b ≤ a) :
      (a - b) * (Real.log a - Real.log b) ≤ (a - b) ^ 2 / A := by
    have pa := hA.trans_le ha
    have pb := hA.trans_le hb
    have log := Real.log_le_sub_one_of_pos (div_pos pa pb)
    rw [Real.log_div pa.ne' pb.ne', div_sub_one pb.ne'] at log
    have bound := log.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ord) hA hb)
    simpa only [← mul_div_assoc, ← sq] using mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ord)
  rcases le_total y x with h | h
  · exact ordered _ _ hx hy h
  · simpa only [← neg_sub x y, ← neg_sub (Real.log x) (Real.log y), neg_mul_neg, neg_sq] using ordered _ _ hy hx h

private theorem le_spectralGap_of_le_modified {a : ℝ} (ha : 0 ≤ a)
    (bound : (a : EReal) ≤ C.modifiedLogSobolevConst) : (a : EReal) ≤ C.spectralGap := by
  apply (C.le_spectralGap_iff ha).mpr
  intro g
  by_contra! bad
  let X := a * C.variance g
  let Y := C.dirichlet g g
  have hy : 0 ≤ Y := C.dirichlet_nonneg g
  have hx : Y < X := bad
  let η := (X - Y) / (X + Y + 1)
  have den : 0 < X + Y + 1 := by linarith
  have hη : 0 < η := div_pos (sub_pos.mpr hx) den
  have hη₁ : η < 1 := (div_lt_one₀ den).mpr (by linarith)
  have hηeq : η * (X + Y + 1) = X - Y := div_mul_cancel₀ _ den.ne'
  let g₀ (x : α) := g x - C.mean g
  let S := 1 + ∑ x, |g₀ x|
  have Spos : 0 < S := by
    have nn : 0 ≤ ∑ x, |g₀ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    dsimp [S]
    linarith
  let t := η / S
  have ht : 0 < t := div_pos hη Spos
  let f (x : α) := 1 + t * g₀ x
  have interval (x : α) : f x ∈ Set.Icc (1 - η) (1 + η) := by
    have size : |g₀ x| ≤ S := (Finset.single_le_sum (fun y _ => abs_nonneg (g₀ y))
        (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
    have bound := mul_le_mul_of_nonneg_left size ht.le
    rw [show t * S = η from div_mul_cancel₀ _ Spos.ne', ← abs_of_pos ht, ← abs_mul] at bound
    obtain ⟨lo, hi⟩ := abs_le.mp bound
    change 1 - η ≤ 1 + t * g₀ x ∧ 1 + t * g₀ x ≤ 1 + η
    exact ⟨by linarith, by linarith⟩
  have hf (x : α) : 0 < f x := (sub_pos.mpr hη₁).trans_le (interval x).1
  have mf : C.mean f = 1 := by
    have split (x : α) : C.mass x * f x = C.mass x + t * (C.mass x * g x) - C.mass x * (t * C.mean g) := by
      dsimp [f, g₀]
      ring
    simp only [mean, split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, C.mass_sum, one_mul]
    ring
  have ent : (t ^ 2 / (2 * (1 + η))) * C.variance g ≤ C.densityEntropy f := by
    have step := C.mean_mono fun x => quadratic_entropyCost_le (by linarith : 1 ≤ 1 + η) (hf x) (interval x).2
    have lhs : C.mean (fun x => (f x - 1) ^ 2 / (2 * (1 + η))) =
        (t ^ 2 / (2 * (1 + η))) * C.variance g := by
      rw [variance, ← C.mean_scale]
      congr 1
      funext x
      dsimp [f, g₀]
      ring
    have rhs : C.mean (fun x => f x * Real.log (f x) - f x + 1) = C.densityEntropy f := by
      have exp (x : α) : C.mass x * (f x * Real.log (f x) - f x + 1) =
          C.mass x * (f x * Real.log (f x)) - C.mass x * f x + C.mass x := by ring
      simp only [densityEntropy, mf, Real.log_one, mul_zero, sub_zero]
      simp only [mean, exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, C.mass_sum]
      rw [show (∑ x, C.mass x * f x) = 1 from mf]
      ring
    rw [lhs, rhs] at step
    exact step
  have energy : C.entropyProduction f ≤ (t ^ 2 / (1 - η)) * Y := by
    simp only [entropyProduction, dirichlet, Function.comp_apply, Y, ← sq, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
    rw [mul_left_comm (t ^ 2 / (1 - η))]
    apply mul_le_mul_of_nonneg_left _ (C.flow_nonneg x y)
    have diff : f x - f y = t * (g x - g y) := by dsimp [f, g₀]; ring
    calc
      _ ≤ (f x - f y) ^ 2 / (1 - η) :=
        log_difference_mul_le_of_lower (sub_pos.mpr hη₁) (interval x).1 (interval y).1
      _ = _ := by rw [diff]; ring
  have order := ((mul_le_mul_of_nonneg_left ent (show 0 ≤ 2 * a by positivity)).trans
    ((C.le_modifiedLogSobolevConst_iff ha).mp bound f hf)).trans energy
  have scaled : t ^ 2 * (X * (1 - η)) ≤ t ^ 2 * (Y * (1 + η)) := by
    have hB : 0 < 1 + η := by positivity
    have hA := sub_pos.mpr hη₁
    have both := mul_le_mul_of_nonneg_right order (show 0 ≤ (1 + η) * (1 - η) from mul_nonneg hB.le hA.le)
    have left : 2 * a * (t ^ 2 / (2 * (1 + η)) * C.variance g) * ((1 + η) * (1 - η)) =
        t ^ 2 * (X * (1 - η)) := by
      dsimp [X]
      field_simp [hB.ne']
    have right : t ^ 2 / (1 - η) * Y * ((1 + η) * (1 - η)) = t ^ 2 * (Y * (1 + η)) := by
      field_simp [hA.ne']
    exact left ▸ right ▸ both
  have final := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos ht)).mp scaled
  nlinarith only [final, hηeq, hη]

/-- Linearizing the modified inequality at a constant density gives the
spectral-gap upper bound. -/
theorem modifiedLogSobolevConst_le_spectralGap : C.modifiedLogSobolevConst ≤ C.spectralGap := by
  by_contra! bad
  obtain ⟨a, lower, upper⟩ := EReal.exists_between_coe_real bad
  have gap0 : (0 : EReal) ≤ C.spectralGap := by
    simpa only [EReal.coe_zero] using (C.le_spectralGap_iff (a := 0) le_rfl).mpr
      (fun f => by simpa only [zero_mul] using C.dirichlet_nonneg f)
  have ha : 0 ≤ a := EReal.coe_nonneg.mp (gap0.trans lower.le)
  exact lower.not_ge (C.le_spectralGap_of_le_modified ha upper.le)

private def redraw : ReversibleChain α :=
  ofKernel C.mass (fun _ y => C.mass y) C.mass_pos C.mass_sum (fun _ y => (C.mass_pos y).le)
    (fun _ => C.mass_sum) (fun x y => mul_comm (C.mass x) (C.mass y))

private theorem redraw_entropyProduction_ge (f : α → ℝ) (hf : ∀ x, 0 < f x) :
    C.densityEntropy f ≤ C.redraw.entropyProduction f := by
  let m := C.mean f
  have hm : 0 < m := C.mean_pos f hf
  have log_le : C.mean (Real.log ∘ f) ≤ Real.log m := by
    calc
      _ ≤ C.mean (fun x => Real.log m + (f x / m - 1)) := by
        apply C.mean_mono
        intro x
        have h := Real.log_le_sub_one_of_pos (div_pos (hf x) hm)
        rw [Real.log_div (hf x).ne' hm.ne'] at h
        simpa only [Function.comp_apply, sub_le_iff_le_add, add_comm _ (Real.log m)] using h
      _ = _ := by
        have expand (x : α) : C.mass x * (Real.log m + (f x / m - 1)) =
            C.mass x * Real.log m + C.mass x * f x / m - C.mass x := by ring
        simp only [mean, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, C.mass_sum, one_mul]
        change Real.log m + m / m - 1 = Real.log m
        rw [div_self hm.ne', add_sub_cancel_right]
  have kernel (x y : α) : C.redraw.kernel x y = C.mass y := by
    change C.mass x * C.mass y / C.mass x = C.mass y
    exact mul_div_cancel_left₀ _ (C.mass_pos x).ne'
  simp only [entropyProduction, C.redraw.dirichlet_eq_sum, kernel, Function.comp_apply, densityEntropy]
  calc
    _ ≤ C.mean (fun x => f x * Real.log (f x)) - m * C.mean (Real.log ∘ f) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left log_le hm.le) _
    _ = _ := by
      have expand (x : α) : C.mass x * (f x - m) * Real.log (f x) =
          C.mass x * (f x * Real.log (f x)) - m * (C.mass x * Real.log (f x)) := by ring
      change _ = ∑ x, C.mass x * (f x - m) * Real.log (f x)
      simp only [expand, mean, Function.comp_apply, Finset.sum_sub_distrib, Finset.mul_sum]

/-- An independent-redraw flow minorization gives a modified log-Sobolev
constant at least half the minorization coefficient, uniformly in the
smallest stationary mass. -/
theorem le_modifiedLogSobolevConst_of_flow_lower_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (flow : ∀ x y, x ≠ y → δ * C.mass x * C.mass y ≤ C.flow x y) :
    ((δ / 2 : ℝ) : EReal) ≤ C.modifiedLogSobolevConst := by
  apply (C.le_modifiedLogSobolevConst_iff (div_nonneg hδ (by norm_num))).mpr
  intro f hf
  have comparison := C.redraw.entropyProduction_compare_of_flow C δ
    (fun x y h => by simpa only [redraw, ofKernel, mul_assoc] using flow x y h) f hf
  have bound := (mul_le_mul_of_nonneg_left (C.redraw_entropyProduction_ge f hf) hδ).trans comparison
  linarith only [bound]

end Hstar.ReversibleChain
