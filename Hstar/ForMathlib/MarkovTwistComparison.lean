module

public import Hstar.ForMathlib.MarkovMLSI
public import Hstar.ForMathlib.MarkovTwist
import Hstar.ForMathlib.MarkovComparison
import Mathlib.Algebra.BigOperators.Field

/-!
# Stability of a finite twist under uniform value error

A multiplicative band on a relative potential gives a squared band on
unnormalized flows. The common normalization cancels in the three mixing
constants. The same-support committor comparison uses the exact holding
convention at the target before applying the relative twist.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

theorem twist_twist (h r : α → ℝ) (hp : ∀ x, 0 < h x) (rp : ∀ x, 0 < r x) :
    (C.twist h hp).twist r rp = C.twist (h * r) (fun x => mul_pos (hp x) (rp x)) := by
  have normalizer : (C.twist h hp).twistNormalizer r =
      C.twistNormalizer (h * r) / C.twistNormalizer h := by
    change (∑ x, ∑ y, (C.twist h hp).flow x y * (r x * r y)) =
      (∑ x, ∑ y, C.flow x y * ((h x * r x) * (h y * r y))) / C.twistNormalizer h
    simp only [twist_flow, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  let D := (C.twist h hp).twist r rp
  let E := C.twist (h * r) (fun x => mul_pos (hp x) (rp x))
  have flow (x y : α) : D.flow x y = E.flow x y := by
    dsimp only [D, E]
    rw [twist_flow, normalizer, twist_flow, twist_flow, div_mul_eq_mul_div,
      div_div_div_cancel_right₀ (C.twistNormalizer_pos h hp).ne']
    simp only [Pi.mul_apply]
    ring
  exact ReversibleChain.ext (funext fun x => by rw [← D.flow_sum, ← E.flow_sum]; simp_rw [flow])
    (funext fun x => funext (flow x))

theorem twistAverage_ge (h : α → ℝ) {m : ℝ} (lower : ∀ x, m ≤ h x) (x : α) :
    m ≤ C.twistAverage h x := by
  calc
    m = ∑ y, C.kernel x y * m := by rw [← Finset.sum_mul, C.kernel_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (lower y) (C.kernel_nonneg x y)

theorem twistAverage_le (h : α → ℝ) {M : ℝ} (upper : ∀ x, h x ≤ M) (x : α) :
    C.twistAverage h x ≤ M := by
  calc
    _ ≤ ∑ y, C.kernel x y * M :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (upper y) (C.kernel_nonneg x y)
    _ = M := by rw [← Finset.sum_mul, C.kernel_sum, one_mul]

/-- One queried row costs at most the ratio of the upper and lower bands. -/
theorem twist_kernel_band (h : α → ℝ) (hp : ∀ x, 0 < h x) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x) (upper : ∀ x, h x ≤ M)
    (x y : α) :
    (m / M) * C.kernel x y ≤ (C.twist h hp).kernel x y ∧
      (C.twist h hp).kernel x y ≤ (M / m) * C.kernel x y := by
  rw [C.twist_kernel, mul_div_assoc, mul_comm (m / M), mul_comm (M / m)]
  exact ⟨mul_le_mul_of_nonneg_left
      (div_le_div₀ (hp y).le (lower y) (C.twistAverage_pos h hp x) (C.twistAverage_le h upper x))
      (C.kernel_nonneg x y),
    mul_le_mul_of_nonneg_left
      (div_le_div₀ hM.le (upper y) hm (C.twistAverage_ge h lower x)) (C.kernel_nonneg x y)⟩

private theorem twist_flow_ge (h : α → ℝ) (hp : ∀ x, 0 < h x) {m : ℝ}
    (hm : 0 ≤ m) (lower : ∀ x, m ≤ h x) (x y : α) :
    (m ^ 2 / C.twistNormalizer h) * C.flow x y ≤ (C.twist h hp).flow x y := by
  rw [C.twist_flow, div_mul_eq_mul_div, mul_comm (m ^ 2), pow_two]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (lower x) (lower y) hm (hp x).le) (C.flow_nonneg x y))
    (C.twistNormalizer_pos h hp).le

private theorem twist_mass_le (h : α → ℝ) (hp : ∀ x, 0 < h x) {M : ℝ}
    (upper : ∀ x, h x ≤ M) (x : α) :
    (C.twist h hp).mass x ≤ (M ^ 2 / C.twistNormalizer h) * C.mass x := by
  rw [C.twist_mass, div_mul_eq_mul_div, mul_comm (M ^ 2), pow_two, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (upper x) (C.twistAverage_le h upper x)
      (C.twistAverage_pos h hp x).le ((hp x).le.trans (upper x))) (C.mass_pos x).le)
    (C.twistNormalizer_pos h hp).le

private theorem twist_ratioInf_le {F : (α → ℝ) → Prop} (h : α → ℝ) (hp : ∀ x, 0 < h x)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (A B E G : (α → ℝ) → ℝ)
    (denom : ∀ f, F f → B f ≤ (M ^ 2 / C.twistNormalizer h) * A f)
    (energy : ∀ f, F f → (m ^ 2 / C.twistNormalizer h) * E f ≤ G f)
    (nn : ∀ f, F f → 0 ≤ E f) :
    ((m / M) ^ 2 : ℝ) * (⨅ f : {f // F f ∧ 0 < A f}, ((E f / A f : ℝ) : EReal)) ≤
      ⨅ f : {f // F f ∧ 0 < B f}, ((G f / B f : ℝ) : EReal) := by
  have hz := C.twistNormalizer_pos h hp
  refine le_iInf fun f => ?_
  have hA := pos_of_mul_pos_right (f.property.2.trans_le (denom f f.property.1))
    (div_nonneg (sq_nonneg M) hz.le)
  let ratio (g : {g // F g ∧ 0 < A g}) : EReal := ((E g / A g : ℝ) : EReal)
  refine (mul_le_mul_of_nonneg_left (iInf_le ratio ⟨f, f.property.1, hA⟩)
    (EReal.coe_nonneg.mpr (sq_nonneg (m / M)))).trans ?_
  simp only [ratio, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  calc
    _ = ((m ^ 2 / C.twistNormalizer h) * E f) / ((M ^ 2 / C.twistNormalizer h) * A f) := by
      field_simp [hz.ne', hA.ne', hM.ne']
    _ ≤ ((m ^ 2 / C.twistNormalizer h) * E f) / B f :=
      div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (sq_nonneg m) hz.le) (nn f f.property.1))
        f.property.2 (denom f f.property.1)
    _ ≤ _ := div_le_div_of_nonneg_right (energy f f.property.1) f.property.2.le

private theorem twist_quadratic_ratioInf_le (h : α → ℝ) (hp : ∀ x, 0 < h x)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x)
    (A B : (α → ℝ) → ℝ)
    (denom : ∀ f, B f ≤ (M ^ 2 / C.twistNormalizer h) * A f) :
    (((m / M) ^ 2 : ℝ) : EReal) *
      (⨅ f : {f // 0 < A f}, ((C.dirichlet f f / A f : ℝ) : EReal)) ≤
      ⨅ f : {f // 0 < B f}, (((C.twist h hp).dirichlet f f / B f : ℝ) : EReal) := by
  let D := C.twist h hp
  have bound := C.twist_ratioInf_le (F := fun _ => True) h hp hm hM A B
    (fun f => C.dirichlet f f) (fun f => D.dirichlet f f) (fun f _ => denom f)
    (fun f _ => C.dirichlet_compare_of_flow D _ (fun x y _ => C.twist_flow_ge h hp hm.le lower x y) f)
    (fun f _ => C.dirichlet_nonneg f)
  have identity (P : ReversibleChain α) (V : (α → ℝ) → ℝ) :
      (⨅ f : {f // True ∧ 0 < V f}, ((P.dirichlet f f / V f : ℝ) : EReal)) =
        ⨅ f : {f // 0 < V f}, ((P.dirichlet f f / V f : ℝ) : EReal) := by
    exact Equiv.iInf_congr ⟨fun f => ⟨f, f.property.2⟩, fun f => ⟨f, trivial, f.property⟩,
      fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
  rwa [identity C A, identity D B] at bound

theorem spectralGap_twist (h : α → ℝ) (hp : ∀ x, 0 < h x) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x) (upper : ∀ x, h x ≤ M) :
    (((m / M) ^ 2 : ℝ) : EReal) * C.spectralGap ≤ (C.twist h hp).spectralGap :=
  C.twist_quadratic_ratioInf_le h hp hm hM lower _ _
    (C.variance_le_of_mass_le _ (C.twist_mass_le h hp upper))

theorem logSobolevConst_twist (h : α → ℝ) (hp : ∀ x, 0 < h x) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x) (upper : ∀ x, h x ≤ M) :
    (((m / M) ^ 2 : ℝ) : EReal) * C.logSobolevConst ≤ (C.twist h hp).logSobolevConst :=
  C.twist_quadratic_ratioInf_le h hp hm hM lower _ _
    (C.entropy_le_of_mass_le _ (C.twist_mass_le h hp upper))

theorem modifiedLogSobolevConst_twist (h : α → ℝ) (hp : ∀ x, 0 < h x) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x) (upper : ∀ x, h x ≤ M) :
    (((m / M) ^ 2 : ℝ) : EReal) * C.modifiedLogSobolevConst ≤ (C.twist h hp).modifiedLogSobolevConst := by
  let D := C.twist h hp
  have bound := C.twist_ratioInf_le (F := fun f => ∀ x, 0 < f x) h hp hm hM
    (fun f => 2 * C.densityEntropy f) (fun f => 2 * D.densityEntropy f)
    C.entropyProduction D.entropyProduction
    (fun f hf => by
      have bound := C.densityEntropy_le_of_mass_le D (C.twist_mass_le h hp upper) f (fun x => (hf x).le)
      linarith only [bound])
    (fun f hf => C.entropyProduction_compare_of_flow D _
      (fun x y _ => C.twist_flow_ge h hp hm.le lower x y) f hf)
    C.entropyProduction_nonneg
  have identity (P : ReversibleChain α) :
      (⨅ f : {f : α → ℝ // (∀ x, 0 < f x) ∧ 0 < 2 * P.densityEntropy f},
        ((P.entropyProduction f / (2 * P.densityEntropy f) : ℝ) : EReal)) =
      P.modifiedLogSobolevConst := by
    unfold modifiedLogSobolevConst
    have pos (f : α → ℝ) := mul_pos_iff_of_pos_left (b := P.densityEntropy f) (by norm_num : (0 : ℝ) < 2)
    exact Equiv.iInf_congr ⟨fun f => ⟨f, f.property.1, (pos f).mp f.property.2⟩,
      fun f => ⟨f, f.property.1, (pos f).mpr f.property.2⟩, fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
  rwa [identity C, identity D] at bound

theorem capacity_twist (h : α → ℝ) (hp : ∀ x, 0 < h x) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (lower : ∀ x, m ≤ h x) (upper : ∀ x, h x ≤ M)
    {A B : Set α} (disjoint : Disjoint A B) :
    (m / M) ^ 2 * C.capacity A B ≤ (C.twist h hp).capacity A B := by
  have normalizer : C.twistNormalizer h ≤ M ^ 2 := by
    unfold twistNormalizer
    simp_rw [C.twist_row]
    calc
      _ ≤ ∑ x, C.mass x * M ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (upper x) (C.twistAverage_le h upper x)
          (C.twistAverage_pos h hp x).le hM.le) (C.mass_pos x).le
      _ = M ^ 2 := by rw [← Finset.sum_mul, C.mass_sum, one_mul]
  let D := C.twist h hp
  obtain ⟨v, hv, _⟩ := D.exists_equilibrium disjoint
  rw [D.capacity_eq_of_equilibrium hv]
  refine (mul_le_mul_of_nonneg_left (C.capacity_le hv.1) (sq_nonneg (m / M))).trans ?_
  apply C.dirichlet_compare_of_flow
  intro x y _
  refine (mul_le_mul_of_nonneg_right ?_ (C.flow_nonneg x y)).trans (C.twist_flow_ge h hp hm.le lower x y)
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg m) (C.twistNormalizer_pos h hp) normalizer

private theorem twist_congr {h g : α → ℝ} (eq : h = g)
    (hp : ∀ x, 0 < h x) (gp : ∀ x, 0 < g x) :
    C.twist h hp = C.twist g gp := by
  subst g
  rfl

private theorem twist_one : C.twist (fun _ => 1) (fun _ => zero_lt_one) = C := by
  have avg (x : α) : C.twistAverage (fun _ => 1) x = 1 := by
    simp only [twistAverage, mul_one, C.kernel_sum]
  have normalizer : C.twistNormalizer (fun _ => 1) = 1 := by
    simp only [twistNormalizer, mul_one, C.flow_sum, C.mass_sum]
  exact ReversibleChain.ext (funext fun x => by rw [C.twist_mass, avg, normalizer, mul_one, mul_one, div_one])
    (funext fun x => funext fun y => by rw [C.twist_flow, mul_one, mul_one, normalizer, div_one])

private theorem twist_inv (r : α → ℝ) (rp : ∀ x, 0 < r x) :
    (C.twist r rp).twist (fun x => (r x)⁻¹) (fun x => inv_pos.mpr (rp x)) = C := by
  rw [C.twist_twist]
  refine (C.twist_congr (g := fun _ => 1) ?_ _ (fun _ => zero_lt_one)).trans C.twist_one
  exact funext fun x => mul_inv_cancel₀ (rp x).ne'

/-- Two-sided stability for all three mixing constants and the capacity
between any fixed disjoint sets. Each direction loses at most
`exp (-4 * ε)` under relative log-value error at most `ε`. This also
applies to a relative twist of the exact supported committor chain. -/
theorem twist_log_band (r : α → ℝ) (rp : ∀ x, 0 < r x) {ε : ℝ}
    (lower : ∀ x, Real.exp (-ε) ≤ r x) (upper : ∀ x, r x ≤ Real.exp ε) :
    let D := C.twist r rp
    let a := Real.exp (-4 * ε)
    ((a : EReal) * C.spectralGap ≤ D.spectralGap ∧ (a : EReal) * D.spectralGap ≤ C.spectralGap) ∧
    ((a : EReal) * C.logSobolevConst ≤ D.logSobolevConst ∧
      (a : EReal) * D.logSobolevConst ≤ C.logSobolevConst) ∧
    ((a : EReal) * C.modifiedLogSobolevConst ≤ D.modifiedLogSobolevConst ∧
      (a : EReal) * D.modifiedLogSobolevConst ≤ C.modifiedLogSobolevConst) ∧
    ∀ A B, Disjoint A B → a * C.capacity A B ≤ D.capacity A B ∧ a * D.capacity A B ≤ C.capacity A B := by
  let D := C.twist r rp
  let ri (x : α) := (r x)⁻¹
  have rip (x : α) : 0 < ri x := inv_pos.mpr (rp x)
  have riLower (x : α) : Real.exp (-ε) ≤ ri x := by
    rw [Real.exp_neg]
    exact inv_anti₀ (rp x) (upper x)
  have riUpper (x : α) : ri x ≤ Real.exp ε := by
    have bound := inv_anti₀ (Real.exp_pos (-ε)) (lower x)
    simpa only [ri, ← Real.exp_neg, neg_neg] using bound
  have swap : D.twist ri rip = C := C.twist_inv r rp
  have factor : (Real.exp (-ε) / Real.exp ε) ^ 2 = Real.exp (-4 * ε) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have lo := Real.exp_pos (-ε)
  have hi := Real.exp_pos ε
  simp only [← factor]
  refine ⟨⟨C.spectralGap_twist r rp lo hi lower upper, ?_⟩,
    ⟨C.logSobolevConst_twist r rp lo hi lower upper, ?_⟩,
    ⟨C.modifiedLogSobolevConst_twist r rp lo hi lower upper, ?_⟩, ?_⟩
  · simpa only [swap] using D.spectralGap_twist ri rip lo hi riLower riUpper
  · simpa only [swap] using D.logSobolevConst_twist ri rip lo hi riLower riUpper
  · simpa only [swap] using D.modifiedLogSobolevConst_twist ri rip lo hi riLower riUpper
  · intro A B hAB
    refine ⟨C.capacity_twist r rp lo hi lower upper hAB, ?_⟩
    simpa only [swap] using D.capacity_twist ri rip lo hi riLower riUpper hAB

/-- A relative twist of the supported committor chain gives the normalized
approximate Doob row before hitting the target. The target holding rule is
inherited from the reference chain. -/
theorem committorDoob_twist_kernel (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hs : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (r : {x // 0 < h x} → ℝ) (rp : ∀ x, 0 < r x)
    (x y : {x // 0 < h x}) (hx : (x : α) ∉ A) :
    ((C.committorDoob A B h hs eq unit).twist r rp).kernel x y =
      C.kernel x y * (h y * r y) / (∑ z : {x // 0 < h x}, C.kernel x z * (h z * r z)) := by
  let D := C.committorDoob A B h hs eq unit
  have point (z : {x // 0 < h x}) :
      D.kernel x z * r z = (C.kernel x z * (h z * r z)) / h x := by
    rw [C.committorDoob_kernel A B h hs eq unit x z hx]
    ring
  rw [D.twist_kernel, twistAverage, point]
  simp_rw [point, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ x.property.ne' _ _

end Hstar.ReversibleChain
