module

public import Hstar.ForMathlib.MarkovConstants
import Hstar.ForMathlib.MarkovHitting
import Mathlib.Algebra.Order.Chebyshev

/-!
# Comparison of finite reversible chains

With a common stationary law, comparing Dirichlet energies compares both
variational constants. A comparison can be certified by bounding edge flows
or by routing their squared differences through other edges.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C D : ReversibleChain α)

theorem variance_eq_of_mass_eq (mass : C.mass = D.mass) (f : α → ℝ) :
    C.variance f = D.variance f := by simp only [variance, mean, mass]

theorem entropy_eq_of_mass_eq (mass : C.mass = D.mass) (f : α → ℝ) :
    C.entropy f = D.entropy f := by simp only [entropy, mean, mass]

theorem le_spectralGap_iff {a : ℝ} (ha : 0 ≤ a) :
    (a : EReal) ≤ C.spectralGap ↔ ∀ f, a * C.variance f ≤ C.dirichlet f f := by
  constructor
  · intro h f
    by_cases hv : 0 < C.variance f
    · let ratio (g : {g : α → ℝ // 0 < C.variance g}) : EReal :=
        ↑(C.dirichlet g.val g.val / C.variance g.val)
      have edge : C.spectralGap ≤ ratio ⟨f, hv⟩ := iInf_le ratio ⟨f, hv⟩
      exact (le_div_iff₀ hv).mp (EReal.coe_le_coe_iff.mp (h.trans edge))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hv)).trans (C.dirichlet_nonneg f)
  · intro h
    refine le_iInf fun f => ?_
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ f.property).mpr (h f.val))

theorem le_logSobolevConst_iff {a : ℝ} (ha : 0 ≤ a) :
    (a : EReal) ≤ C.logSobolevConst ↔ ∀ f, a * C.entropy f ≤ C.dirichlet f f := by
  constructor
  · intro h f
    by_cases he : 0 < C.entropy f
    · let ratio (g : {g : α → ℝ // 0 < C.entropy g}) : EReal :=
        ↑(C.dirichlet g.val g.val / C.entropy g.val)
      have edge : C.logSobolevConst ≤ ratio ⟨f, he⟩ := iInf_le ratio ⟨f, he⟩
      exact (le_div_iff₀ he).mp (EReal.coe_le_coe_iff.mp (h.trans edge))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt he)).trans (C.dirichlet_nonneg f)
  · intro h
    refine le_iInf fun f => ?_
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ f.property).mpr (h f.val))

private theorem scale_iInf_le {ι : Type*} (f g : ι → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ i, γ * f i ≤ g i) : (γ : EReal) * (⨅ i, (f i : EReal)) ≤ ⨅ i, (g i : EReal) := by
  apply le_iInf
  intro i
  calc
    _ ≤ (γ : EReal) * (f i : EReal) :=
      mul_le_mul_of_nonneg_left (iInf_le (fun j => (f j : EReal)) i) (EReal.coe_nonneg.mpr hγ)
    _ ≤ _ := by rw [← EReal.coe_mul]; exact EReal.coe_le_coe_iff.mpr (h i)

/-- Energy comparison at a common stationary law gives a spectral-gap comparison. -/
theorem spectralGap_compare (mass : C.mass = D.mass) {γ : ℝ} (hγ : 0 ≤ γ)
    (energy : ∀ f, γ * C.dirichlet f f ≤ D.dirichlet f f) :
    (γ : EReal) * C.spectralGap ≤ D.spectralGap := by
  let ratio (E : ReversibleChain α) (f : {f : α → ℝ // 0 < C.variance f}) : ℝ :=
    E.dirichlet f.val f.val / C.variance f.val
  have variance : D.variance = C.variance := funext (C.variance_eq_of_mass_eq D mass) |>.symm
  unfold spectralGap
  rw [variance]
  change (γ : EReal) * (⨅ f, (ratio C f : EReal)) ≤ ⨅ f, (ratio D f : EReal)
  apply scale_iInf_le _ _ hγ
  intro f
  dsimp [ratio]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (energy f.val) f.property.le

/-- Energy comparison at a common stationary law gives a log-Sobolev comparison. -/
theorem logSobolevConst_compare (mass : C.mass = D.mass) {γ : ℝ} (hγ : 0 ≤ γ)
    (energy : ∀ f, γ * C.dirichlet f f ≤ D.dirichlet f f) :
    (γ : EReal) * C.logSobolevConst ≤ D.logSobolevConst := by
  let ratio (E : ReversibleChain α) (f : {f : α → ℝ // 0 < C.entropy f}) : ℝ :=
    E.dirichlet f.val f.val / C.entropy f.val
  have entropy_eq : D.entropy = C.entropy := funext (C.entropy_eq_of_mass_eq D mass) |>.symm
  unfold logSobolevConst
  rw [entropy_eq]
  change (γ : EReal) * (⨅ f, (ratio C f : EReal)) ≤ ⨅ f, (ratio D f : EReal)
  apply scale_iInf_le _ _ hγ
  intro f
  dsimp [ratio]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (energy f.val) f.property.le

theorem dirichlet_compare_of_flow (γ : ℝ)
    (flow : ∀ x y, x ≠ y → γ * C.flow x y ≤ D.flow x y) (f : α → ℝ) :
    γ * C.dirichlet f f ≤ D.dirichlet f f := by
  rw [dirichlet, dirichlet, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : x = y
  · simp [h]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (flow x y h) (mul_self_nonneg _)

/-- Route each squared difference through other ordered pairs. The load of
each ordered pair, weighted by the original flow, must fit its new flow. -/
theorem dirichlet_compare_of_routing (γ : ℝ) (hγ : 0 ≤ γ)
    (route : α → α → α → α → ℝ)
    (distance : ∀ (f : α → ℝ) x y, (f x - f y) ^ 2 ≤
      ∑ u, ∑ v, route x y u v * (f u - f v) ^ 2)
    (load : ∀ u v, γ * (∑ x, ∑ y, C.flow x y * route x y u v) ≤ D.flow u v)
    (f : α → ℝ) : γ * C.dirichlet f f ≤ D.dirichlet f f := by
  let d (x y : α) := (f x - f y) ^ 2
  simp only [dirichlet, ← sq, ← mul_div_assoc]
  change γ * (∑ x, ∑ y, C.flow x y * d x y) / 2 ≤ (∑ u, ∑ v, D.flow u v * d u v) / 2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ γ * ∑ x, ∑ y, C.flow x y * ∑ u, ∑ v, route x y u v * d u v :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (distance f x y) (C.flow_nonneg x y)) hγ
    _ = ∑ u, ∑ v, (γ * ∑ x, ∑ y, C.flow x y * route x y u v) * d u v := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      let term (e w : α × α) := γ * (C.flow e.1 e.2 * (route e.1 e.2 w.1 w.2 * d w.1 w.2))
      calc
        _ = ∑ e, ∑ w, term e w := by simp only [Fintype.sum_prod_type, term]
        _ = ∑ w, ∑ e, term e w := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type, term]
    _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (load u v) (sq_nonneg _)

omit [Fintype α] in
/-- One copy of the path length for each traversal of the ordered edge. -/
noncomputable def pathCharge (n : ℕ) (path : ℕ → α) (u v : α) : ℝ := by
  classical
  exact ∑ i ∈ Finset.range n, if (path i, path (i + 1)) = (u, v) then n else 0

/-- Canonical path comparison, including repeated traversals. The weighted
load bound requires a suitable new flow on every edge used by the routes. -/
theorem dirichlet_compare_of_paths (γ : ℝ) (hγ : 0 ≤ γ)
    (length : α → α → ℕ) (path : α → α → ℕ → α)
    (start : ∀ x y, path x y 0 = x) (finish : ∀ x y, path x y (length x y) = y)
    (load : ∀ u v, γ * (∑ x, ∑ y, C.flow x y * pathCharge (length x y) (path x y) u v) ≤
      D.flow u v) (f : α → ℝ) : γ * C.dirichlet f f ≤ D.dirichlet f f := by
  apply C.dirichlet_compare_of_routing D γ hγ
    (fun x y => pathCharge (length x y) (path x y)) _ load f
  intro g x y
  classical
  let n := length x y
  let p := path x y
  have telescope : (∑ i ∈ Finset.range n, (g (p i) - g (p (i + 1)))) = g x - g y := by
    rw [Finset.sum_range_sub']
    exact congrArg₂ (· - ·) (congrArg g (start x y)) (congrArg g (finish x y))
  calc
    _ ≤ (n : ℝ) * ∑ i ∈ Finset.range n, (g (p i) - g (p (i + 1))) ^ 2 := by
      have bound := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => g (p i) - g (p (i + 1)))
      simpa only [Finset.card_range, telescope] using bound
    _ = ∑ i ∈ Finset.range n, ∑ e : α × α,
        if (p i, p (i + 1)) = e then (n : ℝ) * (g e.1 - g e.2) ^ 2 else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type, pathCharge, Finset.sum_mul, ite_mul, zero_mul, n, p]

end Hstar.ReversibleChain
