module

public import Hstar.ForMathlib.MarkovDecomposition
import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovSearch
import Mathlib.Algebra.BigOperators.Field

/-!
# Reversible conditional extraction

Refreshing a representative from the stationary conditional law within its
class is reversible. Mixing this update with a reversible local walk gives a
uniform restriction gap, while holding class-crossing rates at the scale of
the local part of the mixture.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β]
variable (C : ReversibleChain α) (q : α → β) (hq : Function.Surjective q)

/-- Refresh the representative from its conditional stationary law. -/
noncomputable def refreshKernel (x y : α) : ℝ :=
  open scoped Classical in
  if q x = q y then C.mass y / (C.quotient q hq).mass (q x) else 0

theorem refreshKernel_nonneg (x y : α) : 0 ≤ C.refreshKernel q hq x y := by
  classical
  unfold refreshKernel
  split
  · exact div_nonneg (C.mass_pos y).le ((C.quotient q hq).mass_pos _).le
  · exact le_rfl

theorem refreshKernel_sum (x : α) : ∑ y, C.refreshKernel q hq x y = 1 := by
  classical
  simp only [refreshKernel, fun y => eq_comm (a := q x) (b := q y), ← Finset.sum_filter,
    ← Finset.sum_div]
  change (C.quotient q hq).mass (q x) / (C.quotient q hq).mass (q x) = 1
  exact div_self ((C.quotient q hq).mass_pos _).ne'

theorem refreshKernel_balance (x y : α) :
    C.mass x * C.refreshKernel q hq x y = C.mass y * C.refreshKernel q hq y x := by
  classical
  by_cases h : q x = q y
  · simp only [refreshKernel, h, ite_true, mul_div, mul_comm]
  · simp [refreshKernel, h, Ne.symm h]

/-- Choose a conditional refresh with probability r and a local step with
probability one minus r. The stationary law is the original raw law. -/
noncomputable def withRefresh (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) : ReversibleChain α :=
  ofKernel C.mass (fun x y => (1 - r) * C.kernel x y + r * C.refreshKernel q hq x y)
    C.mass_pos C.mass_sum
    (fun x y => add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (C.kernel_nonneg x y))
      (mul_nonneg hr (C.refreshKernel_nonneg q hq x y)))
    (fun x => by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, C.kernel_sum, C.refreshKernel_sum q hq, mul_one]
      ring)
    (fun x y => by
      simp only [mul_add, mul_left_comm (C.mass x), mul_left_comm (C.mass y),
        C.detailedBalance x y, C.refreshKernel_balance q hq])

theorem withRefresh_mass (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (C.withRefresh q hq r hr hr₁).mass = C.mass := rfl

theorem withRefresh_flow (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x y : α) :
    (C.withRefresh q hq r hr hr₁).flow x y =
      (1 - r) * C.flow x y + r * (C.mass x * C.refreshKernel q hq x y) := by
  change C.mass x * ((1 - r) * C.kernel x y + r * C.refreshKernel q hq x y) = _
  rw [← C.mass_mul_kernel x y]
  ring

theorem withRefresh_kernel (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x y : α) :
    (C.withRefresh q hq r hr hr₁).kernel x y =
      (1 - r) * C.kernel x y + r * C.refreshKernel q hq x y := by
  change C.mass x * _ / C.mass x = _
  exact mul_div_cancel_left₀ _ (C.mass_pos x).ne'

theorem withRefresh_flow_ge (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x y : α) :
    (1 - r) * C.flow x y ≤ (C.withRefresh q hq r hr hr₁).flow x y := by
  rw [C.withRefresh_flow]
  exact le_add_of_nonneg_right (mul_nonneg hr (mul_nonneg (C.mass_pos x).le
    (C.refreshKernel_nonneg q hq x y)))

theorem withRefresh_flow_of_class_ne (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) {x y : α}
    (h : q x ≠ q y) :
    (C.withRefresh q hq r hr hr₁).flow x y = (1 - r) * C.flow x y := by
  rw [C.withRefresh_flow]
  simp [refreshKernel, h]

/-- Conditional extraction gives a restriction gap at least the refresh
probability, uniformly in the masses of individual representatives. -/
theorem le_fiberGap_withRefresh (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (r : EReal) ≤ (C.withRefresh q hq r hr hr₁).fiberGap q hq := by
  classical
  let D := C.withRefresh q hq r hr hr₁
  apply le_iInf
  intro b
  let := fiberFintype q b
  have qMass : (D.quotient q hq).mass = (C.quotient q hq).mass := rfl
  have fMass (x : {x // q x = b}) :
      (D.fiberChain q hq b).mass x = C.mass x / (C.quotient q hq).mass b := by
    apply (eq_div_iff ((C.quotient q hq).mass_pos b).ne').mpr
    rw [mul_comm, ← qMass, D.quotient_mass_mul_fiberChain_mass]
    rfl
  apply (D.fiberChain q hq b).le_spectralGap_of_flow_lower_bound r
  intro x y hne
  have base := D.quotient_mass_mul_fiberChain_flow_ne q hq b hne
  rw [qMass, C.withRefresh_flow] at base
  have hx : q x = q y := x.property.trans y.property.symm
  rw [refreshKernel, ite_eq_left hx, x.property] at base
  have equal : (C.quotient q hq).mass b *
    (r * (D.fiberChain q hq b).mass x * (D.fiberChain q hq b).mass y) =
    r * (C.mass x * (C.mass y / (C.quotient q hq).mass b)) := by
    rw [fMass, fMass]
    field_simp
  apply (mul_le_mul_iff_right₀ ((C.quotient q hq).mass_pos b)).mp
  rw [equal, base]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr₁) (C.flow_nonneg x y))

theorem withRefresh_quotient_flow_ne (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {b c : β} (h : b ≠ c) :
    ((C.withRefresh q hq r hr hr₁).quotient q hq).flow b c =
      (1 - r) * (C.quotient q hq).flow b c := by
  classical
  change (∑ x ∈ Finset.univ.filter (fun x => q x = b),
    ∑ y ∈ Finset.univ.filter (fun y => q y = c), (C.withRefresh q hq r hr hr₁).flow x y) = _
  simp only [quotient, sumFiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  exact C.withRefresh_flow_of_class_ne q hq r hr hr₁ (by
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; exact h)

/-- The Jerrum–Son–Tetali–Vigoda bound after conditional extraction.
The input projection bound is for the original local walk. -/
theorem withRefresh_spectralGap_ge {projection r : ℝ} (hp : 0 < projection) (hr : 0 < r)
    (hr₁ : r < 1) (projection_le : (projection : EReal) ≤ (C.quotient q hq).spectralGap) :
    ((min ((1 - r) * projection / 3)
      (((1 - r) * projection) * r / (3 + (1 - r) * projection)) : ℝ) : EReal) ≤
        (C.withRefresh q hq r hr.le hr₁.le).spectralGap := by
  let D := C.withRefresh q hq r hr.le hr₁.le
  have h := sub_pos.mpr hr₁
  have lower : (((1 - r) * projection : ℝ) : EReal) ≤ (D.quotient q hq).spectralGap := by
    calc
      _ ≤ ((1 - r : ℝ) : EReal) * (C.quotient q hq).spectralGap := by
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left projection_le (EReal.coe_nonneg.mpr h.le)
      _ ≤ _ := (C.quotient q hq).spectralGap_compare (D := D.quotient q hq) rfl h.le
        ((C.quotient q hq).dirichlet_compare_of_flow _ (1 - r) fun x y hxy =>
          (C.withRefresh_quotient_flow_ne q hq r hr.le hr₁.le hxy).ge)
  simpa only [mul_one] using D.spectralGap_ge_decomposition q hq (mul_pos h hp) hr
    (by norm_num : (0 : ℝ) ≤ 1) lower (C.le_fiberGap_withRefresh q hq r hr.le hr₁.le)
    (D.exitProbability_le_one q)

end Hstar.ReversibleChain

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α]

/-- Stationarity limits the rate of direct transitions to one canonical
representative. Its mass must fund the incoming transitions. -/
theorem center_rate_mul_compl_mass_le (C : ReversibleChain α) (center : α) {r : ℝ}
    (entry : ∀ x, x ≠ center → r ≤ C.kernel x center) :
    r * (1 - C.mass center) ≤ C.mass center := by
  classical
  have offMass : (∑ x ∈ Finset.univ.erase center, C.mass x) = 1 - C.mass center := by
    have split := Finset.sum_erase_add (s := Finset.univ) C.mass (Finset.mem_univ center)
    rw [C.mass_sum] at split
    linarith
  rw [← offMass, Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ Finset.univ.erase center, C.mass x * C.kernel x center :=
      Finset.sum_le_sum fun x hx => by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left (entry x (Finset.mem_erase.mp hx).1) (C.mass_pos x).le
    _ ≤ ∑ x, C.mass x * C.kernel x center :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        mul_nonneg (C.mass_pos x).le (C.kernel_nonneg x center)
    _ = _ := C.stationary center

end Hstar.ReversibleChain

namespace Hstar

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- A deterministic reversible map with a positive stationary law is an
involution. In particular, idempotent compression can be reversible only
when it fixes every state. -/
theorem deterministic_id_eq_of_balance (p : α → ℝ) (pos : ∀ x, 0 < p x) (compress : α → α)
    (idempotent : ∀ x, compress (compress x) = compress x)
    (balance : ∀ x y, p x * (open scoped Classical in if compress x = y then 1 else 0) =
      p y * (open scoped Classical in if compress y = x then 1 else 0)) :
    compress = id := by
  classical
  funext x
  by_contra h
  have e := balance x (compress x)
  have ne : compress (compress x) ≠ x := by simpa only [idempotent x, id_eq] using h
  simp [ne, (pos x).ne'] at e

/-- A deterministic projection with positive raw mass cannot preserve that
law if it drops a state. This obstruction only needs stationarity. -/
theorem deterministic_id_eq_of_stationary (p : α → ℝ) (pos : ∀ x, 0 < p x)
    (compress : α → α) (idempotent : ∀ x, compress (compress x) = compress x)
    (stationary : ∀ y, (open scoped Classical in ∑ x, if compress x = y then p x else 0) = p y) :
    compress = id := by
  classical
  funext y
  by_contra h
  have empty (x : α) : compress x ≠ y := by
    intro hx
    exact h (by change compress y = y; rw [← hx, idempotent x])
  exact (pos y).ne' (by simpa [empty] using (stationary y).symm)

end Hstar
