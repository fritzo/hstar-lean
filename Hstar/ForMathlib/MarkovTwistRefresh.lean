module

public import Hstar.ForMathlib.MarkovCompression
public import Hstar.ForMathlib.MarkovTwist
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity.Finset
import Hstar.ForMathlib.MarkovTwistBoundary

/-!
# Composing class twists with conditional refresh

Interleaving a positive class twist `T = C.twist (H ∘ q) _` with a
class-conditional refresh at rate `r` distinguishes two refresh laws:

1. **Twisted conditional refresh** (`T.withRefresh q hq r`), which redraws
   within each fiber from `T.mass y / (T.quotient q hq).mass (q x)`,
   proportional to `C.mass y * C.twistAverage (H ∘ q) y`. This chain is
   reversible with stationary law `T.mass`, inherits the exact JSTV spectral
   gap bound from the twisted quotient `(C.quotient q hq).twist H hp`, and
   recovers at least `r * (1 - r)` times the twisted quotient transition
   probability in two steps from *any* representative—mitigating the
   fixed-representative defect `exists_twist_representative_defect`.
2. **Base conditional refresh** (`(1 - r) * T.kernel + r * C.refreshKernel`),
   which redraws from the untwisted law `C.mass y / (C.quotient q hq).mass (q x)`.
   For `r > 0`, `T.mass` is stationary (and in detailed balance) for this
   chain if and only if `C.twistAverage (H ∘ q)` is constant on every fiber.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β]
variable (C : ReversibleChain α) (q : α → β) (hq : Function.Surjective q)

/-- Inside a fiber, the twisted conditional refresh probability is proportional
to `C.mass y * C.twistAverage (H ∘ q) y`, not merely `C.mass y`. -/
theorem twist_refreshKernel_eq_of_eq (H : β → ℝ) (hp : ∀ a, 0 < H a)
    {x y : α} (hxy : q x = q y) :
    (C.twist (H ∘ q) (fun z => hp (q z))).refreshKernel q hq x y =
      (C.mass y * C.twistAverage (H ∘ q) y) /
        ((C.quotient q hq).mass (q x) * (C.quotient q hq).twistAverage H (q x)) := by
  classical
  let T := C.twist (H ∘ q) (fun z => hp (q z))
  have hqt : T.quotient q hq = (C.quotient q hq).twist H hp := C.quotient_twist q hq H hp
  have hnorm : (C.quotient q hq).twistNormalizer H = C.twistNormalizer (H ∘ q) := by
    unfold twistNormalizer
    simp_rw [← C.quotient_twist_weight q hq H]
    calc
      _ = ∑ b, ∑ z, sumFiber q (fun w => C.flow z w * (H (q z) * H (q w))) b := by
        rw [Finset.sum_comm]; simp_rw [sum_sumFiber]
      _ = _ := by rw [Finset.sum_comm]; simp_rw [sum_sumFiber]; rfl
  change (if q x = q y then T.mass y / (T.quotient q hq).mass (q x) else 0) = _
  rw [ite_eq_left hxy, hqt, twist_mass, twist_mass, hnorm, Function.comp_apply, ← hxy]
  have hH : H (q x) ≠ 0 := (hp (q x)).ne'
  have hN : C.twistNormalizer (H ∘ q) ≠ 0 :=
    (C.twistNormalizer_pos (H ∘ q) (fun z => hp (q z))).ne'
  have hqm : (C.quotient q hq).mass (q x) ≠ 0 := ((C.quotient q hq).mass_pos _).ne'
  have hqa : (C.quotient q hq).twistAverage H (q x) ≠ 0 :=
    ((C.quotient q hq).twistAverage_pos H hp _).ne'
  field_simp [hH, hN, hqm, hqa]

/-- Off-diagonal quotient flows of the twisted chain with twisted refresh scale
the twisted quotient flows by `1 - r`. -/
theorem twist_withRefresh_quotient_flow_ne (H : β → ℝ) (hp : ∀ a, 0 < H a)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) {a b : β} (hab : a ≠ b) :
    (((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr hr₁).quotient q hq).flow a b =
      (1 - r) * ((C.quotient q hq).twist H hp).flow a b := by
  rw [(C.twist (H ∘ q) (fun z => hp (q z))).withRefresh_quotient_flow_ne q hq r hr hr₁ hab,
    C.quotient_twist q hq H hp]

/-- JSTV raw spectral-gap lower bound for the class-twisted chain interleaved
with twisted conditional refresh at rate `r`. The input projection gap is for
the twisted quotient `(C.quotient q hq).twist H hp`. -/
theorem twist_withRefresh_spectralGap_ge (H : β → ℝ) (hp : ∀ a, 0 < H a)
    {projection r : ℝ} (hproj : 0 < projection) (hr : 0 < r) (hr₁ : r < 1)
    (projection_le : (projection : EReal) ≤ ((C.quotient q hq).twist H hp).spectralGap) :
    ((min ((1 - r) * projection / 3)
      (((1 - r) * projection) * r / (3 + (1 - r) * projection)) : ℝ) : EReal) ≤
        ((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr.le hr₁.le).spectralGap := by
  apply (C.twist (H ∘ q) (fun z => hp (q z))).withRefresh_spectralGap_ge q hq hproj hr hr₁
  rwa [C.quotient_twist q hq H hp]

/-- Two-step class-exit recovery: from *any* raw representative `x`, the
twisted chain with twisted refresh reaches any class `b` in two steps with
probability at least `r * (1 - r)` times the twisted quotient transition
probability `((C.quotient q hq).twist H hp).kernel (q x) b`. -/
theorem twist_withRefresh_twoStep_class_ge (H : β → ℝ) (hp : ∀ a, 0 < H a)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x : α) (b : β) :
    r * (1 - r) * ((C.quotient q hq).twist H hp).kernel (q x) b ≤
      ∑ y, ((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr hr₁).kernel x y *
        sumFiber q (((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr hr₁).kernel y) b := by
  classical
  let T := C.twist (H ∘ q) (fun z => hp (q z))
  let D := T.withRefresh q hq r hr hr₁
  have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  have hterm_nonneg (y : α) : 0 ≤ D.kernel x y * sumFiber q (D.kernel y) b :=
    mul_nonneg (D.kernel_nonneg x y)
      (Finset.sum_nonneg fun z _ => D.kernel_nonneg y z)
  have hsub : sumFiber q (fun y => D.kernel x y * sumFiber q (D.kernel y) b) (q x) ≤
      ∑ y, D.kernel x y * sumFiber q (D.kernel y) b := by
    unfold sumFiber
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  refine le_trans ?_ hsub
  have hqt : T.quotient q hq = (C.quotient q hq).twist H hp := C.quotient_twist q hq H hp
  rw [← hqt]
  have hlow (y : α) (hy : q y = q x) :
      r * (1 - r) * (T.mass y / (T.quotient q hq).mass (q x) * sumFiber q (T.kernel y) b) ≤
        D.kernel x y * sumFiber q (D.kernel y) b := by
    have h1 : r * (T.mass y / (T.quotient q hq).mass (q x)) ≤ D.kernel x y := by
      dsimp only [D]
      rw [T.withRefresh_kernel q hq r hr hr₁]
      have href : T.refreshKernel q hq x y = T.mass y / (T.quotient q hq).mass (q x) := by
        unfold refreshKernel
        rw [ite_eq_left hy.symm]
      rw [href]
      exact le_add_of_nonneg_left (mul_nonneg hr' (T.kernel_nonneg x y))
    have h2 : (1 - r) * sumFiber q (T.kernel y) b ≤ sumFiber q (D.kernel y) b := by
      unfold sumFiber
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      dsimp only [D]
      rw [T.withRefresh_kernel q hq r hr hr₁]
      exact le_add_of_nonneg_right (mul_nonneg hr (T.refreshKernel_nonneg q hq y z))
    calc
      r * (1 - r) * (T.mass y / (T.quotient q hq).mass (q x) * sumFiber q (T.kernel y) b) =
          (r * (T.mass y / (T.quotient q hq).mass (q x))) *
            ((1 - r) * sumFiber q (T.kernel y) b) := by ring
      _ ≤ D.kernel x y * sumFiber q (D.kernel y) b :=
        mul_le_mul h1 h2
          (mul_nonneg hr' (Finset.sum_nonneg fun z _ => T.kernel_nonneg y z))
          (D.kernel_nonneg x y)
  have hsum_eq :
      sumFiber q (fun y => r * (1 - r) *
        (T.mass y / (T.quotient q hq).mass (q x) * sumFiber q (T.kernel y) b)) (q x) =
        r * (1 - r) * (T.quotient q hq).kernel (q x) b := by
    have hflow : sumFiber q (fun y => T.mass y * sumFiber q (T.kernel y) b) (q x) =
        (T.quotient q hq).flow (q x) b := by
      change sumFiber q (fun y => T.mass y * sumFiber q (T.kernel y) b) (q x) =
        sumFiber q (fun y => sumFiber q (T.flow y) b) (q x)
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      unfold sumFiber
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => T.mass_mul_kernel y z
    have hrew :
        sumFiber q (fun y => r * (1 - r) *
          (T.mass y / (T.quotient q hq).mass (q x) * sumFiber q (T.kernel y) b)) (q x) =
        r * (1 - r) * (sumFiber q (fun y => T.mass y * sumFiber q (T.kernel y) b) (q x) /
          (T.quotient q hq).mass (q x)) := by
      unfold sumFiber
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hrew, hflow, kernel]
  rw [← hsum_eq]
  unfold sumFiber
  refine Finset.sum_le_sum fun y hy => hlow y (Finset.mem_filter.mp hy).2

/-- Interleaving the twisted kernel with the *base* (untwisted) conditional
refresh kernel at rate `r`. -/
noncomputable def twistBaseRefreshKernel (H : β → ℝ) (hp : ∀ a, 0 < H a) (r : ℝ)
    (x y : α) : ℝ :=
  (1 - r) * (C.twist (H ∘ q) (fun z => hp (q z))).kernel x y + r * C.refreshKernel q hq x y

/-- For `r > 0`, the twisted stationary law `T.mass` satisfies detailed balance
with the base-refresh interleaved kernel if and only if `C.twistAverage (H ∘ q)`
is constant on every fiber of `q`. -/
theorem twistBaseRefreshKernel_detailedBalance_iff (H : β → ℝ) (hp : ∀ a, 0 < H a)
    {r : ℝ} (hr : 0 < r) :
    (∀ x y, (C.twist (H ∘ q) (fun z => hp (q z))).mass x *
        C.twistBaseRefreshKernel q hq H hp r x y =
      (C.twist (H ∘ q) (fun z => hp (q z))).mass y *
        C.twistBaseRefreshKernel q hq H hp r y x) ↔
      (∀ x y, q x = q y → C.twistAverage (H ∘ q) x = C.twistAverage (H ∘ q) y) := by
  classical
  let T := C.twist (H ∘ q) (fun z => hp (q z))
  have hbal (x y : α) :
      T.mass x * C.twistBaseRefreshKernel q hq H hp r x y =
        T.mass y * C.twistBaseRefreshKernel q hq H hp r y x ↔
      T.mass x * C.refreshKernel q hq x y = T.mass y * C.refreshKernel q hq y x := by
    unfold twistBaseRefreshKernel
    have hT : T.mass x * T.kernel x y = T.mass y * T.kernel y x := T.detailedBalance x y
    constructor
    · intro h
      have h' : r * (T.mass x * C.refreshKernel q hq x y) =
          r * (T.mass y * C.refreshKernel q hq y x) := by
        linarith [show T.mass x * ((1 - r) * T.kernel x y) = T.mass y * ((1 - r) * T.kernel y x)
          by rw [← mul_assoc, mul_comm (T.mass x), mul_assoc, hT]; ring]
      exact mul_left_cancel₀ hr.ne' h'
    · intro h
      calc
        T.mass x * ((1 - r) * T.kernel x y + r * C.refreshKernel q hq x y)
            = (1 - r) * (T.mass x * T.kernel x y) + r * (T.mass x * C.refreshKernel q hq x y) := by
              ring
        _ = (1 - r) * (T.mass y * T.kernel y x) + r * (T.mass y * C.refreshKernel q hq y x) := by
              rw [hT, h]
        _ = T.mass y * ((1 - r) * T.kernel y x + r * C.refreshKernel q hq y x) := by ring
  constructor
  · intro h x y hxy
    have href := (hbal x y).mp (h x y)
    simp only [refreshKernel, hxy, ↓reduceIte, T, twist_mass, Function.comp_apply] at href
    have hmx : C.mass x ≠ 0 := (C.mass_pos x).ne'
    have hmy : C.mass y ≠ 0 := (C.mass_pos y).ne'
    have hH : H (q y) ≠ 0 := (hp (q y)).ne'
    have hN : C.twistNormalizer (H ∘ q) ≠ 0 :=
      (C.twistNormalizer_pos (H ∘ q) (fun z => hp (q z))).ne'
    have hqm : (C.quotient q hq).mass (q y) ≠ 0 := ((C.quotient q hq).mass_pos _).ne'
    field_simp [hmx, hmy, hH, hN, hqm] at href
    exact href
  · intro h x y
    apply (hbal x y).mpr
    by_cases hxy : q x = q y
    · simp only [refreshKernel, hxy, ↓reduceIte, T, twist_mass, Function.comp_apply, h x y hxy]
      ring
    · simp [refreshKernel, hxy, Ne.symm hxy]

/-- For `r > 0`, `T.mass` is stationary for the base-refresh interleaved kernel
if and only if every state's twist normalizer `C.twistAverage (H ∘ q) y` equals
its class normalizer `(C.quotient q hq).twistAverage H (q y)`. -/
theorem twistBaseRefreshKernel_stationary_iff (H : β → ℝ) (hp : ∀ a, 0 < H a)
    {r : ℝ} (hr : 0 < r) :
    (∀ y, (∑ x, (C.twist (H ∘ q) (fun z => hp (q z))).mass x *
        C.twistBaseRefreshKernel q hq H hp r x y) =
      (C.twist (H ∘ q) (fun z => hp (q z))).mass y) ↔
      (∀ y, C.twistAverage (H ∘ q) y = (C.quotient q hq).twistAverage H (q y)) := by
  classical
  let T := C.twist (H ∘ q) (fun z => hp (q z))
  have hqt : T.quotient q hq = (C.quotient q hq).twist H hp := C.quotient_twist q hq H hp
  have hnorm : (C.quotient q hq).twistNormalizer H = C.twistNormalizer (H ∘ q) := by
    unfold twistNormalizer
    simp_rw [← C.quotient_twist_weight q hq H]
    calc
      _ = ∑ b, ∑ z, sumFiber q (fun w => C.flow z w * (H (q z) * H (q w))) b := by
        rw [Finset.sum_comm]; simp_rw [sum_sumFiber]
      _ = _ := by rw [Finset.sum_comm]; simp_rw [sum_sumFiber]; rfl
  have hstep (y : α) :
      (∑ x, T.mass x * C.twistBaseRefreshKernel q hq H hp r x y) =
        (1 - r) * T.mass y +
          r * ((T.quotient q hq).mass (q y) * (C.mass y / (C.quotient q hq).mass (q y))) := by
    unfold twistBaseRefreshKernel
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ x, T.mass x * ((1 - r) * T.kernel x y)) = (1 - r) * T.mass y := by
      have hrewrite : (∑ x, T.mass x * ((1 - r) * T.kernel x y)) =
          (1 - r) * ∑ x, T.flow y x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [T.flow_symm y x, ← T.mass_mul_kernel x y]
        ring
      rw [hrewrite, T.flow_sum]
    have h2 : (∑ x, T.mass x * (r * C.refreshKernel q hq x y)) =
        r * ((T.quotient q hq).mass (q y) * (C.mass y / (C.quotient q hq).mass (q y))) := by
      have hrewrite : (∑ x, T.mass x * (r * C.refreshKernel q hq x y)) =
          r * ∑ x, if q x = q y then T.mass x * (C.mass y / (C.quotient q hq).mass (q y)) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold refreshKernel
        by_cases hxy : q x = q y
        · simp [hxy]; ring
        · simp [hxy]
      rw [hrewrite, ← Finset.sum_filter, ← Finset.sum_mul]
      rfl
    rw [h1, h2]
  constructor
  · intro h y
    have hy := h y
    rw [hstep y] at hy
    have heq : (T.quotient q hq).mass (q y) * (C.mass y / (C.quotient q hq).mass (q y)) =
        T.mass y := by
      have h' : r * ((T.quotient q hq).mass (q y) * (C.mass y / (C.quotient q hq).mass (q y))) =
          r * T.mass y := by linarith
      exact mul_left_cancel₀ hr.ne' h'
    rw [hqt, twist_mass, hnorm] at heq
    dsimp only [T] at heq
    rw [twist_mass, Function.comp_apply] at heq
    have hmy : C.mass y ≠ 0 := (C.mass_pos y).ne'
    have hH : H (q y) ≠ 0 := (hp (q y)).ne'
    have hN : C.twistNormalizer (H ∘ q) ≠ 0 :=
      (C.twistNormalizer_pos (H ∘ q) (fun z => hp (q z))).ne'
    have hqm : (C.quotient q hq).mass (q y) ≠ 0 := ((C.quotient q hq).mass_pos _).ne'
    field_simp [hmy, hH, hN, hqm] at heq
    exact heq.symm
  · intro h y
    rw [hstep y, hqt]
    have hmy : C.mass y ≠ 0 := (C.mass_pos y).ne'
    have hH : H (q y) ≠ 0 := (hp (q y)).ne'
    have hN : C.twistNormalizer (H ∘ q) ≠ 0 :=
      (C.twistNormalizer_pos (H ∘ q) (fun z => hp (q z))).ne'
    have hqm : (C.quotient q hq).mass (q y) ≠ 0 := ((C.quotient q hq).mass_pos _).ne'
    have heq : ((C.quotient q hq).twist H hp).mass (q y) *
        (C.mass y / (C.quotient q hq).mass (q y)) = T.mass y := by
      dsimp only [T]
      rw [twist_mass, twist_mass, hnorm, Function.comp_apply, h y]
      field_simp [hmy, hH, hN, hqm]
    rw [heq]
    ring

end Hstar.ReversibleChain

namespace Hstar.TwistExample

open Hstar.ReversibleChain

/-- On the 3-state star example from `exists_twist_representative_defect`,
the twisted chain has zero 1-step transition from state `2` to class `true`,
base conditional refresh at any rate `r > 0` fails to preserve `T.mass`
(because `twistAverage` varies across the fiber `{0, 2}`), whereas twisted
conditional refresh at rate `r ∈ (0, 1)` preserves `T.mass` and achieves
strictly positive 2-step transition probability from state `2` to class `true`
(at least `r * (1 - r)` times the twisted quotient transition probability). -/
theorem exists_twist_refresh_mitigates_defect {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ (C : ReversibleChain (Fin 3)) (q : Fin 3 → Bool) (hq : Function.Surjective q)
      (H : Bool → ℝ) (hp : ∀ b, 0 < H b),
      sumFiber q ((C.twist (H ∘ q) (fun x => hp (q x))).kernel 2) true = 0 ∧
      ¬ (∀ y, (∑ x, (C.twist (H ∘ q) (fun z => hp (q z))).mass x *
          C.twistBaseRefreshKernel q hq H hp r x y) =
        (C.twist (H ∘ q) (fun z => hp (q z))).mass y) ∧
      0 < r * (1 - r) * ((C.quotient q hq).twist H hp).kernel (q 2) true ∧
      r * (1 - r) * ((C.quotient q hq).twist H hp).kernel (q 2) true ≤
        ∑ y, ((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr.le hr₁.le).kernel 2 y *
          sumFiber q (((C.twist (H ∘ q) (fun z => hp (q z))).withRefresh q hq r hr.le hr₁.le).kernel y) true := by
  obtain ⟨C, q, hq, H, hp, hq02, havg_ne, h0_pos, h2_zero⟩ := exists_twist_representative_defect
  refine ⟨C, q, hq, H, hp, h2_zero, ?_, ?_,
    C.twist_withRefresh_twoStep_class_ge q hq H hp r hr.le hr₁.le 2 true⟩
  · rw [C.twistBaseRefreshKernel_stationary_iff q hq H hp hr]
    intro hall
    exact havg_ne ((hall 0).trans (by rw [hq02, ← hall 2]))
  · have hpos_q : 0 < ((C.quotient q hq).twist H hp).kernel (q 2) true := by
      classical
      rw [← C.quotient_twist q hq H hp, kernel]
      apply div_pos _ (((C.twist (H ∘ q) (fun x => hp (q x))).quotient q hq).mass_pos _)
      let T := C.twist (H ∘ q) (fun x => hp (q x))
      have h0_flow : 0 < sumFiber q (T.flow 0) true := by
        have heq : sumFiber q (T.flow 0) true = T.mass 0 * sumFiber q (T.kernel 0) true := by
          unfold sumFiber
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => (T.mass_mul_kernel 0 y).symm
        rw [heq, h0_pos]
        exact mul_pos (T.mass_pos 0) (by norm_num)
      change 0 < sumFiber q (fun x => sumFiber q (T.flow x) true) (q 2)
      unfold sumFiber
      exact Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => T.flow_nonneg x y)
        ⟨0, by simp [hq02], h0_flow⟩
    exact mul_pos (mul_pos hr (sub_pos.mpr hr₁)) hpos_q

end Hstar.TwistExample
