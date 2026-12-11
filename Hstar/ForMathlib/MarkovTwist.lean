module

public import Hstar.ForMathlib.MarkovDoob
import Mathlib.Algebra.BigOperators.Field

/-!
# Locally normalized twists of reversible chains

The edge weight of a twist by a positive potential is the old edge weight
times the potential at both endpoints. The new row totals give its mass.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

/-- The one-step average of a potential. -/
noncomputable def twistAverage (h : α → ℝ) (x : α) : ℝ := ∑ y, C.kernel x y * h y

theorem twistAverage_pos (h : α → ℝ) (hp : ∀ x, 0 < h x) (x : α) :
    0 < C.twistAverage h x := by
  obtain ⟨y, hy⟩ : ∃ y, 0 < C.kernel x y := by
    by_contra! hz
    have := Finset.sum_nonpos (fun y (_ : y ∈ Finset.univ) => hz y)
    linarith [C.kernel_sum x]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (C.kernel_nonneg x y) (hp y).le)
    ⟨y, Finset.mem_univ y, mul_pos hy (hp y)⟩

/-- The sum of the new edge weights before normalization. -/
noncomputable def twistNormalizer (h : α → ℝ) : ℝ :=
  ∑ x, ∑ y, C.flow x y * (h x * h y)

theorem twist_row (h : α → ℝ) (x : α) :
    (∑ y, C.flow x y * (h x * h y)) = C.mass x * h x * C.twistAverage h x := by
  rw [twistAverage, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← C.mass_mul_kernel]; ring

theorem twistNormalizer_pos (h : α → ℝ) (hp : ∀ x, 0 < h x) : 0 < C.twistNormalizer h := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (Finset.univ : Finset α) := by
    by_contra! h
    have := Finset.sum_eq_zero (s := Finset.univ) (f := C.mass) (fun x hx => (h x hx).elim)
    linarith [C.mass_sum]
  unfold twistNormalizer
  simp_rw [C.twist_row]
  exact Finset.sum_pos' (fun y _ => (mul_pos (mul_pos (C.mass_pos y) (hp y))
    (C.twistAverage_pos h hp y)).le) ⟨x, hx,
      mul_pos (mul_pos (C.mass_pos x) (hp x)) (C.twistAverage_pos h hp x)⟩

/-- Locally normalize a destination tilt by a positive potential. -/
noncomputable def twist (h : α → ℝ) (hp : ∀ x, 0 < h x) : ReversibleChain α where
  mass x := C.mass x * h x * C.twistAverage h x / C.twistNormalizer h
  flow x y := C.flow x y * (h x * h y) / C.twistNormalizer h
  mass_pos x := div_pos (mul_pos (mul_pos (C.mass_pos x) (hp x)) (C.twistAverage_pos h hp x))
    (C.twistNormalizer_pos h hp)
  mass_sum := by
    rw [← Finset.sum_div]
    simp_rw [← C.twist_row]
    exact div_self (C.twistNormalizer_pos h hp).ne'
  flow_nonneg x y := div_nonneg (mul_nonneg (C.flow_nonneg x y) (mul_nonneg (hp x).le (hp y).le))
    (C.twistNormalizer_pos h hp).le
  flow_symm x y := by rw [C.flow_symm x y, mul_comm (h x)]
  flow_sum x := by rw [← Finset.sum_div, C.twist_row]

theorem twist_mass (h : α → ℝ) (hp : ∀ x, 0 < h x) (x : α) :
    (C.twist h hp).mass x = C.mass x * h x * C.twistAverage h x / C.twistNormalizer h := rfl

theorem twist_flow (h : α → ℝ) (hp : ∀ x, 0 < h x) (x y : α) :
    (C.twist h hp).flow x y = C.flow x y * (h x * h y) / C.twistNormalizer h := rfl

theorem twist_kernel (h : α → ℝ) (hp : ∀ x, 0 < h x) (x y : α) :
    (C.twist h hp).kernel x y = C.kernel x y * h y / C.twistAverage h x := by
  rw [kernel, C.twist_flow, C.twist_mass,
    div_div_div_cancel_right₀ (C.twistNormalizer_pos h hp).ne', kernel]
  field_simp [(hp x).ne', (C.mass_pos x).ne']

/-- On a harmonic row the twist uses the Doob transition, including holding. -/
theorem twist_kernel_of_harmonic (h : α → ℝ) (hp : ∀ x, 0 < h x) (x y : α)
    (hx : C.twistAverage h x = h x) :
    (C.twist h hp).kernel x y = C.kernel x y * (h y / h x) := by
  rw [C.twist_kernel, hx, mul_div_assoc]

/-- If every row is harmonic, the square-potential Doob law and twist agree. -/
theorem twist_eq_doobOn (h : α → ℝ) (hp : ∀ x, 0 < h x)
    (harmonic : ∀ x, C.twistAverage h x = h x)
    (support : ∀ x, 0 < h x ↔ x ∈ Set.range (Function.Embedding.refl α))
    (hz : 0 < C.doobNormalizer h) (super : C.IsSuperharmonicOnSupport h) :
    C.twist h hp = C.doobOn h (Function.Embedding.refl α) (fun x => (hp x).le)
      support hz super := by
  have eq : C.twistNormalizer h = C.doobNormalizer h := by
    simp [twistNormalizer, C.twist_row, harmonic, doobNormalizer, mean, pow_two, mul_assoc]
  apply ext_of_flow_ne
  · funext x
    rw [C.twist_mass, C.doobOn_mass, Function.Embedding.refl_apply, eq, harmonic, pow_two, mul_assoc]
  · intro x y hxy
    rw [C.twist_flow, C.doobOn_flow_ne _ _ _ _ _ _ hxy, eq]
    rfl

/-- Unnormalized class edge weights are the pushed unnormalized raw weights. -/
theorem quotient_twist_weight (q : α → β) (hq : Function.Surjective q) (H : β → ℝ) (a b : β) :
    sumFiber q (fun x => sumFiber q (fun y => C.flow x y * (H (q x) * H (q y))) b) a =
      (C.quotient q hq).flow a b * (H a * H b) := by
  classical
  change _ = sumFiber q (fun x => sumFiber q (C.flow x) b) a * (H a * H b)
  simp only [sumFiber, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]

/-- Stationary-flow quotients commute with every positive class potential.
The quotient does not require the raw row normalizer to be a class function. -/
theorem quotient_twist (q : α → β) (hq : Function.Surjective q)
    (H : β → ℝ) (hp : ∀ a, 0 < H a) :
    (C.twist (H ∘ q) (fun x => hp (q x))).quotient q hq = (C.quotient q hq).twist H hp := by
  have normalizer : (C.quotient q hq).twistNormalizer H = C.twistNormalizer (H ∘ q) := by
    unfold twistNormalizer
    simp_rw [← C.quotient_twist_weight q hq H]
    calc
      _ = ∑ b, ∑ x, sumFiber q (fun y => C.flow x y * (H (q x) * H (q y))) b := by
        rw [Finset.sum_comm]
        simp_rw [sum_sumFiber]
      _ = _ := by rw [Finset.sum_comm]; simp_rw [sum_sumFiber]; rfl
  let D := (C.twist (H ∘ q) (fun x => hp (q x))).quotient q hq
  let E := (C.quotient q hq).twist H hp
  have flow (a b : β) : D.flow a b = E.flow a b := by
    classical
    change sumFiber q (fun x => sumFiber q (fun y => C.flow x y * (H (q x) * H (q y)) /
      C.twistNormalizer (H ∘ q)) b) a = _
    dsimp only [E]
    rw [twist_flow, normalizer, ← C.quotient_twist_weight q hq H]
    simp only [sumFiber, Finset.sum_div]
  exact ReversibleChain.ext (funext fun a => by rw [← D.flow_sum, ← E.flow_sum]; simp_rw [flow])
    (funext fun a => funext (flow a))

/-- The class normalizer is the old stationary mean of the raw normalizer in
its fiber. Individual starting representatives can have different rows. -/
theorem mass_mul_quotient_twistAverage (q : α → β) (hq : Function.Surjective q)
    (H : β → ℝ) (a : β) :
    (C.quotient q hq).mass a * (C.quotient q hq).twistAverage H a =
      sumFiber q (fun x => C.mass x * C.twistAverage (H ∘ q) x) a :=
  C.mass_mul_quotient_kernel_sum q hq a H

omit [Fintype β] in
/-- The class transition from a specified raw representative. -/
theorem sumFiber_twist_kernel (q : α → β) (H : β → ℝ) (hp : ∀ a, 0 < H a) (x : α) (b : β) :
    sumFiber q ((C.twist (H ∘ q) (fun x => hp (q x))).kernel x) b =
      sumFiber q (C.kernel x) b * H b / C.twistAverage (H ∘ q) x := by
  classical
  simp only [sumFiber, twist_kernel, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp hy).2]

theorem twistAverage_eq_sumFiber (q : α → β) (H : β → ℝ) (x : α) :
    C.twistAverage (H ∘ q) x = ∑ b, sumFiber q (C.kernel x) b * H b := by
  classical
  simp only [twistAverage, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ q (fun y => C.kernel x y * H (q y))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sumFiber, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]

omit [Fintype β] in
/-- Positive twisting preserves and reflects equality of class rows from
any two representatives. Applied within each class this characterizes
strong lumpability, the existence of a common row from every member. -/
theorem sumFiber_twist_kernel_eq_iff [Finite β] (q : α → β) (H : β → ℝ) (hp : ∀ b, 0 < H b) (x z : α) :
    let D := C.twist (H ∘ q) (fun y => hp (q y))
    (∀ b, sumFiber q (D.kernel x) b = sumFiber q (D.kernel z) b) ↔
      ∀ b, sumFiber q (C.kernel x) b = sumFiber q (C.kernel z) b := by
  classical
  let := Fintype.ofFinite β
  dsimp only
  simp_rw [C.sumFiber_twist_kernel, mul_comm _ (H _), mul_div_assoc]
  constructor
  · intro h
    have normed (b : β) :
        sumFiber q (C.kernel x) b / C.twistAverage (H ∘ q) x =
          sumFiber q (C.kernel z) b / C.twistAverage (H ∘ q) z :=
      mul_left_cancel₀ (hp b).ne' (h b)
    have totals := Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => normed b)
    simp only [← Finset.sum_div, sum_sumFiber, C.kernel_sum, one_div, inv_inj] at totals
    intro b
    rw [totals] at normed
    exact (div_left_inj' (C.twistAverage_pos _ (fun y => hp (q y)) z).ne').mp (normed b)
  · intro h b
    have avg : C.twistAverage (H ∘ q) x = C.twistAverage (H ∘ q) z := by
      simp only [C.twistAverage_eq_sumFiber, h]
    rw [avg, h]

/-- The transient discrepancy from a specific representative splits into
the original class-row discrepancy and the normalizer discrepancy. -/
theorem sumFiber_twist_kernel_sub_quotient (q : α → β) (hq : Function.Surjective q)
    (H : β → ℝ) (hp : ∀ a, 0 < H a) (x : α) (b : β) :
    sumFiber q ((C.twist (H ∘ q) (fun x => hp (q x))).kernel x) b -
        ((C.quotient q hq).twist H hp).kernel (q x) b =
      (H b / C.twistAverage (H ∘ q) x) *
        (sumFiber q (C.kernel x) b - (C.quotient q hq).kernel (q x) b +
          (C.quotient q hq).kernel (q x) b *
            (((C.quotient q hq).twistAverage H (q x) - C.twistAverage (H ∘ q) x) /
              (C.quotient q hq).twistAverage H (q x))) := by
  rw [C.sumFiber_twist_kernel, twist_kernel]
  field_simp [(C.twistAverage_pos (H ∘ q) (fun x => hp (q x)) x).ne',
    ((C.quotient q hq).twistAverage_pos H hp (q x)).ne']
  ring

end Hstar.ReversibleChain
