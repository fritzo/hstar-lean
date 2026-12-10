module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Finite reversible chains and their quotients

A chain is represented by its stationary probability mass and symmetric
stationary flow. A surjection pushes both forward. Its transition kernel
samples a representative from the stationary law conditional on its class,
takes one step of the original chain, and returns the resulting class.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar

/-- A finite reversible Markov chain with strictly positive stationary mass.
`flow x y` is the stationary probability of a step from `x` to `y`. -/
@[ext] structure ReversibleChain (α : Type*) [Fintype α] where
  mass : α → ℝ
  flow : α → α → ℝ
  mass_pos : ∀ x, 0 < mass x
  mass_sum : ∑ x, mass x = 1
  flow_nonneg : ∀ x y, 0 ≤ flow x y
  flow_symm : ∀ x y, flow x y = flow y x
  flow_sum : ∀ x, ∑ y, flow x y = mass x

namespace ReversibleChain

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Construct a chain from a stationary mass and a transition kernel
satisfying detailed balance. -/
def ofKernel (p : α → ℝ) (K : α → α → ℝ)
    (hp : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK_sum : ∀ x, ∑ y, K x y = 1)
    (hrev : ∀ x y, p x * K x y = p y * K y x) : ReversibleChain α where
  mass := p
  flow x y := p x * K x y
  mass_pos := hp
  mass_sum := hp_sum
  flow_nonneg x y := mul_nonneg (hp x).le (hK x y)
  flow_symm := hrev
  flow_sum x := by simp only [← Finset.mul_sum, hK_sum, mul_one]

variable (C : ReversibleChain α)

/-- The probability of transitioning from `x` to `y`. -/
noncomputable def kernel (x y : α) : ℝ := C.flow x y / C.mass x

theorem kernel_nonneg (x y : α) : 0 ≤ C.kernel x y :=
  div_nonneg (C.flow_nonneg x y) (C.mass_pos x).le

theorem kernel_sum (x : α) : ∑ y, C.kernel x y = 1 := by
  simp only [kernel, ← Finset.sum_div, C.flow_sum, div_self (C.mass_pos x).ne']

theorem mass_mul_kernel (x y : α) : C.mass x * C.kernel x y = C.flow x y := by
  rw [kernel, mul_comm, div_mul_cancel₀ _ (C.mass_pos x).ne']

theorem detailedBalance (x y : α) : C.mass x * C.kernel x y = C.mass y * C.kernel y x := by
  rw [C.mass_mul_kernel, C.mass_mul_kernel, C.flow_symm]

theorem stationary (y : α) : ∑ x, C.mass x * C.kernel x y = C.mass y := by
  simp_rw [C.mass_mul_kernel, fun x => C.flow_symm x y, C.flow_sum]

/-- Expectation with respect to the stationary probability mass. -/
noncomputable def mean (f : α → ℝ) : ℝ := ∑ x, C.mass x * f x

/-- The symmetric bilinear Dirichlet form, with a factor of one half
because the sum is over ordered pairs. -/
noncomputable def dirichlet (f g : α → ℝ) : ℝ :=
  (∑ x, ∑ y, C.flow x y * ((f x - f y) * (g x - g y))) / 2

/-- The sum of `w` over the fiber of `q` at `b`. -/
noncomputable def sumFiber (q : α → β) (w : α → ℝ) (b : β) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => q x = b), w x

private theorem sumFiber_mul (q : α → β) (w : α → ℝ) (f : β → ℝ) :
    ∑ b, sumFiber q w b * f b = ∑ x, w x * f (q x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ q (fun x => w x * f (q x))]
  apply Finset.sum_congr rfl
  intro b _
  rw [sumFiber, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ hx => by rw [(Finset.mem_filter.mp hx).2]

private theorem sum_sumFiber (q : α → β) (w : α → ℝ) :
    ∑ b, sumFiber q w b = ∑ x, w x := by
  simpa only [mul_one] using sumFiber_mul q w (fun _ => 1)

omit [Fintype γ] in
private theorem sumFiber_comp (q : α → β) (r : β → γ) (w : α → ℝ) (c : γ) :
    sumFiber r (sumFiber q w) c = sumFiber (r ∘ q) w c := by
  classical
  calc
    _ = ∑ b, sumFiber q w b * (if r b = c then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sumFiber]
    _ = _ := by
      rw [sumFiber_mul]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sumFiber, Function.comp_apply]

/-- Push the stationary mass and flow along a surjection. -/
noncomputable def quotient (q : α → β) (hq : Function.Surjective q) : ReversibleChain β where
  mass := sumFiber q C.mass
  flow b c := sumFiber q (fun x => sumFiber q (C.flow x) c) b
  mass_pos b := by
    classical
    obtain ⟨x, hx⟩ := hq b
    exact Finset.sum_pos' (fun y _ => (C.mass_pos y).le)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, C.mass_pos x⟩
  mass_sum := by exact (sum_sumFiber q C.mass).trans C.mass_sum
  flow_nonneg _ _ := by
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => C.flow_nonneg x y
  flow_symm b c := by
    classical
    simp only [sumFiber]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => C.flow_symm x y
  flow_sum b := by
    classical
    exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ =>
      (sum_sumFiber q (C.flow x)).trans (C.flow_sum x)))

theorem quotient_kernel (q : α → β) (hq : Function.Surjective q) (b c : β) :
    (C.quotient q hq).kernel b c = sumFiber q (fun x =>
      C.mass x / (C.quotient q hq).mass b * sumFiber q (C.kernel x) c) b := by
  classical
  change sumFiber q (fun x => sumFiber q (C.flow x) c) b / _ = _
  simp only [sumFiber, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← C.mass_mul_kernel x y]
  ring

theorem quotient_mean (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) :
    (C.quotient q hq).mean f = C.mean (f ∘ q) := sumFiber_mul q C.mass f

/-- Average a semantic observable after one step, keeping the initial
fiber explicit. Multiplying by the fiber mass removes conditioning. -/
theorem mass_mul_quotient_kernel_sum (q : α → β) (hq : Function.Surjective q) (b : β) (f : β → ℝ) :
    (C.quotient q hq).mass b * (∑ d, (C.quotient q hq).kernel b d * f d) =
      sumFiber q (fun x => C.mass x * ∑ y, C.kernel x y * f (q y)) b := by
  classical
  let s := Finset.univ.filter (fun x => q x = b)
  simp only [Finset.mul_sum, ← mul_assoc, mass_mul_kernel]
  change (∑ d, (∑ x ∈ s, sumFiber q (C.flow x) d) * f d) =
    ∑ x ∈ s, ∑ y, C.flow x y * f (q y)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sumFiber_mul q (C.flow x) f

/-- Taking successive quotients gives the chain for the composite surjection. -/
theorem quotient_comp (q : α → β) (hq : Function.Surjective q)
    (r : β → γ) (hr : Function.Surjective r) :
    (C.quotient q hq).quotient r hr = C.quotient (r ∘ q) (hr.comp hq) := by
  apply ReversibleChain.ext
  · funext c
    exact sumFiber_comp q r C.mass c
  · funext c d
    change sumFiber r (fun a => sumFiber r
      (fun b => sumFiber q (fun x => sumFiber q (C.flow x) b) a) d) c = _
    have swap (a : β) : sumFiber r
        (fun b => sumFiber q (fun x => sumFiber q (C.flow x) b) a) d =
        sumFiber q (fun x => sumFiber (r ∘ q) (C.flow x) d) a := by
      simp_rw [← sumFiber_comp]
      exact Finset.sum_comm
    simp_rw [swap, sumFiber_comp]
    rfl

/-- Quotienting restricts the Dirichlet form to functions that are constant on fibers. -/
theorem quotient_dirichlet (q : α → β) (hq : Function.Surjective q) (f g : β → ℝ) :
    (C.quotient q hq).dirichlet f g = C.dirichlet (f ∘ q) (g ∘ q) := by
  classical
  unfold dirichlet
  congr 1
  change ∑ b, ∑ c, sumFiber q (fun x => sumFiber q (C.flow x) c) b *
      ((f b - f c) * (g b - g c)) = _
  rw [Finset.sum_comm]
  simp_rw [sumFiber_mul]
  rw [Finset.sum_comm]
  simp_rw [sumFiber_mul]
  rfl

/-- An idempotent map gives a quotient on its fixed points. -/
noncomputable def quotientIdempotent (t : α → α) (ht : ∀ x, t (t x) = t x)
    [Fintype {x // t x = x}] : ReversibleChain {x // t x = x} :=
  C.quotient (β := {x // t x = x}) (fun x => ⟨t x, ht x⟩)
    (fun x => ⟨x.val, Subtype.ext x.property⟩)

end ReversibleChain
end Hstar
