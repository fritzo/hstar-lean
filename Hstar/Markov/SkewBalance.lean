module

public import Hstar.Markov.NonBacktracking

/-!
# Finite chains with skew detailed balance

The mass at the reversed destination equals that at the destination.
We use the latter in the balance equation.
-/

@[expose] public noncomputable section

namespace Hstar

variable {α β : Type*} [Fintype α] [Fintype β]

/-- First run the left kernel, then the right kernel. -/
def OracleKernel.seq (P Q : OracleKernel α) : OracleKernel α where
  step x y := ∑ z, P.step x z * Q.step z y
  nonneg _ _ := Finset.sum_nonneg fun _ _ => mul_nonneg (P.nonneg ..) (Q.nonneg ..)
  row_sum x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Q.row_sum, mul_one, P.row_sum]

theorem OracleKernel.IsStationary.seq {P Q : OracleKernel α} {p : α → ℝ}
    (hp : P.IsStationary p) (hq : Q.IsStationary p) : (P.seq Q).IsStationary p := by
  funext y
  simp only [push, OracleKernel.seq, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  exact (congrArg (fun q => Q.push q y) hp).trans (congrFun hq y)

/-- Reversing time also applies the mass-preserving involution to each state. -/
structure SkewReversibleChain (α : Type*) [Fintype α] where
  mass : α → ℝ
  pos : ∀ x, 0 < mass x
  total : ∑ x, mass x = 1
  rev : α ≃ α
  invol : Function.Involutive rev
  preserve : ∀ x, mass (rev x) = mass x
  kernel : OracleKernel α
  balance : ∀ x y, mass x * kernel.step x y = mass y * kernel.step (rev y) (rev x)

namespace SkewReversibleChain

variable (C : SkewReversibleChain α)

theorem stationary : C.kernel.IsStationary C.mass := by
  funext y
  simp only [OracleKernel.push, C.balance, ← Finset.mul_sum]
  rw [Equiv.sum_comp C.rev (C.kernel.step (C.rev y)), C.kernel.row_sum, mul_one]

/-- Independent resampling supplies the reference law for density entropy. -/
def reference : ReversibleChain α where
  mass := C.mass
  mass_pos := C.pos
  mass_sum := C.total
  flow x y := C.mass x * C.mass y
  flow_symm _ _ := mul_comm ..
  flow_nonneg x y := mul_nonneg (C.pos x).le (C.pos y).le
  flow_sum x := by rw [← Finset.mul_sum, C.total, mul_one]

theorem entropy_le (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    C.reference.densityEntropy (C.kernel.densityStep C.reference f) ≤
      C.reference.densityEntropy f :=
  C.kernel.densityEntropy_step_le C.reference C.stationary f hf

/-- Ordinary detailed balance uses trivial reversal. -/
def ofReversible (R : ReversibleChain α) : SkewReversibleChain α :=
  ⟨R.mass, R.mass_pos, R.mass_sum, Equiv.refl _, fun _ => rfl, fun _ => rfl,
    .ofReversible R, R.detailedBalance⟩

/-- Replace the transition while retaining the law and reversal. -/
def withKernel (P : OracleKernel α)
    (h : ∀ x y, C.mass x * P.step x y = C.mass y * P.step (C.rev y) (C.rev x)) :
    SkewReversibleChain α := { C with kernel := P, balance := h }

/-- Mix two transitions for the same law and reversal. -/
def mix (P : OracleKernel α)
    (h : ∀ x y, C.mass x * P.step x y = C.mass y * P.step (C.rev y) (C.rev x))
    (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) : SkewReversibleChain α :=
  C.withKernel (C.kernel.mix P r hr hu) fun x y => by
    simp only [OracleKernel.mix]
    linear_combination (1 - r) * C.balance x y + r * h x y

/-- Sandwich the transition between two copies of any skew-balanced step. -/
def sandwich (P : OracleKernel α)
    (h : ∀ x y, C.mass x * P.step x y = C.mass y * P.step (C.rev y) (C.rev x)) :
    SkewReversibleChain α :=
  C.withKernel ((P.seq C.kernel).seq P) fun x y => by
    simp only [OracleKernel.seq, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Fintype.sum_equiv C.rev _ _ fun z => Fintype.sum_equiv C.rev _ _ fun w => ?_
    linear_combination C.kernel.step w z * P.step z y * h x w +
      P.step (C.rev w) (C.rev x) * P.step z y * C.balance w z +
      P.step (C.rev w) (C.rev x) * C.kernel.step (C.rev z) (C.rev w) * h z y

/-- Independent simultaneous steps. -/
def tensor (D : SkewReversibleChain β) : SkewReversibleChain (α × β) where
  mass x := C.mass x.1 * D.mass x.2
  pos x := mul_pos (C.pos _) (D.pos _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, D.total, C.total]
  rev := C.rev.prodCongr D.rev
  invol x := Prod.ext (C.invol x.1) (D.invol x.2)
  preserve x := congrArg₂ (· * ·) (C.preserve x.1) (D.preserve x.2)
  kernel := {
    step x y := C.kernel.step x.1 y.1 * D.kernel.step x.2 y.2
    nonneg _ _ := mul_nonneg (C.kernel.nonneg ..) (D.kernel.nonneg ..)
    row_sum x := by
      simp [Fintype.sum_prod_type, ← Finset.mul_sum, D.kernel.row_sum, C.kernel.row_sum] }
  balance x y := by
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [mul_mul_mul_comm, C.balance, D.balance, mul_mul_mul_comm]

end SkewReversibleChain

/-- The non-backtracking walk reverses oriented edges under time reversal. -/
def ReversibleChain.skewEdge (C : ReversibleChain α) : SkewReversibleChain C.PositiveEdge where
  mass := C.edgeFlowMass
  pos := C.edgeFlowMass_pos
  total := by rw [C.edgeFlowMass_eq_edgeLift_mass, C.edgeLift.mass_sum]
  rev := ⟨C.reverseEdge, C.reverseEdge, C.reverseEdge_reverseEdge, C.reverseEdge_reverseEdge⟩
  invol := C.reverseEdge_reverseEdge
  preserve := C.edgeFlowMass_reverseEdge
  kernel := C.nonBacktrackingKernel
  balance := C.nonBacktrackingKernel_skew_balance

namespace SkewReversibleChain

variable (C : SkewReversibleChain α)

/-- Complete an accepted flow by sending all unused mass to the reversed state. -/
def bounce (p : α → ℝ) (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1)
    (hs : ∀ x, p (C.rev x) = p x) (a : α → α → ℝ)
    (ha : ∀ x y, 0 ≤ a x y) (hb : ∀ x y, a x y = a (C.rev y) (C.rev x))
    (hr : ∀ x, ∑ y, a x y ≤ p x) : SkewReversibleChain α := by
  classical
  let b x y := a x y + if C.rev x = y then p x - ∑ z, a x z else 0
  refine ⟨p, hp, ht, C.rev, C.invol, hs, ⟨fun x y => b x y / p x, ?_, ?_⟩, ?_⟩
  · intro x y
    apply div_nonneg _ (hp x).le
    unfold b
    apply add_nonneg (ha x y)
    split
    · exact sub_nonneg.mpr (hr x)
    · exact le_rfl
  · intro x
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (hp x).ne']
    simp [b, Finset.sum_add_distrib]
  · intro x y
    change p x * (b x y / p x) = p y * (b (C.rev y) (C.rev x) / p (C.rev y))
    rw [hs, mul_div_cancel₀ _ (hp x).ne', mul_div_cancel₀ _ (hp y).ne']
    by_cases h : C.rev x = y
    · subst y
      rw [C.invol x]
    · simp only [b, C.invol y, ite_eq_right h, ite_eq_right (Ne.symm h), hb x y]

/-- Metropolis acceptance for an invariant loss. Rejection reverses direction. -/
def guided (loss : α → ℝ) (hl : ∀ x, loss (C.rev x) = loss x) : SkewReversibleChain α :=
  let R := C.reference.tilt loss
  let a x y := min (R.mass x * C.kernel.step x y)
    (R.mass y * C.kernel.step (C.rev y) (C.rev x))
  have hs (x) : R.mass (C.rev x) = R.mass x := by
    change C.mass (C.rev x) * Real.exp (-loss (C.rev x)) / _ =
      C.mass x * Real.exp (-loss x) / _
    rw [C.preserve, hl]
  C.bounce R.mass R.mass_pos R.mass_sum hs a
    (fun x y => le_min (mul_nonneg (R.mass_pos x).le (C.kernel.nonneg ..))
      (mul_nonneg (R.mass_pos y).le (C.kernel.nonneg ..)))
    (fun x y => by simp only [a, hs, C.invol x, C.invol y, min_comm])
    (fun x => calc
      _ ≤ ∑ y, R.mass x * C.kernel.step x y := Finset.sum_le_sum fun _ _ => min_le_left ..
      _ = _ := by rw [← Finset.mul_sum, C.kernel.row_sum, mul_one])

/-- Each accepted proposal uses the exponential Metropolis probability,
including proposals that already point at the bounce destination. -/
theorem guided_accepted (loss : α → ℝ) (x y : α) :
    let p := (C.reference.tilt loss).mass
    min (p x * C.kernel.step x y) (p y * C.kernel.step (C.rev y) (C.rev x)) =
      p x * C.kernel.step x y * min 1 (Real.exp (loss x - loss y)) := by
  intro p
  rw [mul_min_of_nonneg _ _ (mul_nonneg ((C.reference.tilt loss).mass_pos x).le
    (C.kernel.nonneg x y)), mul_one]
  congr 1
  change C.mass y * Real.exp (-loss y) / _ * _ =
    C.mass x * Real.exp (-loss x) / _ * _ * _
  rw [show loss x - loss y = -loss y + loss x by ring, Real.exp_add,
    Real.exp_neg (loss x)]
  have he := (Real.exp_pos (loss x)).ne'
  simp only [div_eq_mul_inv]
  field_simp
  rw [C.balance x y]

theorem guided_stationary (loss : α → ℝ) (hl : ∀ x, loss (C.rev x) = loss x) :
    (C.guided loss hl).kernel.IsStationary (C.reference.tilt loss).mass :=
  (C.guided loss hl).stationary

/-- Average a reversible update with its conjugate by reversal. -/
def symmetrize (P : OracleKernel α)
    (h : ∀ x y, C.mass x * P.step x y = C.mass y * P.step y x) : SkewReversibleChain α :=
  let Q : OracleKernel α := {
    step x y := P.step (C.rev x) (C.rev y)
    nonneg _ _ := P.nonneg ..
    row_sum x := (Equiv.sum_comp C.rev (P.step (C.rev x))).trans (P.row_sum _) }
  C.withKernel (P.mix Q (1 / 2) (by norm_num) (by norm_num)) fun x y => by
    have e := h (C.rev x) (C.rev y)
    rw [C.preserve, C.preserve] at e
    simp only [OracleKernel.mix, Q, C.invol x, C.invol y]
    linear_combination h x y / 2 + e / 2

end SkewReversibleChain

/-- Refresh the target or source class with equal probability at each refresh. -/
def ReversibleChain.skewRefresh (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    SkewReversibleChain C.PositiveEdge :=
  let R := C.skewEdge.symmetrize (C.edgeRefreshKernel q hq) (C.edgeRefreshKernel_detailedBalance q hq)
  C.skewEdge.mix R.kernel R.balance r hr hu

end Hstar
