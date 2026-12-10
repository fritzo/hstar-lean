module

public import Hstar.ForMathlib.MarkovQuotient
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Star.Real

/-!
# Recursive raw mutation moments

The augmented moment matrix has the jump rate in its upper left entry,
the unnormalized drift in the first row and column, and the uncentered
second moment in the remaining block. A Jacobian acts by congruence.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology Matrix Matrix.Norms.Elementwise NNReal

namespace Hstar.Diffusion

variable {E κ : Type*} [Fintype E] [Fintype κ]

/-- The leading coordinate records the rate of the jump measure. -/
abbrev JetMatrix (κ : Type*) := Matrix (Option κ) (Option κ) ℝ

/-- The augmented Jacobian leaves the mass coordinate fixed. -/
def liftJacobian (J : Matrix κ κ ℝ) : JetMatrix κ
  | none, none => 1
  | some i, some j => J i j
  | _, _ => 0

/-- Raw moments of a jump measure given its rates and displacements. -/
def rawJet (rate : E → ℝ) (delta : E → κ → ℝ) : JetMatrix κ :=
  ∑ e, rate e • Matrix.vecMulVec (fun i => i.elim 1 (delta e)) (fun i => i.elim 1 (delta e))

omit [Fintype κ] in
theorem rawJet_posSemidef [Finite κ] (rate : E → ℝ) (nonneg : ∀ e, 0 ≤ rate e) (delta : E → κ → ℝ) :
    (rawJet rate delta).PosSemidef := by
  let : Fintype κ := Fintype.ofFinite κ
  apply Matrix.posSemidef_sum
  intro e _
  have psd : (Matrix.vecMulVec (fun i : Option κ => i.elim 1 (delta e))
      (fun i : Option κ => i.elim 1 (delta e))).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun i : Option κ => i.elim 1 (delta e))
  exact psd.smul (nonneg e)

omit [Fintype κ] in
private theorem isClosed_posSemidef : IsClosed {M : JetMatrix κ | M.PosSemidef} := by
  let hermitian : Set (JetMatrix κ) := {M | ∀ i j, M i j = M j i}
  let positive (x : Option κ →₀ ℝ) : Set (JetMatrix κ) :=
    {M | 0 ≤ x.sum fun i a => x.sum fun j b => a * M i j * b}
  have same : {M : JetMatrix κ | M.PosSemidef} = hermitian ∩ ⋂ x, positive x := by
    ext M
    simp only [hermitian, positive, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    have symm : M.IsHermitian ↔ ∀ i j, M i j = M j i := by
      change Mᴴ = M ↔ _
      constructor
      · intro eq i j
        simpa only [Matrix.conjTranspose_apply, star_trivial] using (congrFun (congrFun eq i) j).symm
      · intro eq
        exact Matrix.ext fun i j => by simpa only [Matrix.conjTranspose_apply, star_trivial] using eq j i
    simp only [Matrix.PosSemidef, symm, star_trivial]
  rw [same]
  apply IsClosed.inter
  · change IsClosed {M : JetMatrix κ | ∀ i j, M i j = M j i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    unfold Finsupp.sum
    fun_prop

/-- Affine recurrence with finitely many weighted transfers from child classes. -/
noncomputable def jetUpdate {η : Type*} [Fintype η]
    (base : E → JetMatrix κ) (child : E → η → E) (weight : E → η → ℝ)
    (jacobian : E → η → Matrix κ κ ℝ) (M : E → JetMatrix κ) (e : E) : JetMatrix κ :=
  base e + ∑ j, weight e j •
    (liftJacobian (jacobian e j) * M (child e j) * (liftJacobian (jacobian e j))ᴴ)

omit [Fintype E] in
theorem jetUpdate_posSemidef {η : Type*} [Fintype η] (base : E → JetMatrix κ)
    (child : E → η → E) (weight : E → η → ℝ) (jacobian : E → η → Matrix κ κ ℝ)
    (base_psd : ∀ e, (base e).PosSemidef) (nonneg : ∀ e j, 0 ≤ weight e j)
    {M : E → JetMatrix κ} (psd : ∀ e, (M e).PosSemidef) (e : E) :
    (jetUpdate base child weight jacobian M e).PosSemidef := by
  apply (base_psd e).add
  exact Matrix.posSemidef_sum _ fun j _ =>
    ((psd (child e j)).mul_mul_conjTranspose_same _).smul (nonneg e j)

private theorem tendsto_of_contracting_iterate {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (continuous : Continuous f) {m : ℕ} (positive : 0 < m) {q : ℝ≥0}
    (contract : ContractingWith q f^[m]) (x : X) :
    Tendsto (fun n => f^[n] x) atTop (𝓝 (contract.fixedPoint f^[m])) := by
  let z := contract.fixedPoint f^[m]
  have fixed : Function.IsFixedPt f z := ContractingWith.isFixedPt_fixedPoint_iterate contract
  have subsequence (r : Fin m) : Tendsto (fun n => f^[r.val] ((f^[m])^[n] x)) atTop (𝓝 z) := by
    have limit := ((continuous.iterate r.val).tendsto z).comp (contract.tendsto_iterate_fixedPoint x)
    rw [(fixed.iterate r.val).eq] at limit
    exact limit
  rw [Metric.tendsto_atTop]
  intro ε εpos
  choose cutoff close using fun r => Metric.tendsto_atTop.mp (subsequence r) ε εpos
  refine ⟨m * (Finset.univ.sup cutoff), fun n hn => ?_⟩
  let r : Fin m := ⟨n % m, Nat.mod_lt _ positive⟩
  have after : cutoff r ≤ n / m := (Finset.le_sup (Finset.mem_univ r)).trans
    ((Nat.le_div_iff_mul_le positive).mpr (by simpa only [Nat.mul_comm] using hn))
  have eval : f^[r.val] ((f^[m])^[n / m] x) = f^[n] x := by
    rw [← Function.iterate_mul, ← Function.iterate_add_apply]
    exact congrArg (fun k => f^[k] x) (Nat.mod_add_div n m)
  rw [← eval]
  exact close r (n / m) after

/-- Contraction of a positive iterate suffices for the same fixed-point
and convergence conclusions. The one-step affine update can expand. -/
theorem jetUpdate_existsUnique_of_iterate {η : Type*} [Fintype η] (base : E → JetMatrix κ)
    (child : E → η → E) (weight : E → η → ℝ) (jacobian : E → η → Matrix κ κ ℝ)
    (base_psd : ∀ e, (base e).PosSemidef) (nonneg : ∀ e j, 0 ≤ weight e j)
    {m : ℕ} (positive : 0 < m) {q : ℝ≥0}
    (contract : ContractingWith q (jetUpdate base child weight jacobian)^[m]) :
    ∃ M, jetUpdate base child weight jacobian M = M ∧ (∀ e, (M e).PosSemidef) ∧
      Tendsto (fun n => (jetUpdate base child weight jacobian)^[n] 0) atTop (𝓝 M) ∧
      ∀ N, jetUpdate base child weight jacobian N = N → N = M := by
  let update := jetUpdate base child weight jacobian
  let point := contract.fixedPoint update^[m]
  have continuous : Continuous update := by
    unfold update jetUpdate
    fun_prop
  have limit := tendsto_of_contracting_iterate continuous positive contract 0
  refine ⟨point, ContractingWith.isFixedPt_fixedPoint_iterate contract, fun e => ?_, limit,
    fun N fixed => contract.fixedPoint_unique ((show Function.IsFixedPt update N from fixed).iterate m)⟩
  have all (n : ℕ) (e : E) : ((update^[n] 0) e).PosSemidef := by
    induction n generalizing e with
    | zero => exact Matrix.PosSemidef.zero
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact jetUpdate_posSemidef base child weight jacobian base_psd nonneg ih e
  apply (isClosed_posSemidef (κ := κ)).mem_of_tendsto ((continuous_apply e).tendsto point |>.comp limit)
  exact Eventually.of_forall fun n => all n e

end Hstar.Diffusion

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

/-- For a scalar observable, the total rate excludes holding. -/
noncomputable def jumpRate (x : α) : ℝ :=
  open scoped Classical in ∑ y, if y = x then 0 else C.kernel x y

/-- The unnormalized first moment of one-step displacement. -/
noncomputable def jumpDrift (f : α → ℝ) (x : α) : ℝ :=
  ∑ y, C.kernel x y * (f y - f x)

/-- The unnormalized second moment of one-step displacement. -/
noncomputable def jumpSecond (f : α → ℝ) (x : α) : ℝ :=
  ∑ y, C.kernel x y * (f y - f x) ^ 2

/-- Conditional jump covariance for a scalar observable. -/
noncomputable def jumpCovariance (f : α → ℝ) (x : α) : ℝ :=
  C.jumpSecond f x / C.jumpRate x - (C.jumpDrift f x / C.jumpRate x) ^ 2

/-- Half the second moment, in the convention of the generator `K - I`. -/
noncomputable def carreDuChamp (f : α → ℝ) (x : α) : ℝ := C.jumpSecond f x / 2

/-- The quotient carré du champ is the conditional raw jump energy of
the lifted observable. The identity is written before normalization. -/
theorem mass_mul_quotient_carreDuChamp {β : Type*} [Fintype β]
    (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) (b : β) :
    (C.quotient q hq).mass b * (C.quotient q hq).carreDuChamp f b =
      sumFiber q (fun x => C.mass x * C.carreDuChamp (f ∘ q) x) b := by
  classical
  simp only [carreDuChamp, jumpSecond, Function.comp_apply, ← mul_div_assoc]
  rw [C.mass_mul_quotient_kernel_sum q hq b]
  unfold sumFiber
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  change _ = (C.mass x * ∑ y, C.kernel x y * (f (q y) - f (q x)) ^ 2) / 2
  rw [(Finset.mem_filter.mp hx).2]

/-- Carré du champ is the raw second moment up to a factor. The covariance
also divides by the jump rate and subtracts the squared normalized drift. -/
theorem carreDuChamp_eq_rate_mul_covariance (f : α → ℝ) (x : α) (h : C.jumpRate x ≠ 0) :
    2 * C.carreDuChamp f x =
      C.jumpRate x * (C.jumpCovariance f x + (C.jumpDrift f x / C.jumpRate x) ^ 2) := by
  unfold carreDuChamp jumpCovariance
  rw [sub_add_cancel, mul_div_cancel₀ _ h]
  ring

theorem jumpCovariance_nonneg (f : α → ℝ) (x : α) (h : 0 < C.jumpRate x) :
    0 ≤ C.jumpCovariance f x := by
  classical
  let w (y : α) := if y = x then 0 else C.kernel x y
  have nonneg (y : α) : 0 ≤ w y := by
    unfold w
    split
    · rfl
    · exact C.kernel_nonneg x y
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := w) (g := fun y => w y * (f y - f x) ^ 2) (r := fun y => w y * (f y - f x))
    (fun y _ => nonneg y) (fun y _ => mul_nonneg (nonneg y) (sq_nonneg _))
    (fun y _ => le_of_eq (by ring))
  have changeOne (y : α) : w y * (f y - f x) = C.kernel x y * (f y - f x) := by
    by_cases same : y = x <;> simp [w, same]
  have changeTwo (y : α) : w y * (f y - f x) ^ 2 = C.kernel x y * (f y - f x) ^ 2 := by
    by_cases same : y = x <;> simp [w, same]
  simp only [changeOne, changeTwo] at cs
  change C.jumpDrift f x ^ 2 ≤ C.jumpRate x * C.jumpSecond f x at cs
  unfold jumpCovariance
  rw [sub_nonneg, div_pow, div_le_iff₀ (sq_pos_of_pos h)]
  rwa [show C.jumpSecond f x / C.jumpRate x * C.jumpRate x ^ 2 =
    C.jumpRate x * C.jumpSecond f x by field_simp [h.ne']]

end Hstar.ReversibleChain
