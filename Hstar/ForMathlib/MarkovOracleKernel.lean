module

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Hstar.ForMathlib.MarkovProductEntropy

/-!
# Expand-compress kernels without detailed balance

Posterior relative entropy decreases for any stationary finite kernel.
Deterministic compression can preserve a projected process under a
representative-independent class transition law, even when the positive
raw stationary law is lost.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar

/-- A finite Markov transition kernel without a reversibility assumption. -/
structure OracleKernel (α : Type*) [Fintype α] where
  step : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ step x y
  row_sum : ∀ x, ∑ y, step x y = 1

namespace OracleKernel

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- The distribution after one update. -/
noncomputable def push (P : OracleKernel α) (p : α → ℝ) (y : α) : ℝ :=
  ∑ x, p x * P.step x y

omit [Fintype β] in
def IsStationary (P : OracleKernel α) (p : α → ℝ) : Prop := P.push p = p

omit [Fintype β] in
/-- Update by a deterministic map, such as a chosen representative. -/
noncomputable def deterministic (f : α → α) : OracleKernel α := by
  classical
  exact ⟨fun x y => if y = f x then 1 else 0, fun x y => by split <;> norm_num,
    fun x => by simp⟩

omit [Fintype β] in
/-- Run one update and then compress the resulting representative. -/
noncomputable def compressAfter (P : OracleKernel α) (f : α → α) : OracleKernel α where
  step x y := ∑ z, P.step x z * (deterministic f).step z y
  nonneg x y := Finset.sum_nonneg fun z _ => mul_nonneg (P.nonneg x z) ((deterministic f).nonneg z y)
  row_sum x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (deterministic f).row_sum, mul_one, P.row_sum]

omit [Fintype β] in
/-- A sound projection after the local update leaves its class transition
probabilities unchanged even if they depend on the chosen representative. -/
theorem compressAfter_class (P : OracleKernel α) (f : α → α) (q : α → β)
    (sound : ∀ z, q (f z) = q z) (x : α) (b : β) :
    ReversibleChain.sumFiber q ((P.compressAfter f).step x) b =
      ReversibleChain.sumFiber q (P.step x) b := by
  classical
  unfold ReversibleChain.sumFiber
  simp only [compressAfter, Finset.sum_comm (s := Finset.univ.filter _), ← Finset.mul_sum]
  simp only [deterministic]
  have single (z : α) :
      (∑ y ∈ Finset.univ.filter (fun y => q y = b), if y = f z then (1 : ℝ) else 0) =
        if q z = b then 1 else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, sound]
  -- Use the singleton contribution of the deterministic step.
  change (∑ z, P.step x z *
      (∑ y ∈ Finset.univ.filter (fun y => q y = b), if y = f z then (1 : ℝ) else 0)) = _
  simp only [single, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- If the local kernel has a representative-independent class law, the
macro transition after sound compression has exactly that class law. -/
theorem compressAfter_class_eq (P : OracleKernel α) (Q : OracleKernel β) (f : α → α) (q : α → β)
    (sound : ∀ z, q (f z) = q z)
    (classLaw : ∀ x b, ReversibleChain.sumFiber q (P.step x) b = Q.step (q x) b)
    (x : α) (b : β) :
    ReversibleChain.sumFiber q ((P.compressAfter f).step x) b = Q.step (q x) b :=
  (P.compressAfter_class f q sound x b).trans (classLaw x b)

omit [Fintype β] in
/-- Relative density obtained by pushing forward the probability mass
corresponding to a density against the law recorded by C. -/
noncomputable def densityStep (P : OracleKernel α) (C : ReversibleChain α) (f : α → ℝ) (y : α) : ℝ :=
  ∑ x, (C.mass x * P.step x y / C.mass y) * f x

omit [Fintype β] in
theorem mean_densityStep (P : OracleKernel α) (C : ReversibleChain α) (f : α → ℝ) :
    C.mean (P.densityStep C f) = C.mean f := by
  simp only [ReversibleChain.mean, densityStep, Finset.mul_sum]
  have term (x y : α) : C.mass y * (C.mass x * P.step x y / C.mass y * f x) =
      (C.mass x * f x) * P.step x y := by
    field_simp [(C.mass_pos y).ne']
  simp only [term]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, P.row_sum, mul_one]

omit [Fintype β] in
theorem densityStep_nonneg (P : OracleKernel α) (C : ReversibleChain α) {f : α → ℝ}
    (nonneg : ∀ x, 0 ≤ f x) (y : α) : 0 ≤ P.densityStep C f y :=
  Finset.sum_nonneg fun x _ => mul_nonneg
    (div_nonneg (mul_nonneg (C.mass_pos x).le (P.nonneg x y)) (C.mass_pos y).le) (nonneg x)

omit [Fintype β] in
/-- A stationary, possibly irreversible update cannot increase relative
entropy. Detailed balance is unnecessary for this inequality. -/
theorem densityEntropy_step_le (P : OracleKernel α) (C : ReversibleChain α)
    (hC : P.IsStationary C.mass) (f : α → ℝ) (hf : ∀ y, 0 ≤ f y) :
    C.densityEntropy (P.densityStep C f) ≤ C.densityEntropy f := by
  have row (y : α) : ∑ x, C.mass x * P.step x y / C.mass y = 1 := by
    rw [← Finset.sum_div]
    exact div_eq_one_iff_eq (C.mass_pos y).ne' |>.mpr (congrFun hC y)
  have j (y : α) := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
    (w := fun x => C.mass x * P.step x y / C.mass y) (p := f)
    (fun x _ => div_nonneg (mul_nonneg (C.mass_pos x).le (P.nonneg x y)) (C.mass_pos y).le)
    (row y) (fun x _ => hf x)
  unfold ReversibleChain.densityEntropy
  rw [P.mean_densityStep]
  apply sub_le_sub_right
  have bound : C.mean (fun y => P.densityStep C f y * Real.log (P.densityStep C f y)) ≤
      C.mean (P.densityStep C (fun y => f y * Real.log (f y))) := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.mass_pos y).le
    simpa only [densityStep, smul_eq_mul] using j y
  exact bound.trans_eq (P.mean_densityStep C _)

omit [Fintype β] in
/-- A stationary update followed by an independent posterior redraw with
probability r contracts relative entropy by the factor one minus r.
The displayed density is that of the mixed update. -/
theorem densityEntropy_step_with_redraw_le (P : OracleKernel α) (C : ReversibleChain α)
    (hC : P.IsStationary C.mass) (f : α → ℝ) (hf : ∀ y, 0 ≤ f y) (normalized : C.mean f = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    C.densityEntropy (fun y => (1 - r) * P.densityStep C f y + r) ≤
      (1 - r) * C.densityEntropy f := by
  have next : C.mean (P.densityStep C f) = 1 := (P.mean_densityStep C f).trans normalized
  have mix : C.mean (fun y => (1 - r) * P.densityStep C f y + r) = 1 := by
    simp only [ReversibleChain.mean, mul_add, Finset.sum_add_distrib, mul_left_comm (C.mass _),
      ← Finset.mul_sum]
    rw [show (∑ y, C.mass y * P.densityStep C f y) = 1 from next,
      ← Finset.sum_mul, C.mass_sum]
    ring
  have point (y : α) :
      ((1 - r) * P.densityStep C f y + r) * Real.log ((1 - r) * P.densityStep C f y + r) ≤
      (1 - r) * (P.densityStep C f y * Real.log (P.densityStep C f y)) := by
    have j := Real.convexOn_mul_log.2 (P.densityStep_nonneg C hf y) (show (0 : ℝ) ≤ 1 by norm_num)
      (sub_nonneg.mpr hr₁) hr (by ring : 1 - r + r = 1)
    simpa only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] using j
  have bound := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (point y) (C.mass_pos y).le
  unfold ReversibleChain.densityEntropy at ⊢
  simp only [mix, normalized, Real.log_one, mul_zero, sub_zero]
  calc
    _ ≤ (1 - r) * C.densityEntropy (P.densityStep C f) := by
      rw [ReversibleChain.densityEntropy, next, Real.log_one, mul_zero, sub_zero]
      unfold ReversibleChain.mean
      simpa only [Finset.mul_sum, mul_left_comm (C.mass _)] using bound
    _ ≤ _ := by
      simpa only [ReversibleChain.densityEntropy, normalized, Real.log_one, mul_zero, sub_zero]
        using mul_le_mul_of_nonneg_left (P.densityEntropy_step_le C hC f hf) (sub_nonneg.mpr hr₁)

omit [Fintype β] in
/-- Repeated stationary updates with independent posterior redraws give
geometric relative-entropy decay after any number of macro steps. -/
theorem densityEntropy_iterate_with_redraw_le (P : OracleKernel α) (C : ReversibleChain α)
    (stationary : P.IsStationary C.mass) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (normalized : C.mean f = 1) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) :
    C.densityEntropy ((fun (g : α → ℝ) x => (1 - r) * P.densityStep C g x + r)^[n] f) ≤
      (1 - r) ^ n * C.densityEntropy f := by
  let step (g : α → ℝ) (x : α) := (1 - r) * P.densityStep C g x + r
  have info (n : ℕ) : (∀ x, 0 ≤ (step^[n] f) x) ∧ C.mean (step^[n] f) = 1 := by
    induction n with
    | zero => exact ⟨hf, normalized⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (P.densityStep_nonneg C ih.1 x)) hr, ?_⟩
      have next := (P.mean_densityStep C (step^[n] f)).trans ih.2
      change C.mean (fun x => (1 - r) * P.densityStep C (step^[n] f) x + r) = 1
      simp only [ReversibleChain.mean, mul_add, Finset.sum_add_distrib,
        mul_left_comm (C.mass _), ← Finset.mul_sum]
      rw [show (∑ x, C.mass x * P.densityStep C (step^[n] f) x) = 1 from next,
        ← Finset.sum_mul, C.mass_sum]
      ring
  change C.densityEntropy (step^[n] f) ≤ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (P.densityEntropy_step_with_redraw_le C stationary _ (info n).1 (info n).2 hr hr₁).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr₁))

end OracleKernel

namespace OracleKernel

private noncomputable def uniformThree : ReversibleChain (Fin 3) where
  mass := fun _ => 1 / 3
  flow := fun _ _ => 1 / 9
  mass_pos := fun _ => by norm_num
  mass_sum := by norm_num [Fin.sum_univ_three]
  flow_nonneg := fun _ _ => by norm_num
  flow_symm := fun _ _ => rfl
  flow_sum := fun _ => by norm_num [Fin.sum_univ_three]

private noncomputable def rotateThree : OracleKernel (Fin 3) := deterministic (fun x => x + 1)

/-- A positive-mass stationary irreversible cycle preserves the relative
entropy of every density. Stationarity alone allows periodicity. -/
theorem exists_stationary_irreversible_entropy_preserving :
    ∃ (C : ReversibleChain (Fin 3)) (P : OracleKernel (Fin 3)),
      P.IsStationary C.mass ∧
      (∃ x y, C.mass x * P.step x y ≠ C.mass y * P.step y x) ∧
      ∀ f, C.densityEntropy (P.densityStep C f) = C.densityEntropy f := by
  have zeroOne : rotateThree.step 0 1 = 1 := by
    simp [rotateThree, deterministic, show (0 : Fin 3) + 1 = 1 by decide]
  have oneZero : rotateThree.step 1 0 = 0 := by
    simp [rotateThree, deterministic]
  refine ⟨uniformThree, rotateThree, ?_, ⟨0, 1, ?_⟩, ?_⟩
  · funext y
    fin_cases y <;> norm_num [push, uniformThree, rotateThree, deterministic, Fin.sum_univ_three]
  · rw [zeroOne, oneZero]
    norm_num [uniformThree]
  · intro f
    have rotate (y : Fin 3) : rotateThree.densityStep uniformThree f y = f (y + 2) := by
      fin_cases y <;> norm_num [densityStep, uniformThree, rotateThree, deterministic, Fin.sum_univ_three]
    rw [ReversibleChain.densityEntropy, ReversibleChain.densityEntropy, rotateThree.mean_densityStep]
    simp only [rotate]
    simp only [ReversibleChain.mean, uniformThree, Fin.sum_univ_three]
    have a : (0 : Fin 3) + 2 = 2 := by decide
    have b : (1 : Fin 3) + 2 = 0 := by decide
    have c : (2 : Fin 3) + 2 = 1 := by decide
    rw [a, b, c]
    ring

end OracleKernel
end Hstar
