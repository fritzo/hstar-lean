module

public import Hstar.ForMathlib.MarkovConstants
public import Hstar.ForMathlib.MarkovHitting

/-!
# From mutation witnesses to finite search bounds

A collection of distinct raw transitions gives a lower bound on the flow
between its two classes. In particular, one witness contributes its
conditional extraction probability times its raw transition probability.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

/-- Distinct witnessed transitions can be summed inside a quotient flow. -/
theorem sum_flow_le_quotient_flow (q : α → β) (hq : Function.Surjective q) (a b : β)
    (edges : Finset (α × α)) (h : ∀ e ∈ edges, q e.1 = a ∧ q e.2 = b) :
    ∑ e ∈ edges, C.flow e.1 e.2 ≤ (C.quotient q hq).flow a b := by
  classical
  let src := Finset.univ.filter fun x => q x = a
  let dst := Finset.univ.filter fun x => q x = b
  change _ ≤ ∑ x ∈ src, ∑ y ∈ dst, C.flow x y
  rw [← Finset.sum_product src dst (fun e : α × α => C.flow e.1 e.2)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => C.flow_nonneg e.1 e.2)
  intro e he
  obtain ⟨ha, hb⟩ := h e he
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩

/-- A designated witness gives an explicit lower bound on the class transition. -/
theorem quotient_kernel_ge_of_witness (q : α → β) (hq : Function.Surjective q) (x y : α) :
    C.mass x / (C.quotient q hq).mass (q x) * C.kernel x y ≤
      (C.quotient q hq).kernel (q x) (q y) := by
  have flow_le : C.flow x y ≤ (C.quotient q hq).flow (q x) (q y) := by
    classical
    simpa only [Finset.sum_singleton] using
      C.sum_flow_le_quotient_flow q hq (q x) (q y) {(x, y)} (by simp)
  calc
    _ = C.flow x y / (C.quotient q hq).mass (q x) := by rw [← C.mass_mul_kernel]; ring
    _ ≤ _ := div_le_div_of_nonneg_right flow_le ((C.quotient q hq).mass_pos (q x)).le

/-- Positive raw witnesses give positive transitions between the two classes. -/
theorem quotient_kernel_pos_of_witness (q : α → β) (hq : Function.Surjective q) (x y : α)
    (h : 0 < C.kernel x y) : 0 < (C.quotient q hq).kernel (q x) (q y) :=
  (mul_pos (div_pos (C.mass_pos x) ((C.quotient q hq).mass_pos (q x))) h).trans_le
    (C.quotient_kernel_ge_of_witness q hq x y)

/-- The energy of the kernel that redraws from the stationary law is its variance. -/
theorem variance_eq_pair_sum (f : α → ℝ) : C.variance f =
    (∑ x, ∑ y, C.mass x * (C.mass y * (f x - f y) ^ 2)) / 2 := by
  let m := C.mean f
  let moment := C.mean (fun x => f x ^ 2)
  have inner (z : ℝ) : (∑ y, C.mass y * (z - f y) ^ 2) = z ^ 2 - 2 * z * m + moment := by
    have expand (y : α) : C.mass y * (z - f y) ^ 2 =
        C.mass y * z ^ 2 - (2 * z) * (C.mass y * f y) + C.mass y * f y ^ 2 := by ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, C.mass_sum, one_mul, m, moment, mean]
  have center (y : α) : (f y - m) ^ 2 = (m - f y) ^ 2 := by ring
  have variance_eq : C.variance f = moment - m ^ 2 := by
    change (∑ y, C.mass y * (f y - m) ^ 2) = _
    simp only [center, inner]
    ring
  have expand (x : α) : C.mass x * (f x ^ 2 - 2 * f x * m + moment) =
      C.mass x * f x ^ 2 - (2 * m) * (C.mass x * f x) + C.mass x * moment := by ring
  have regroup (x : α) : (∑ y, C.mass x * (C.mass y * (f x - f y) ^ 2)) =
      C.mass x * (f x ^ 2 - 2 * f x * m + moment) := by
    rw [← Finset.mul_sum, inner]
  rw [variance_eq]
  simp only [regroup, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, C.mass_sum, one_mul]
  change moment - m ^ 2 = (moment - 2 * m * m + moment) / 2
  ring

/-- A lower flow bound by a multiple of independent redraw flow gives the
same lower bound for the variational spectral gap. Diagonal flows do not
contribute to energy. -/
theorem le_spectralGap_of_flow_lower_bound (δ : ℝ)
    (lower : ∀ x y, x ≠ y → δ * C.mass x * C.mass y ≤ C.flow x y) :
    (δ : EReal) ≤ C.spectralGap := by
  refine le_iInf fun f => ?_
  change (δ : EReal) ≤ ((C.dirichlet f.val f.val / C.variance f.val : ℝ) : EReal)
  apply EReal.coe_le_coe_iff.mpr
  apply (le_div_iff₀ f.property).mpr
  rw [C.variance_eq_pair_sum, dirichlet, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases equal : x = y
  · simp [equal]
  · rw [← sq]
    calc
      _ = (δ * C.mass x * C.mass y) * (f.val x - f.val y) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower x y equal) (sq_nonneg _)

/-- The spectral gap of a two-state chain is the sum of the two flip probabilities. -/
theorem spectralGap_bool (P : ReversibleChain Bool) :
    P.spectralGap = ((P.flow false true / (P.mass false * P.mass true) : ℝ) : EReal) := by
  have pos : 0 < P.mass false * P.mass true := mul_pos (P.mass_pos _) (P.mass_pos _)
  apply le_antisymm
  · let f (x : Bool) : ℝ := if x then 1 else 0
    have var : P.variance f = P.mass false * P.mass true := by
      rw [P.variance_eq_pair_sum]
      simp only [f, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      ring
    have energy : P.dirichlet f f = P.flow false true := by
      simp only [f, dirichlet, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, P.flow_symm true false]
      ring
    let ratio (g : {g // 0 < P.variance g}) : EReal :=
      ((P.dirichlet g.val g.val / P.variance g.val : ℝ) : EReal)
    exact (iInf_le ratio ⟨f, var.symm ▸ pos⟩).trans_eq (by simp only [ratio, var, energy])
  · apply P.le_spectralGap_of_flow_lower_bound
    intro x y ne
    have value : P.flow false true / (P.mass false * P.mass true) * (P.mass false * P.mass true) =
        P.flow false true := div_mul_cancel₀ _ pos.ne'
    cases x <;> cases y
    · exact (ne rfl).elim
    · rw [mul_assoc, value]
    · rw [mul_assoc, mul_comm (P.mass true) (P.mass false), value, P.flow_symm true false]
    · exact (ne rfl).elim

/-- A nonconstant function preserved by every transition witnesses a zero gap. -/
theorem spectralGap_eq_zero_of_preserved (f : α → ℝ) {x y : α} (different : f x ≠ f y)
    (preserved : ∀ u v, f u ≠ f v → C.flow u v = 0) : C.spectralGap = 0 := by
  have var : 0 < C.variance f := by
    have witness : ∃ z, f z ≠ C.mean f := by
      by_cases center : f x = C.mean f
      · exact ⟨y, fun eq => different (center.trans eq.symm)⟩
      · exact ⟨x, center⟩
    obtain ⟨z, hz⟩ := witness
    exact Finset.sum_pos' (fun u _ => mul_nonneg (C.mass_pos u).le (sq_nonneg _))
      ⟨z, Finset.mem_univ _, mul_pos (C.mass_pos z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))⟩
  have energy : C.dirichlet f f = 0 := by
    have zero (u v : α) : C.flow u v * ((f u - f v) * (f u - f v)) = 0 := by
      by_cases eq : f u = f v
      · simp [eq]
      · rw [preserved u v eq, zero_mul]
    simp only [dirichlet, zero, Finset.sum_const_zero, zero_div]
  apply le_antisymm
  · let ratio (g : {g // 0 < C.variance g}) : EReal := ((C.dirichlet g.val g.val / C.variance g.val : ℝ) : EReal)
    refine (iInf_le ratio ⟨f, var⟩).trans_eq ?_
    simp only [ratio, energy, zero_div, EReal.coe_zero]
  · simpa only [EReal.coe_zero] using C.le_spectralGap_of_flow_lower_bound 0
      (fun u v _ => by simpa only [zero_mul] using C.flow_nonneg u v)

section Hitting

variable [DecidableEq α] (target : Finset α)

/-- Probability of staying outside the target through step `n`, including the start. -/
noncomputable def survival : ℕ → α → ℝ
  | 0, x => if x ∈ target then 0 else 1
  | n + 1, x => if x ∈ target then 0 else
      ∑ y ∈ targetᶜ, C.kernel x y * survival n y

theorem survival_eq_zero {x : α} (hx : x ∈ target) (n : ℕ) : C.survival target n x = 0 := by
  cases n <;> simp only [survival, ite_eq_left hx]

theorem survival_nonneg (n : ℕ) (x : α) : 0 ≤ C.survival target n x := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ target <;> simp [survival, hx]
  | succ n ih =>
    by_cases hx : x ∈ target
    · rw [C.survival_eq_zero target hx]
    · simp only [survival, ite_eq_right hx]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (C.kernel_nonneg x y) (ih y)

private theorem kernel_sum_compl_le (x : α) {δ : ℝ}
    (entry : δ ≤ ∑ y ∈ target, C.kernel x y) :
    ∑ y ∈ targetᶜ, C.kernel x y ≤ 1 - δ := by
  have split := Finset.sum_add_sum_compl target (C.kernel x)
  rw [C.kernel_sum] at split
  linarith

private theorem sum_kernel_mul_eq_compl (x : α) {f : α → ℝ}
    (zero_on : ∀ y ∈ target, f y = 0) :
    ∑ y, C.kernel x y * f y = ∑ y ∈ targetᶜ, C.kernel x y * f y := by
  rw [← Finset.sum_add_sum_compl target (fun y => C.kernel x y * f y),
    Finset.sum_eq_zero (fun y hy => by rw [zero_on y hy, mul_zero]), zero_add]

variable {δ : ℝ} (entry : ∀ x ∉ target, δ ≤ ∑ y ∈ target, C.kernel x y)

include entry in
/-- A uniform one-step probability of entering the target bounds survival geometrically. -/
theorem survival_le_pow (hδ : δ ≤ 1) (n : ℕ) (x : α) :
    C.survival target n x ≤ (1 - δ) ^ n := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ target <;> simp [survival, hx]
  | succ n ih =>
    by_cases hx : x ∈ target
    · rw [C.survival_eq_zero target hx]
      exact pow_nonneg (sub_nonneg.mpr hδ) _
    · simp only [survival, ite_eq_right hx, pow_succ, mul_comm ((1 - δ) ^ n)]
      calc
        _ ≤ ∑ y ∈ targetᶜ, C.kernel x y * (1 - δ) ^ n :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.kernel_nonneg x y)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (C.kernel_sum_compl_le target x (entry x hx))
            (pow_nonneg (sub_nonneg.mpr hδ) _)

include entry in
theorem summable_survival (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (x : α) :
    Summable (fun n => C.survival target n x) :=
  Summable.of_nonneg_of_le (fun n => C.survival_nonneg target n x)
    (fun n => C.survival_le_pow target entry hδ₁ n x)
    (summable_geometric_of_lt_one (sub_nonneg.mpr hδ₁) (by linarith))

/-- The tail sum for the expected number of steps until first entry. Its
finite-hitting interpretation uses summability, as proved under `entry`. -/
noncomputable def hittingTime (x : α) : ℝ := ∑' n, C.survival target n x

include entry in
theorem hittingTime_le (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (x : α) :
    C.hittingTime target x ≤ δ⁻¹ := by
  have geo := summable_geometric_of_lt_one (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ)
  unfold hittingTime
  calc
    _ ≤ ∑' n : ℕ, (1 - δ) ^ n := Summable.tsum_le_tsum
      (fun n => C.survival_le_pow target entry hδ₁ n x) (C.summable_survival target entry hδ hδ₁ x) geo
    _ = δ⁻¹ := by rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ), sub_sub_cancel]

include entry in
theorem hittingTime_isHittingSolution (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    C.IsHittingSolution (target : Set α) (C.hittingTime target) := by
  have zero_on : ∀ x ∈ target, C.hittingTime target x = 0 := fun x hx => by
    simp only [hittingTime, C.survival_eq_zero target hx, tsum_zero]
  refine ⟨zero_on, fun x hx => ?_⟩
  change x ∉ target at hx
  rw [C.sum_kernel_mul_eq_compl target x zero_on]
  conv_lhs => rw [hittingTime, (C.summable_survival target entry hδ hδ₁ x).tsum_eq_zero_add]
  simp only [survival, ite_eq_right hx]
  rw [Summable.tsum_finsetSum (fun y _ =>
    (C.summable_survival target entry hδ hδ₁ y).mul_left (C.kernel x y))]
  simp only [hittingTime, tsum_mul_left]

omit [DecidableEq α] in
include entry in
theorem hittingSolution_unique (hδ : 0 < δ) {f g : α → ℝ}
    (hf : C.IsHittingSolution (target : Set α) f)
    (hg : C.IsHittingSolution (target : Set α) g) : f = g := by
  classical
  funext x
  obtain ⟨m, _, maximal⟩ := Finset.exists_max_image Finset.univ (fun y => |f y - g y|)
    ⟨x, Finset.mem_univ x⟩
  have max_zero : |f m - g m| = 0 := by
    by_cases hm : m ∈ target
    · rw [hf.1 m hm, hg.1 m hm, sub_self, abs_zero]
    · have equation : f m - g m = ∑ y ∈ targetᶜ, C.kernel m y * (f y - g y) := by
        rw [hf.2 m hm, hg.2 m hm, C.sum_kernel_mul_eq_compl target m hf.1,
          C.sum_kernel_mul_eq_compl target m hg.1]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have estimate : |f m - g m| ≤ (1 - δ) * |f m - g m| := calc
        _ = |∑ y ∈ targetᶜ, C.kernel m y * (f y - g y)| := congrArg abs equation
        _ ≤ ∑ y ∈ targetᶜ, |C.kernel m y * (f y - g y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ targetᶜ, C.kernel m y * |f m - g m| := by
          apply Finset.sum_le_sum
          intro y _
          rw [abs_mul, abs_of_nonneg (C.kernel_nonneg m y)]
          exact mul_le_mul_of_nonneg_left (maximal y (Finset.mem_univ y)) (C.kernel_nonneg m y)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (C.kernel_sum_compl_le target m (entry m hm)) (abs_nonneg _)
      by_contra nonzero
      have positive := mul_pos hδ ((abs_nonneg (f m - g m)).lt_of_ne' nonzero)
      linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    ((maximal x (Finset.mem_univ x)).trans_eq max_zero) (abs_nonneg _)))

omit [DecidableEq α] in
/-- Finitely many positive target-entry probabilities give a uniform positive bound. -/
theorem exists_uniform_entry (access : ∀ x ∉ target, ∃ y ∈ target, 0 < C.kernel x y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∉ target, δ ≤ ∑ y ∈ target, C.kernel x y := by
  classical
  by_cases hasOutside : (targetᶜ).Nonempty
  · obtain ⟨m, hm, least⟩ := Finset.exists_min_image targetᶜ
      (fun x => ∑ y ∈ target, C.kernel x y) hasOutside
    obtain ⟨y, hy, positive⟩ := access m (Finset.mem_compl.mp hm)
    have split := Finset.sum_add_sum_compl target (C.kernel m)
    rw [C.kernel_sum] at split
    refine ⟨_, positive.trans_le (Finset.single_le_sum (fun z _ => C.kernel_nonneg m z) hy),
      ?_, fun x hx => least x (Finset.mem_compl.mpr hx)⟩
    linarith [Finset.sum_nonneg (s := targetᶜ) (fun z _ => C.kernel_nonneg m z)]
  · exact ⟨1, zero_lt_one, le_rfl, fun x hx => (hasOutside ⟨x, Finset.mem_compl.mpr hx⟩).elim⟩

omit [DecidableEq α] in
/-- One-step accessibility of the target suffices for a unique finite solution. -/
theorem existsUnique_hittingSolution_of_one_step (access : ∀ x ∉ target,
    ∃ y ∈ target, 0 < C.kernel x y) : ∃! f, C.IsHittingSolution (target : Set α) f := by
  classical
  obtain ⟨δ, positive, le_one, entry⟩ := C.exists_uniform_entry target access
  have solves := C.hittingTime_isHittingSolution target entry positive le_one
  exact ⟨C.hittingTime target, solves, fun _ h => C.hittingSolution_unique target entry positive h solves⟩

/-- A lower flow bound by a multiple of independent redraw flow gives a
first-hit bound from every start, using the stationary mass of the target. -/
theorem hittingTime_le_of_flow_lower_bound {δ : ℝ} (positive : 0 < δ) (le_one : δ ≤ 1)
    (nonempty : target.Nonempty)
    (lower : ∀ x y, x ≠ y → δ * C.mass x * C.mass y ≤ C.flow x y) (x : α) :
    C.hittingTime target x ≤ (δ * ∑ y ∈ target, C.mass y)⁻¹ := by
  let targetMass := ∑ y ∈ target, C.mass y
  obtain ⟨y, hy⟩ := nonempty
  have massPos : 0 < targetMass :=
    Finset.sum_pos' (fun z _ => (C.mass_pos z).le) ⟨y, hy, C.mass_pos y⟩
  have massLe : targetMass ≤ 1 := by
    rw [← C.mass_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => (C.mass_pos z).le)
  have entry : ∀ z ∉ target, δ * targetMass ≤ ∑ w ∈ target, C.kernel z w := by
    intro z hz
    unfold targetMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => (le_div_iff₀ (C.mass_pos z)).mpr ?_
    have diff : z ≠ w := fun h => hz (h.symm ▸ hw)
    calc
      _ = δ * C.mass z * C.mass w := by ring
      _ ≤ _ := lower z w diff
  exact C.hittingTime_le target entry (mul_pos positive massPos)
    ((mul_le_mul_of_nonneg_right le_one massPos.le).trans (by rwa [one_mul])) x

end Hitting
end Hstar.ReversibleChain
