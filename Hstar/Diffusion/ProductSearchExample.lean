module

public import Hstar.ForMathlib.MarkovSearch
public import Hstar.ForMathlib.MarkovProduct
public import Hstar.ForMathlib.MarkovTilt

/-!
# Independent restart versus a retained coordinate update

Freeze the test coordinate to a selected state. Global redraw attempts to
pass the test again, whereas a move in the free coordinate preserves it.
The hitting times in this model are exact.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α) (D : ReversibleChain β)

/-- Draw the next state from the stationary law independently of the start. -/
def redraw : ReversibleChain α where
  mass := C.mass
  mass_pos := C.mass_pos
  mass_sum := C.mass_sum
  flow x y := C.mass x * C.mass y
  flow_nonneg x y := mul_nonneg (C.mass_pos x).le (C.mass_pos y).le
  flow_symm x y := mul_comm _ _
  flow_sum x := by rw [← Finset.mul_sum, C.mass_sum, mul_one]

theorem redraw_kernel (x y : α) : C.redraw.kernel x y = C.mass y := by
  change (C.mass x * C.mass y) / C.mass x = C.mass y
  rw [mul_comm, mul_div_cancel_right₀ _ (C.mass_pos x).ne']

omit [Fintype α] [Fintype β] in
def fixedSecondEmbedding (b : β) : α ↪ α × β :=
  ⟨fun a => (a, b), fun _ _ h => congrArg Prod.fst h⟩

omit [Fintype α] [Fintype β] in
private theorem mem_fixedSecond_range (b : β) (x : α × β) :
    x ∈ Set.range (fixedSecondEmbedding (α := α) b) ↔ x.2 = b := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨x.1, Prod.ext rfl h.symm⟩

/-- Keep only the states with the prescribed second coordinate and hold on
proposed exits. States on the resulting slice are indexed by their first coordinate. -/
noncomputable def fixedSecond [Nonempty α] (P : ReversibleChain (α × β)) (b : β) : ReversibleChain α :=
  P.reweightOn (testWeight {x | x.2 = b}) (fixedSecondEmbedding b)
    (testWeight_nonneg _) (by
      intro x
      rw [mem_fixedSecond_range]
      classical
      by_cases h : x.2 = b <;> simp [testWeight, h])
    (by obtain ⟨a⟩ := (inferInstance : Nonempty α); exact P.mean_testWeight_pos _ ⟨(a, b), rfl⟩)

theorem fixedSecond_kernel_ne [Nonempty α] (P : ReversibleChain (α × β)) (b : β) {a a' : α}
    (different : a ≠ a') : (fixedSecond P b).kernel a a' = P.kernel (a, b) (a', b) := by
  rw [fixedSecond, P.reweightOn_kernel_ne _ _ _ _ _ different]
  have one (x : α) : testWeight {y : α × β | y.2 = b} (x, b) = 1 := by simp [testWeight]
  change P.kernel (a, b) (a', b) * min 1
    (testWeight {y : α × β | y.2 = b} (a', b) / testWeight {y : α × β | y.2 = b} (a, b)) = _
  simp only [one, div_one, min_self, mul_one]

/-- The conditional mass of the first coordinate is unchanged by fixing
the second coordinate of a product. -/
theorem fixedSecond_coordinateProduct_mass [Nonempty α] {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (b : β) (a : α) : (fixedSecond (C.coordinateProduct D t ht ht₁) b).mass a = C.mass a := by
  classical
  rw [fixedSecond, reweightOn_mass]
  have weight (x : α × β) : testWeight {x | x.2 = b} x = if x.2 = b then 1 else 0 := by
    simp only [testWeight, Set.mem_ofPred_eq]
  change C.mass a * D.mass b * testWeight {x : α × β | x.2 = b} (a, b) /
    (C.coordinateProduct D t ht ht₁).mean (testWeight {x : α × β | x.2 = b}) = _
  rw [C.coordinateProduct_mean D ht ht₁]
  simp only [weight, ite_true, mul_one, mean, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ← Finset.sum_mul, C.mass_sum, one_mul, mul_div_cancel_right₀ _ (D.mass_pos b).ne']

/-- On a fixed second coordinate, a redraw of the first coordinate gives
the complete-graph flow multiplied by its selection probability. -/
theorem fixedSecond_redraw_coordinateProduct_flow_ne [Nonempty α] {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (b : β) {a a' : α} (different : a ≠ a') :
    (fixedSecond (C.redraw.coordinateProduct D t ht ht₁) b).flow a a' = t * (C.mass a * C.mass a') := by
  let sliced := fixedSecond (C.redraw.coordinateProduct D t ht ht₁) b
  change sliced.flow a a' = _
  rw [← sliced.mass_mul_kernel, show sliced.mass a = C.mass a from
      C.redraw.fixedSecond_coordinateProduct_mass D ht ht₁ b a,
    show sliced.kernel a a' = _ from fixedSecond_kernel_ne _ _ different, kernel]
  classical
  simp only [coordinateProduct, redraw, ite_eq_right different, ite_true, mul_zero, add_zero]
  field_simp [(C.mass_pos a).ne', (D.mass_pos b).ne']

section Hitting

variable [DecidableEq α]

/-- A constant target-entry probability gives an exact geometric mean time. -/
theorem hittingTime_eq_inv_of_constant_entry (target : Finset α) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (entry : ∀ x ∉ target, ∑ y ∈ target, C.kernel x y = r) {x : α} (hx : x ∉ target) :
    C.hittingTime target x = r⁻¹ := by
  have rest (y : α) (hy : y ∉ target) : ∑ z ∈ targetᶜ, C.kernel y z = 1 - r := by
    have row := Finset.sum_add_sum_compl target (C.kernel y)
    rw [C.kernel_sum, entry y hy] at row
    linarith
  have exactTail (n : ℕ) (y : α) (hy : y ∉ target) : C.survival target n y = (1 - r) ^ n := by
    induction n generalizing y with
    | zero => simp [survival, hy]
    | succ n ih =>
      simp only [survival, ite_eq_right hy, pow_succ']
      calc
        _ = ∑ z ∈ targetᶜ, C.kernel y z * (1 - r) ^ n :=
          Finset.sum_congr rfl fun z hz => by rw [ih z (Finset.mem_compl.mp hz)]
        _ = _ := by rw [← Finset.sum_mul, rest y hy]
  simp only [hittingTime, funext fun n => exactTail n x hx,
    tsum_geometric_of_lt_one (sub_nonneg.mpr hr₁) (sub_lt_self 1 hr), sub_sub_cancel]

omit [DecidableEq α] in
private theorem targetMass_bounds (target : Finset α) (nonempty : target.Nonempty) :
    0 < (∑ y ∈ target, C.mass y) ∧ (∑ y ∈ target, C.mass y) ≤ 1 := by
  refine ⟨Finset.sum_pos (fun x _ => C.mass_pos x) nonempty, ?_⟩
  rw [← C.mass_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (C.mass_pos x).le)

/-- Fixing the second coordinate of a product law exposes the cost of
independently redrawing it. The free coordinate is itself refreshed in
both chains, and `t` is its selection probability in the coordinate walk. -/
theorem fixedSecond_redraw_vs_coordinate_hitting [Nonempty α] {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (b : β) (target : Finset α) (nonempty : target.Nonempty) (x : α) (hx : x ∉ target) :
    let m := ∑ y ∈ target, C.mass y
    (fixedSecond (C.coordinateProduct D t ht.le ht₁).redraw b).hittingTime target x = (D.mass b * m)⁻¹ ∧
    (fixedSecond (C.redraw.coordinateProduct D t ht.le ht₁) b).hittingTime target x = (t * m)⁻¹ := by
  intro m
  have ⟨mpos, mle⟩ := C.targetMass_bounds target nonempty
  have ble : D.mass b ≤ 1 := by
    rw [← D.mass_sum]
    exact Finset.single_le_sum (fun y _ => (D.mass_pos y).le) (Finset.mem_univ b)
  have rate (z : ℝ) (hz : z ≤ 1) : z * m ≤ 1 :=
    (mul_le_mul_of_nonneg_right hz mpos.le).trans (by simpa only [one_mul] using mle)
  refine ⟨?_, ?_⟩
  · apply hittingTime_eq_inv_of_constant_entry _ _ (mul_pos (D.mass_pos b) mpos)
      (rate _ ble) _ hx
    intro a ha
    change (∑ y ∈ target, _) = D.mass b * ∑ y ∈ target, C.mass y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have diff : a ≠ y := fun h => ha (h.symm ▸ hy)
    rw [fixedSecond_kernel_ne _ _ diff, redraw_kernel]
    exact mul_comm _ _
  · apply hittingTime_eq_inv_of_constant_entry _ _ (mul_pos ht mpos) (rate _ ht₁) _ hx
    intro a ha
    change (∑ y ∈ target, _) = t * ∑ y ∈ target, C.mass y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have diff : a ≠ y := fun h => ha (h.symm ▸ hy)
    rw [fixedSecond_kernel_ne _ _ diff, kernel]
    classical
    simp only [coordinateProduct, redraw, ite_eq_right diff, ite_true, mul_zero, add_zero]
    field_simp [(C.mass_pos a).ne', (D.mass_pos b).ne']

end Hitting
end Hstar.ReversibleChain

namespace Hstar.Diffusion

open ReversibleChain

/-- The chain on a fair bit that redraws the bit at each step. -/
noncomputable def fairBit : ReversibleChain Bool :=
  ReversibleChain.ofKernel (fun _ => 1 / 2) (fun _ _ => 1 / 2)
    (by intro; norm_num) (by norm_num) (by intros; norm_num) (by intro; norm_num) (by intros; rfl)

/-- The vector in which all `n + 1` tests pass. -/
def allPassing : (n : ℕ) → ProductState (fun _ => Bool) n
  | 0 => true
  | n + 1 => (true, allPassing n)

theorem allPassing_mass (n : ℕ) : (uniformProduct (fun _ => fairBit) n).mass (allPassing n) =
    (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [uniformProduct, allPassing, fairBit, ofKernel]
  | succ n ih =>
    change (1 / 2 : ℝ) * (uniformProduct (fun _ => fairBit) n).mass (allPassing n) = _
    rw [ih, pow_succ' (1 / 2 : ℝ) (n + 1)]

/-- With `n + 1` fair tests already passed, finding success on the free bit
takes `2^(n+2)` steps on average under global redraw and `2(n+2)` under
uniform coordinate updates. -/
theorem fair_test_retention_times (n : ℕ) :
    let tests := uniformProduct (fun _ => fairBit) n
    let retained := allPassing n
    let t := (1 : ℝ) / (n + 2)
    let ht : 0 < t := by positivity
    let ht₁ : t ≤ 1 := coordinateWeight_le_one n
    (fixedSecond (fairBit.coordinateProduct tests t ht.le ht₁).redraw retained).hittingTime {true} false =
      (2 : ℝ) ^ (n + 2) ∧
    (fixedSecond (fairBit.redraw.coordinateProduct tests t ht.le ht₁) retained).hittingTime {true} false =
      2 * (n + 2 : ℝ) := by
  intro tests retained t ht ht₁
  obtain ⟨global, coord⟩ := fairBit.fixedSecond_redraw_vs_coordinate_hitting tests ht ht₁
    retained {true} ⟨true, by simp⟩ false (by decide)
  have mass : (∑ y ∈ ({true} : Finset Bool), fairBit.mass y) = 1 / 2 := by
    simp only [Finset.sum_singleton, fairBit, ofKernel]
  have testsMass : tests.mass retained = (1 / 2 : ℝ) ^ (n + 1) := allPassing_mass n
  rw [mass, testsMass, ← pow_succ, ← inv_pow] at global
  rw [mass] at coord
  refine ⟨global.trans (by norm_num), coord.trans ?_⟩
  dsimp [t]
  rw [mul_inv, inv_div, inv_div, div_one, div_one, mul_comm]

end Hstar.Diffusion
