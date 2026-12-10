module

public import Hstar.ForMathlib.MarkovQuotient
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# Metropolis reweighting and finite quotients

A nonnegative weight gives a chain on its positive support. Between distinct
states the new flow is the original flow multiplied by the smaller endpoint
weight and divided by the mean weight. The remaining probability holds in place.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β σ τ : Type*} [Fintype α] [Fintype β] [Fintype σ] [Fintype τ]

/-- Fill the unused flow of each row with holding probability. The supplied
symmetric flow may already contain diagonal mass. -/
noncomputable def fillDiagonal (p : α → ℝ) (flow : α → α → ℝ)
    (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1) (nonneg : ∀ x y, 0 ≤ flow x y)
    (symm : ∀ x y, flow x y = flow y x) (row : ∀ x, ∑ y, flow x y ≤ p x) :
    ReversibleChain α where
  mass := p
  flow x y := by classical exact flow x y + if x = y then p x - ∑ z, flow x z else 0
  mass_pos := hp
  mass_sum := total
  flow_nonneg x y := by
    classical
    apply add_nonneg (nonneg x y)
    split
    · exact sub_nonneg.mpr (row x)
    · exact le_rfl
  flow_symm x y := by
    classical
    by_cases h : x = y
    · subst y; rfl
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero, symm x y]
  flow_sum x := by
    classical
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

theorem fillDiagonal_flow_ne (p : α → ℝ) (flow : α → α → ℝ) (hp) (total) (nonneg) (symm) (row)
    {x y : α} (h : x ≠ y) :
    (fillDiagonal p flow hp total nonneg symm row).flow x y = flow x y := by
  simp only [fillDiagonal, ite_eq_right h, add_zero]

/-- Metropolis correction of a symmetric proposal with row sums at most one.
Unproposed and rejected probability is assigned to holding in place. -/
noncomputable def metropolis (p : α → ℝ) (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1)
    (proposal : α → α → ℝ) (nonneg : ∀ x y, 0 ≤ proposal x y)
    (symmetric : ∀ x y, proposal x y = proposal y x) (row : ∀ x, ∑ y, proposal x y ≤ 1) :
    ReversibleChain α :=
  fillDiagonal p (fun x y => min (p x) (p y) * proposal x y) hp total
    (by intro x y; exact mul_nonneg (le_min (hp x).le (hp y).le) (nonneg x y))
    (by intro x y; rw [min_comm, symmetric x y])
    (by
      intro x
      calc
        _ ≤ ∑ y, p x * proposal x y := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (min_le_left _ _) (nonneg x y)
        _ = p x * (∑ y, proposal x y) := (Finset.mul_sum _ _ _).symm
        _ ≤ p x * 1 := mul_le_mul_of_nonneg_left (row x) (hp x).le
        _ = p x := mul_one _)

theorem metropolis_flow_ne (p : α → ℝ) (hp) (total) (proposal : α → α → ℝ) (nonneg) (symm) (row)
    {x y : α} (h : x ≠ y) :
    (metropolis p hp total proposal nonneg symm row).flow x y = min (p x) (p y) * proposal x y :=
  fillDiagonal_flow_ne _ _ _ _ _ _ _ h

/-- The masses and the flows off the diagonal determine the chain. -/
theorem ext_of_flow_ne {C D : ReversibleChain α} (mass : C.mass = D.mass)
    (step : ∀ x y, x ≠ y → C.flow x y = D.flow x y) : C = D := by
  apply ReversibleChain.ext mass
  funext x y
  by_cases h : x = y
  · subst y
    have rows : (∑ z, C.flow x z) = ∑ z, D.flow x z := by rw [C.flow_sum, D.flow_sum, mass]
    classical
    rw [← Finset.sum_erase_add _ (C.flow x) (Finset.mem_univ x),
      ← Finset.sum_erase_add _ (D.flow x) (Finset.mem_univ x)] at rows
    have off : ∑ z ∈ Finset.univ.erase x, C.flow x z = ∑ z ∈ Finset.univ.erase x, D.flow x z :=
      Finset.sum_congr rfl fun z hz => step x z (Ne.symm (Finset.mem_erase.mp hz).1)
    rwa [off, add_left_cancel_iff] at rows
  · exact step x y h

private theorem sum_embedding_le (i : σ ↪ α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, f (i x) ≤ ∑ x, f x := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

private theorem sum_embedding_eq (i : σ ↪ α) (f : α → ℝ) (zero : ∀ x ∉ Set.range i, f x = 0) :
    ∑ x, f (i x) = ∑ x, f x := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => zero x fun ⟨y, hy⟩ =>
    hx (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy⟩)

variable (C : ReversibleChain α)

/-- Metropolis reweighting, with `i` enumerating exactly the positive support. -/
noncomputable def reweightOn (w : α → ℝ) (i : σ ↪ α) (hw : ∀ x, 0 ≤ w x)
    (support : ∀ x, 0 < w x ↔ x ∈ Set.range i) (hz : 0 < C.mean w) : ReversibleChain σ :=
  fillDiagonal (fun x => C.mass (i x) * w (i x) / C.mean w)
    (fun x y => C.flow (i x) (i y) * min (w (i x)) (w (i y)) / C.mean w)
    (by intro x; exact div_pos (mul_pos (C.mass_pos _) ((support _).mpr ⟨x, rfl⟩)) hz)
    (by
      rw [← Finset.sum_div, sum_embedding_eq i (fun x => C.mass x * w x)]
      · exact div_self hz.ne'
      · intro x hx
        rw [le_antisymm (le_of_not_gt fun h => hx ((support x).mp h)) (hw x), mul_zero])
    (by intro x y; exact div_nonneg (mul_nonneg (C.flow_nonneg _ _) (le_min (hw _) (hw _))) hz.le)
    (by intro x y; rw [C.flow_symm (i x) (i y), min_comm])
    (by
      intro x
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hz.le
      calc
        _ ≤ ∑ y, C.flow (i x) (i y) * w (i x) := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (C.flow_nonneg _ _)
        _ = (∑ y, C.flow (i x) (i y)) * w (i x) := Finset.sum_mul _ _ _ |>.symm
        _ ≤ _ := by
          rw [← C.flow_sum (i x)]
          exact mul_le_mul_of_nonneg_right (sum_embedding_le i _ (C.flow_nonneg _)) (hw _))

theorem reweightOn_mass (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) (x : σ) :
    (C.reweightOn w i hw support hz).mass x = C.mass (i x) * w (i x) / C.mean w := rfl

theorem reweightOn_flow_ne (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) {x y : σ} (h : x ≠ y) :
    (C.reweightOn w i hw support hz).flow x y =
      C.flow (i x) (i y) * min (w (i x)) (w (i y)) / C.mean w :=
  fillDiagonal_flow_ne _ _ _ _ _ _ _ h

/-- On the positive support the off-diagonal kernel is the old proposal
times the Metropolis acceptance probability. -/
theorem reweightOn_kernel_ne (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) {x y : σ} (h : x ≠ y) :
    (C.reweightOn w i hw support hz).kernel x y =
      C.kernel (i x) (i y) * min 1 (w (i y) / w (i x)) := by
  have hx := (support (i x)).mpr ⟨x, rfl⟩
  rw [kernel, C.reweightOn_flow_ne _ _ _ _ _ h, C.reweightOn_mass, div_div_div_cancel_right₀ hz.ne']
  calc
    _ = C.kernel (i x) (i y) * (min (w (i x)) (w (i y)) / w (i x)) := by
      rw [kernel, div_mul_div_comm]
    _ = _ := by rw [← min_div_div_right hx.le, div_self hx.ne']

/-- A lower bound by independent-redraw flow survives reweighting with
coefficient multiplied by the mean weight divided by a weight upper bound. -/
theorem reweightOn_flow_lower_bound (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) {M δ : ℝ}
    (hM : 0 < M) (upper : ∀ x, w x ≤ M) (lower : ∀ x y, x ≠ y →
      δ * C.mass x * C.mass y ≤ C.flow x y) (x y : σ) (h : x ≠ y) :
    (δ * C.mean w / M) * (C.reweightOn w i hw support hz).mass x *
      (C.reweightOn w i hw support hz).mass y ≤ (C.reweightOn w i hw support hz).flow x y := by
  rw [C.reweightOn_mass, C.reweightOn_mass, C.reweightOn_flow_ne _ _ _ _ _ h]
  have weight_le : w (i x) * w (i y) / M ≤ min (w (i x)) (w (i y)) :=
    le_min ((div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left (upper _) (hw _)))
      ((div_le_iff₀ hM).mpr (by
        rw [mul_comm (w (i x))]
        exact mul_le_mul_of_nonneg_left (upper _) (hw _)))
  calc
    _ = (δ * C.mass (i x) * C.mass (i y) * (w (i x) * w (i y) / M)) / C.mean w := by
      field_simp [hM.ne', hz.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (lower _ _ (i.injective.ne h)) weight_le
      (div_nonneg (mul_nonneg (hw _) (hw _)) hM.le) (C.flow_nonneg _ _)) hz.le

omit [Fintype β] [Fintype τ] in
private theorem sumFiber_support (q : α → β) (i : σ ↪ α) (j : τ ↪ β) (r : σ → τ)
    (comm : ∀ x, q (i x) = j (r x)) {a : τ} (full : ∀ x, q x = j a → x ∈ Set.range i)
    (f : α → ℝ) : sumFiber r (fun x => f (i x)) a = sumFiber q f (j a) := by
  classical
  unfold sumFiber
  rw [← Finset.sum_map]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (comm y).trans (congrArg j hy)
  · intro h
    obtain ⟨y, rfl⟩ := full x h
    exact ⟨y, j.injective ((comm y).symm.trans h), rfl⟩

/-- Metropolis correction commutes with projection for weights constant in
each fiber. The embeddings describe the positive supports, so the same
statement covers hard tests and strictly positive weights. -/
theorem quotient_reweightOn (q : α → β) (hq : Function.Surjective q) (w : β → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 < (C.quotient q hq).mean w)
    (i : σ ↪ α) (j : τ ↪ β) (r : σ → τ) (hr : Function.Surjective r)
    (hi : ∀ x, 0 < w (q x) ↔ x ∈ Set.range i) (hj : ∀ x, 0 < w x ↔ x ∈ Set.range j)
    (comm : ∀ x, q (i x) = j (r x)) :
    (C.reweightOn (w ∘ q) i (fun x => hw (q x)) hi (C.quotient_mean q hq w ▸ hz)).quotient r hr =
      (C.quotient q hq).reweightOn w j hw hj hz := by
  classical
  have normalizer := C.quotient_mean q hq w
  have rawPos : 0 < C.mean (w ∘ q) := normalizer ▸ hz
  have full (a : τ) (x : α) (hx : q x = j a) : x ∈ Set.range i :=
    (hi x).mp (hx ▸ (hj (j a)).mpr ⟨a, rfl⟩)
  apply ext_of_flow_ne
  · funext a
    change sumFiber r (fun x => C.mass (i x) * w (q (i x)) / C.mean (w ∘ q)) a = _
    rw [sumFiber_support q i j r comm (full a) (fun x => C.mass x * w (q x) / C.mean (w ∘ q))]
    rw [reweightOn_mass, normalizer]
    change _ = sumFiber q C.mass (j a) * w (j a) / C.mean (w ∘ q)
    simp only [sumFiber, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · intro a b hab
    have apart (x y : σ) (hx : r x = a) (hy : r y = b) : x ≠ y :=
      fun h => hab (hx.symm.trans (h ▸ hy))
    let f (x y : α) := C.flow x y * min (w (q x)) (w (q y)) / C.mean (w ∘ q)
    change sumFiber r (fun x => sumFiber r (fun y =>
      (C.reweightOn (w ∘ q) i (fun x => hw (q x)) hi rawPos).flow x y) b) a = _
    have replace : sumFiber r (fun x => sumFiber r (fun y =>
        (C.reweightOn (w ∘ q) i (fun x => hw (q x)) hi rawPos).flow x y) b) a =
        sumFiber r (fun x => sumFiber r (fun y => f (i x) (i y)) b) a := by
      unfold sumFiber
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
        C.reweightOn_flow_ne _ _ _ _ _ (apart x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    rw [replace]
    have inner (x : σ) := sumFiber_support q i j r comm (full b) (fun y => f (i x) y)
    simp_rw [inner]
    rw [sumFiber_support q i j r comm (full a) (fun x => sumFiber q (f x) (j b))]
    rw [(C.quotient q hq).reweightOn_flow_ne w j hw hj hz hab, normalizer]
    change _ = sumFiber q (fun x => sumFiber q (C.flow x) (j b)) (j a) *
      min (w (j a)) (w (j b)) / C.mean (w ∘ q)
    simp only [f, sumFiber, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]

private theorem mean_pos (w : α → ℝ) (hw : ∀ x, 0 < w x) : 0 < C.mean w := by
  have nonempty : (Finset.univ : Finset α).Nonempty := by
    by_contra empty
    have total := C.mass_sum
    rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at total
    exact zero_ne_one total
  exact Finset.sum_pos (fun x _ => mul_pos (C.mass_pos x) (hw x)) nonempty

/-- Reweight by a strictly positive likelihood without changing the state type. -/
noncomputable def reweight (w : α → ℝ) (hw : ∀ x, 0 < w x) : ReversibleChain α :=
  C.reweightOn w (Function.Embedding.refl α) (fun x => (hw x).le)
    (fun x => iff_of_true (hw x) ⟨x, rfl⟩) (by exact C.mean_pos w hw)

theorem quotient_reweight (q : α → β) (hq : Function.Surjective q) (w : β → ℝ) (hw : ∀ x, 0 < w x) :
    (C.reweight (w ∘ q) (fun x => hw (q x))).quotient q hq = (C.quotient q hq).reweight w hw :=
  C.quotient_reweightOn q hq w (fun x => (hw x).le) ((C.quotient q hq).mean_pos w hw)
    (Function.Embedding.refl α) (Function.Embedding.refl β) q hq
    (fun x => iff_of_true (hw (q x)) ⟨x, rfl⟩) (fun x => iff_of_true (hw x) ⟨x, rfl⟩) (fun _ => rfl)

/-- A real loss gives likelihood proportional to the exponential of its negative. -/
noncomputable def tilt (loss : α → ℝ) : ReversibleChain α :=
  C.reweight (fun x => Real.exp (-loss x)) (by intro x; exact Real.exp_pos _)

theorem quotient_tilt (q : α → β) (hq : Function.Surjective q) (loss : β → ℝ) :
    (C.tilt (loss ∘ q)).quotient q hq = (C.quotient q hq).tilt loss :=
  C.quotient_reweight q hq (fun x => Real.exp (-loss x)) (fun _ => Real.exp_pos _)

/-- The zero-one likelihood of passing a test. -/
noncomputable def testWeight (passing : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ passing then 1 else 0

omit [Fintype α] in
private theorem testWeight_nonneg (passing : Set α) (x : α) : 0 ≤ testWeight passing x := by
  classical
  by_cases h : x ∈ passing <;> simp [testWeight, h]

omit [Fintype α] in
private theorem testWeight_support (passing : Set α) (x : α) :
    0 < testWeight passing x ↔ x ∈ Set.range (Function.Embedding.subtype (· ∈ passing)) := by
  classical
  constructor
  · intro h
    have xmem : x ∈ passing := by by_contra! hn; simp [testWeight, hn] at h
    exact ⟨⟨x, xmem⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    simp [testWeight, x.property]

private theorem mean_testWeight_pos (passing : Set α) (nonempty : passing.Nonempty) :
    0 < C.mean (testWeight passing) := by
  classical
  obtain ⟨x, hx⟩ := nonempty
  apply Finset.sum_pos' (fun y _ => mul_nonneg (C.mass_pos y).le (testWeight_nonneg passing y))
  exact ⟨x, Finset.mem_univ _, by simpa [testWeight, hx] using C.mass_pos x⟩

/-- Reject proposed exits, then use the stationary law conditional on passing. -/
noncomputable def condition (passing : Set α) [Fintype passing] (nonempty : passing.Nonempty) :
    ReversibleChain passing :=
  C.reweightOn (testWeight passing) (Function.Embedding.subtype (· ∈ passing))
    (by exact testWeight_nonneg passing) (by exact testWeight_support passing)
    (by exact C.mean_testWeight_pos passing nonempty)

theorem condition_kernel_ne (passing : Set α) [Fintype passing] (nonempty : passing.Nonempty)
    {x y : passing} (h : x ≠ y) : (C.condition passing nonempty).kernel x y = C.kernel x.val y.val := by
  classical
  rw [condition, kernel, C.reweightOn_flow_ne _ _ _ _ _ h, C.reweightOn_mass]
  have tx : testWeight passing x.val = 1 := by simp [testWeight, x.property]
  have ty : testWeight passing y.val = 1 := by simp [testWeight, y.property]
  simp only [Function.Embedding.subtype_apply, tx, ty, min_self, mul_one]
  rw [div_div_div_cancel_right₀ (C.mean_testWeight_pos passing nonempty).ne']
  rfl

/-- Restriction of a surjection to the preimage of a passing set. -/
def passingMap (q : α → β) (passing : Set β) (x : q ⁻¹' passing) : passing := ⟨q x, x.property⟩

omit [Fintype α] [Fintype β] in
theorem passingMap_surjective (q : α → β) (hq : Function.Surjective q) (passing : Set β) :
    Function.Surjective (passingMap q passing) := by
  intro a
  obtain ⟨x, hx⟩ := hq a.val
  exact ⟨⟨x, show q x ∈ passing by rw [hx]; exact a.property⟩, Subtype.ext hx⟩

theorem quotient_condition (q : α → β) (hq : Function.Surjective q) (passing : Set β)
    [Fintype passing] [Fintype (q ⁻¹' passing : Set α)] (nonempty : passing.Nonempty) :
    (C.condition (q ⁻¹' passing) (nonempty.preimage hq)).quotient (passingMap q passing)
      (passingMap_surjective q hq passing) = (C.quotient q hq).condition passing nonempty :=
  C.quotient_reweightOn q hq (testWeight passing) (testWeight_nonneg passing)
    ((C.quotient q hq).mean_testWeight_pos passing nonempty)
    (Function.Embedding.subtype (· ∈ q ⁻¹' passing)) (Function.Embedding.subtype (· ∈ passing))
    (passingMap q passing) (passingMap_surjective q hq passing)
    (testWeight_support (q ⁻¹' passing)) (testWeight_support passing) (fun _ => rfl)

theorem condition_flow_lower_bound (passing : Set α) [Fintype passing] (nonempty : passing.Nonempty)
    (δ : ℝ) (lower : ∀ x y, x ≠ y → δ * C.mass x * C.mass y ≤ C.flow x y)
    (x y : passing) (h : x ≠ y) :
    (δ * C.mean (testWeight passing)) * (C.condition passing nonempty).mass x *
      (C.condition passing nonempty).mass y ≤ (C.condition passing nonempty).flow x y := by
  have upper (z : α) : testWeight passing z ≤ 1 := by
    classical
    by_cases h : z ∈ passing <;> simp [testWeight, h]
  simpa only [condition, div_one] using C.reweightOn_flow_lower_bound (testWeight passing)
    (Function.Embedding.subtype (· ∈ passing)) (testWeight_nonneg passing) (testWeight_support passing)
    (C.mean_testWeight_pos passing nonempty) zero_lt_one upper lower x y h

end Hstar.ReversibleChain
