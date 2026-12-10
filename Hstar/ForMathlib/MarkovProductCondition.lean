module

public import Hstar.ForMathlib.MarkovProduct
public import Hstar.ForMathlib.MarkovTilt

/-!
# Product tests and product chains

Metropolis reweighting by a product of coordinate weights preserves a
random-coordinate chain, with the same coordinate selection probabilities.
Indicator weights give conditioning on a rectangular set.
-/

@[expose] public section

namespace Hstar.ReversibleChain

variable {α β σ τ : Type*} [Fintype α] [Fintype β] [Fintype σ] [Fintype τ]
  (C : ReversibleChain α) (D : ReversibleChain β) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)

theorem coordinateProduct_mean_mul (u : α → ℝ) (v : β → ℝ) :
    (C.coordinateProduct D t ht ht₁).mean (fun x => u x.1 * v x.2) = C.mean u * D.mean v := by
  rw [C.coordinateProduct_mean D ht ht₁]
  simp_rw [D.mean_scale]
  simpa only [mul_comm (D.mean v)] using C.mean_scale (D.mean v) u

omit [Fintype α] [Fintype β] [Fintype σ] [Fintype τ] in
theorem weight_product_support (i : σ ↪ α) (j : τ ↪ β) {u : α → ℝ} {v : β → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (si : ∀ x, 0 < u x ↔ x ∈ Set.range i) (sj : ∀ y, 0 < v y ↔ y ∈ Set.range j)
    (p : α × β) : 0 < u p.1 * v p.2 ↔ p ∈ Set.range (i.prodMap j) := by
  constructor
  · intro h
    have hu' : 0 < u p.1 := by
      refine (hu p.1).lt_of_ne' fun eq => ?_
      rw [eq, zero_mul] at h
      exact lt_irrefl 0 h
    have hv' : 0 < v p.2 := by
      refine (hv p.2).lt_of_ne' fun eq => ?_
      rw [eq, mul_zero] at h
      exact lt_irrefl 0 h
    obtain ⟨a, ha⟩ := (si p.1).mp hu'
    obtain ⟨b, hb⟩ := (sj p.2).mp hv'
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact mul_pos ((si (i x)).mpr ⟨x, rfl⟩) ((sj (j y)).mpr ⟨y, rfl⟩)

/-- Reweighting by a product of coordinate weights commutes with taking the
product chain. A zero weight discards the corresponding states. -/
theorem reweightOn_coordinateProduct (i : σ ↪ α) (j : τ ↪ β) (u : α → ℝ) (v : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (si : ∀ x, 0 < u x ↔ x ∈ Set.range i) (sj : ∀ x, 0 < v x ↔ x ∈ Set.range j)
    (zu : 0 < C.mean u) (zv : 0 < D.mean v) :
    (C.coordinateProduct D t ht ht₁).reweightOn (fun p => u p.1 * v p.2) (i.prodMap j)
        (fun p => mul_nonneg (hu p.1) (hv p.2)) (weight_product_support i j hu hv si sj)
        (by rw [C.coordinateProduct_mean_mul D ht ht₁]; exact mul_pos zu zv) =
      (C.reweightOn u i hu si zu).coordinateProduct (D.reweightOn v j hv sj zv) t ht ht₁ := by
  classical
  apply ext_of_flow_ne
  · funext x
    rw [reweightOn_mass, C.coordinateProduct_mean_mul D ht ht₁]
    change (C.mass (i x.1) * D.mass (j x.2)) * (u (i x.1) * v (j x.2)) /
        (C.mean u * D.mean v) = _
    simp only [coordinateProduct, reweightOn_mass]
    rw [div_mul_div_comm]
    congr 1
    ring
  · rintro ⟨a, b⟩ ⟨a', b'⟩ diff
    rw [reweightOn_flow_ne _ _ _ _ _ _ diff, C.coordinateProduct_mean_mul D ht ht₁]
    by_cases ha : a = a'
    · subst a'
      have hb : b ≠ b' := fun h => diff (Prod.ext rfl h)
      simp only [coordinateProduct, Function.Embedding.coe_prodMap, Prod.map_apply,
        ite_eq_right hb, ite_eq_right (j.injective.ne hb), ite_true, mul_zero, zero_add,
        reweightOn_mass, D.reweightOn_flow_ne v j hv sj zv hb, ← mul_min_of_nonneg _ _ (hu (i a))]
      field_simp [zu.ne', zv.ne']
    · by_cases hb : b = b'
      · subst b'
        simp only [coordinateProduct, Function.Embedding.coe_prodMap, Prod.map_apply,
          ite_eq_right ha, ite_eq_right (i.injective.ne ha), ite_true, mul_zero, add_zero,
          reweightOn_mass, C.reweightOn_flow_ne u i hu si zu ha, ← min_mul_of_nonneg _ _ (hv (j b))]
        field_simp [zu.ne', zv.ne']
      · simp only [coordinateProduct, Function.Embedding.coe_prodMap, Prod.map_apply,
          ite_eq_right ha, ite_eq_right hb, ite_eq_right (i.injective.ne ha),
          ite_eq_right (j.injective.ne hb), mul_zero, zero_mul, add_zero, zero_div]

/-- Conditioning on passing in both coordinates, with the retained states
represented as pairs of passing states. -/
noncomputable def conditionRectangle (U : Set α) (V : Set β) [Fintype U] [Fintype V]
    (hU : U.Nonempty) (hV : V.Nonempty) : ReversibleChain (U × V) :=
  (C.coordinateProduct D t ht ht₁).reweightOn
    (fun p => testWeight U p.1 * testWeight V p.2)
    ((Function.Embedding.subtype (· ∈ U)).prodMap (Function.Embedding.subtype (· ∈ V)))
    (by intro p; exact mul_nonneg (testWeight_nonneg U p.1) (testWeight_nonneg V p.2))
    (weight_product_support _ _ (testWeight_nonneg U) (testWeight_nonneg V)
      (testWeight_support U) (testWeight_support V))
    (by rw [C.coordinateProduct_mean_mul D ht ht₁]; exact
      mul_pos (C.mean_testWeight_pos U hU) (D.mean_testWeight_pos V hV))

theorem conditionRectangle_eq (U : Set α) (V : Set β) [Fintype U] [Fintype V]
    (hU : U.Nonempty) (hV : V.Nonempty) :
    C.conditionRectangle D ht ht₁ U V hU hV =
      (C.condition U hU).coordinateProduct (D.condition V hV) t ht ht₁ :=
  C.reweightOn_coordinateProduct D ht ht₁ _ _ _ _ (testWeight_nonneg U) (testWeight_nonneg V)
    (testWeight_support U) (testWeight_support V) (C.mean_testWeight_pos U hU) (D.mean_testWeight_pos V hV)

end Hstar.ReversibleChain
