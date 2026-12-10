module

public import Hstar.ForMathlib.MarkovConstants
import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovHitting
import Hstar.ForMathlib.MarkovProduct
import Mathlib.Algebra.BigOperators.Field

/-!
# Metropolis and Barker reweighting of finite chains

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

/-- Use a symmetric edge weight bounded by both endpoint weights and assign
the remaining probability to holding in place. -/
noncomputable def reweightOnWith (edgeWeight : ℝ → ℝ → ℝ)
    (edgeNonneg : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ edgeWeight a b)
    (edgeSymm : ∀ a b, edgeWeight a b = edgeWeight b a)
    (edgeLe : ∀ a b, 0 ≤ a → 0 ≤ b → edgeWeight a b ≤ a)
    (w : α → ℝ) (i : σ ↪ α) (hw : ∀ x, 0 ≤ w x)
    (support : ∀ x, 0 < w x ↔ x ∈ Set.range i) (hz : 0 < C.mean w) : ReversibleChain σ :=
  fillDiagonal (fun x => C.mass (i x) * w (i x) / C.mean w)
    (fun x y => C.flow (i x) (i y) * edgeWeight (w (i x)) (w (i y)) / C.mean w)
    (by intro x; exact div_pos (mul_pos (C.mass_pos _) ((support _).mpr ⟨x, rfl⟩)) hz)
    (by
      rw [← Finset.sum_div, sum_embedding_eq i (fun x => C.mass x * w x)]
      · exact div_self hz.ne'
      · intro x hx
        rw [le_antisymm (le_of_not_gt fun h => hx ((support x).mp h)) (hw x), mul_zero])
    (by intro x y; exact div_nonneg (mul_nonneg (C.flow_nonneg _ _) (edgeNonneg _ _ (hw _) (hw _))) hz.le)
    (by intro x y; rw [C.flow_symm (i x) (i y), edgeSymm])
    (by
      intro x
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hz.le
      calc
        _ ≤ ∑ y, C.flow (i x) (i y) * w (i x) := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (edgeLe _ _ (hw _) (hw _)) (C.flow_nonneg _ _)
        _ = (∑ y, C.flow (i x) (i y)) * w (i x) := Finset.sum_mul _ _ _ |>.symm
        _ ≤ _ := by
          rw [← C.flow_sum (i x)]
          exact mul_le_mul_of_nonneg_right (sum_embedding_le i _ (C.flow_nonneg _)) (hw _))

private theorem reweightOnWith_flow_ne (edgeWeight : ℝ → ℝ → ℝ) (edgeNonneg) (edgeSymm) (edgeLe)
    (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) {x y : σ} (h : x ≠ y) :
    (C.reweightOnWith edgeWeight edgeNonneg edgeSymm edgeLe w i hw support hz).flow x y =
      C.flow (i x) (i y) * edgeWeight (w (i x)) (w (i y)) / C.mean w :=
  fillDiagonal_flow_ne _ _ _ _ _ _ _ h

/-- Metropolis reweighting, with `i` enumerating exactly the positive support. -/
noncomputable def reweightOn (w : α → ℝ) (i : σ ↪ α) (hw : ∀ x, 0 ≤ w x)
    (support : ∀ x, 0 < w x ↔ x ∈ Set.range i) (hz : 0 < C.mean w) : ReversibleChain σ :=
  C.reweightOnWith min (fun _ _ => le_min) min_comm (fun a b _ _ => min_le_left a b) w i hw support hz

theorem reweightOn_mass (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) (x : σ) :
    (C.reweightOn w i hw support hz).mass x = C.mass (i x) * w (i x) / C.mean w := rfl

theorem reweightOn_flow_ne (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz) {x y : σ} (h : x ≠ y) :
    (C.reweightOn w i hw support hz).flow x y =
      C.flow (i x) (i y) * min (w (i x)) (w (i y)) / C.mean w :=
  C.reweightOnWith_flow_ne _ _ _ _ _ _ _ _ _ h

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

private theorem quotient_reweightOnWith (edgeWeight : ℝ → ℝ → ℝ)
    (edgeNonneg : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ edgeWeight a b)
    (edgeSymm : ∀ a b, edgeWeight a b = edgeWeight b a)
    (edgeLe : ∀ a b, 0 ≤ a → 0 ≤ b → edgeWeight a b ≤ a) (q : α → β) (hq : Function.Surjective q) (w : β → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 < (C.quotient q hq).mean w)
    (i : σ ↪ α) (j : τ ↪ β) (r : σ → τ) (hr : Function.Surjective r)
    (hi : ∀ x, 0 < w (q x) ↔ x ∈ Set.range i) (hj : ∀ x, 0 < w x ↔ x ∈ Set.range j)
    (comm : ∀ x, q (i x) = j (r x)) :
    (C.reweightOnWith edgeWeight edgeNonneg edgeSymm edgeLe (w ∘ q) i (fun x => hw (q x)) hi (C.quotient_mean q hq w ▸ hz)).quotient r hr =
      (C.quotient q hq).reweightOnWith edgeWeight edgeNonneg edgeSymm edgeLe w j hw hj hz := by
  classical
  have normalizer := C.quotient_mean q hq w
  have rawPos : 0 < C.mean (w ∘ q) := normalizer ▸ hz
  have full (a : τ) (x : α) (hx : q x = j a) : x ∈ Set.range i :=
    (hi x).mp (hx ▸ (hj (j a)).mpr ⟨a, rfl⟩)
  apply ext_of_flow_ne
  · funext a
    change sumFiber r (fun x => C.mass (i x) * w (q (i x)) / C.mean (w ∘ q)) a = _
    rw [sumFiber_support q i j r comm (full a) (fun x => C.mass x * w (q x) / C.mean (w ∘ q))]
    change _ = (C.quotient q hq).mass (j a) * w (j a) / (C.quotient q hq).mean w
    rw [normalizer]
    change _ = sumFiber q C.mass (j a) * w (j a) / C.mean (w ∘ q)
    simp only [sumFiber, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · intro a b hab
    have apart (x y : σ) (hx : r x = a) (hy : r y = b) : x ≠ y :=
      fun h => hab (hx.symm.trans (h ▸ hy))
    let f (x y : α) := C.flow x y * edgeWeight (w (q x)) (w (q y)) / C.mean (w ∘ q)
    change sumFiber r (fun x => sumFiber r (fun y =>
      (C.reweightOnWith edgeWeight edgeNonneg edgeSymm edgeLe (w ∘ q) i (fun x => hw (q x)) hi rawPos).flow x y) b) a = _
    have replace : sumFiber r (fun x => sumFiber r (fun y =>
        (C.reweightOnWith edgeWeight edgeNonneg edgeSymm edgeLe (w ∘ q) i (fun x => hw (q x)) hi rawPos).flow x y) b) a =
        sumFiber r (fun x => sumFiber r (fun y => f (i x) (i y)) b) a := by
      unfold sumFiber
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
        C.reweightOnWith_flow_ne _ _ _ _ _ _ _ _ _ (apart x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    rw [replace]
    have inner (x : σ) := sumFiber_support q i j r comm (full b) (fun y => f (i x) y)
    simp_rw [inner]
    rw [sumFiber_support q i j r comm (full a) (fun x => sumFiber q (f x) (j b))]
    rw [(C.quotient q hq).reweightOnWith_flow_ne edgeWeight edgeNonneg edgeSymm edgeLe w j hw hj hz hab, normalizer]
    change _ = sumFiber q (fun x => sumFiber q (C.flow x) (j b)) (j a) *
      edgeWeight (w (j a)) (w (j b)) / C.mean (w ∘ q)
    simp only [f, sumFiber, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]

/-- Metropolis correction commutes with projection for weights constant in
each fiber. The embeddings describe the positive supports, so the same
statement covers hard tests and strictly positive weights. -/
theorem quotient_reweightOn (q : α → β) (hq : Function.Surjective q) (w : β → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 < (C.quotient q hq).mean w)
    (i : σ ↪ α) (j : τ ↪ β) (r : σ → τ) (hr : Function.Surjective r)
    (hi : ∀ x, 0 < w (q x) ↔ x ∈ Set.range i) (hj : ∀ x, 0 < w x ↔ x ∈ Set.range j)
    (comm : ∀ x, q (i x) = j (r x)) :
    (C.reweightOn (w ∘ q) i (fun x => hw (q x)) hi (C.quotient_mean q hq w ▸ hz)).quotient r hr =
      (C.quotient q hq).reweightOn w j hw hj hz :=
  C.quotient_reweightOnWith min (fun _ _ => le_min) min_comm (fun a b _ _ => min_le_left a b)
    q hq w hw hz i j r hr hi hj comm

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

private theorem mean_const (r : ℝ) : C.mean (fun _ => r) = r := by
  rw [mean, ← Finset.sum_mul, C.mass_sum, one_mul]

private theorem mean_le_of_mass_le (D : ReversibleChain α) {b : ℝ}
    (mass : ∀ x, D.mass x ≤ b * C.mass x) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    D.mean g ≤ b * C.mean g := by
  simp only [mean, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (mass x) (hg x)

theorem mean_sq_sub_eq_variance_add (f : α → ℝ) (t : ℝ) :
    C.mean (fun x => (f x - t) ^ 2) = C.variance f + (C.mean f - t) ^ 2 := by
  have expand (x : α) : (f x - t) ^ 2 = (f x ^ 2 - (2 * t) * f x) - (-t ^ 2) := by ring
  simp only [expand, mean_sub, mean_scale, mean_const, variance_eq_moment]
  ring

private theorem variance_le_of_mass_le (D : ReversibleChain α) {b : ℝ}
    (mass : ∀ x, D.mass x ≤ b * C.mass x) (f : α → ℝ) :
    D.variance f ≤ b * C.variance f := by
  calc
    D.variance f ≤ D.mean (fun x => (f x - C.mean f) ^ 2) := by
      rw [D.mean_sq_sub_eq_variance_add]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ b * C.variance f := C.mean_le_of_mass_le D mass _ (fun x => sq_nonneg _)

/-- The nonnegative cost in the variational representation of entropy. -/
private noncomputable def entropyCost (t u : ℝ) : ℝ :=
  u * Real.log u - Real.log t * u - u + t

private theorem entropyCost_nonneg {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ entropyCost t u := by
  rcases hu.eq_or_lt with rfl | hu
  · simpa [entropyCost] using ht.le
  · have bound := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hu)) hu.le
    rw [Real.log_div ht.ne' hu.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne', mul_one] at bound
    unfold entropyCost
    linarith [show u * (Real.log t - Real.log u) = Real.log t * u - u * Real.log u by ring]

private theorem mean_entropyCost (t : ℝ) (f : α → ℝ) :
    C.mean (fun x => entropyCost t (f x ^ 2)) =
      C.entropy f + entropyCost t (C.mean (fun x => f x ^ 2)) := by
  simp only [entropyCost, entropy, ← sub_neg_eq_add (_ - _) t, mean_sub, mean_scale, mean_const]
  ring

private theorem entropy_le_of_mass_le (D : ReversibleChain α) {b : ℝ}
    (mass : ∀ x, D.mass x ≤ b * C.mass x) (f : α → ℝ) :
    D.entropy f ≤ b * C.entropy f := by
  let g (x : α) := f x ^ 2
  have nonneg (P : ReversibleChain α) : 0 ≤ P.mean g :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.mass_pos x).le (sq_nonneg _)
  rcases (nonneg C).eq_or_lt with hz | hz
  · have zero (x : α) : f x = 0 := by
      have bound : C.mass x * g x ≤ C.mean g := Finset.single_le_sum
        (fun y _ => mul_nonneg (C.mass_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
      rw [← hz] at bound
      by_contra hn
      exact (not_lt_of_ge bound) (mul_pos (C.mass_pos x) (sq_pos_of_ne_zero hn))
    simp [entropy, mean_const, zero]
  · calc
      D.entropy f ≤ D.mean (fun x => entropyCost (C.mean g) (g x)) := by
        rw [D.mean_entropyCost]
        exact le_add_of_nonneg_right (entropyCost_nonneg hz (nonneg D))
      _ ≤ b * C.mean (fun x => entropyCost (C.mean g) (g x)) :=
        C.mean_le_of_mass_le D mass _ (fun x => entropyCost_nonneg hz (sq_nonneg _))
      _ = b * C.entropy f := by
        rw [C.mean_entropyCost]
        simp [entropyCost, g, mul_comm]

private theorem reweight_mass_le (w : α → ℝ) (hw : ∀ x, 0 < w x) {M : ℝ}
    (upper : ∀ x, w x ≤ M) (x : α) : (C.reweight w hw).mass x ≤ (M / C.mean w) * C.mass x := by
  change C.mass x * w x / C.mean w ≤ _
  rw [mul_comm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (upper x) (C.mass_pos x).le)
    (C.mean_pos w hw).le

private theorem reweight_dirichlet_ge (w : α → ℝ) (hw : ∀ x, 0 < w x) {m : ℝ}
    (lower : ∀ x, m ≤ w x) (f : α → ℝ) :
    (m / C.mean w) * C.dirichlet f f ≤ (C.reweight w hw).dirichlet f f := by
  apply C.dirichlet_compare_of_flow
  intro x y h
  rw [reweight, C.reweightOn_flow_ne _ _ _ _ _ h, div_mul_eq_mul_div, mul_comm m]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_min (lower x) (lower y)) (C.flow_nonneg x y)) (C.mean_pos w hw).le

private theorem reweight_ratioInf_le (w : α → ℝ) (hw : ∀ x, 0 < w x) {m M : ℝ}
    (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) (A B : (α → ℝ) → ℝ)
    (denom : ∀ f, B f ≤ (M / C.mean w) * A f) :
    ((m / M : ℝ) : EReal) * (⨅ f : {f // 0 < A f}, ((C.dirichlet f f / A f : ℝ) : EReal)) ≤
      ⨅ f : {f // 0 < B f}, (((C.reweight w hw).dirichlet f f / B f : ℝ) : EReal) := by
  have hM : 0 < M := (C.mean_pos w hw).trans_le
    (by simpa only [mean_const] using C.mean_mono upper)
  have hb := div_pos hM (C.mean_pos w hw)
  refine le_iInf fun f => ?_
  have hA := pos_of_mul_pos_right (f.property.trans_le (denom f)) hb.le
  have hbase := iInf_le (fun g : {g // 0 < A g} => ((C.dirichlet g g / A g : ℝ) : EReal)) ⟨f, hA⟩
  refine (mul_le_mul_of_nonneg_left hbase (EReal.coe_nonneg.mpr (div_nonneg hm.le hM.le))).trans ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  calc
    _ = ((m / C.mean w) * C.dirichlet f f) / ((M / C.mean w) * A f) := by
      rw [← div_mul_div_comm, div_div_div_cancel_right₀ (C.mean_pos w hw).ne']
    _ ≤ ((m / C.mean w) * C.dirichlet f f) / B f :=
      div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg hm.le (C.mean_pos w hw).le) (C.dirichlet_nonneg f)) f.property (denom f)
    _ ≤ _ := div_le_div_of_nonneg_right (C.reweight_dirichlet_ge w hw lower f) f.property.le

/-- Bounded positive likelihood decreases the spectral gap by at most the
ratio of the upper and lower weights. -/
theorem spectralGap_reweight (w : α → ℝ) (hw : ∀ x, 0 < w x) {m M : ℝ}
    (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.spectralGap ≤ (C.reweight w hw).spectralGap :=
  C.reweight_ratioInf_le w hw hm lower upper _ _
    (C.variance_le_of_mass_le _ (C.reweight_mass_le w hw upper))

/-- The finite Holley–Stroock lower bound for Metropolis likelihood reweighting. -/
theorem logSobolevConst_reweight (w : α → ℝ) (hw : ∀ x, 0 < w x) {m M : ℝ}
    (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.logSobolevConst ≤ (C.reweight w hw).logSobolevConst :=
  C.reweight_ratioInf_le w hw hm lower upper _ _
    (C.entropy_le_of_mass_le _ (C.reweight_mass_le w hw upper))

private theorem quotient_reweight_eq_reweightOn (w : α → ℝ) (i : σ ↪ α) (hw : ∀ x, 0 < w x)
    (support : ∀ x, 0 < w x ↔ x ∈ Set.range i) (hz : 0 < C.mean w) :
    ∃ (q : α → σ) (hq : Function.Surjective q),
      (C.reweight w hw).quotient q hq = C.reweightOn w i (fun x => (hw x).le) support hz := by
  classical
  let e : σ ≃ α := Equiv.ofBijective i ⟨i.injective, fun x => (support x).mp (hw x)⟩
  have fiber (f : α → ℝ) (a : α) : sumFiber id f a = f a := by
    unfold sumFiber
    apply Finset.sum_eq_single a
    · intro x hx hne
      exact (hne (Finset.mem_filter.mp hx).2).elim
    · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
  have base : C.quotient id Function.surjective_id = C := by
    apply ReversibleChain.ext
    · funext x
      change sumFiber id C.mass x = _
      exact fiber _ _
    · funext x y
      change sumFiber id (fun z => sumFiber id (C.flow z) y) x = _
      simp only [fiber]
  have quotientPos : 0 < (C.quotient id Function.surjective_id).mean w := by rwa [base]
  have eq := C.quotient_reweightOn id Function.surjective_id w (fun x => (hw x).le)
    quotientPos (Function.Embedding.refl α) i e.symm e.symm.surjective
    (fun x => iff_of_true (hw x) ⟨x, rfl⟩) support (fun x => (e.apply_symm_apply x).symm)
  have congr (D : ReversibleChain α) (hD : D = C) (hp : 0 < D.mean w) :
      D.reweightOn w i (fun x => (hw x).le) support hp =
        C.reweightOn w i (fun x => (hw x).le) support hz := by
    subst D
    rfl
  exact ⟨e.symm, e.symm.surjective, eq.trans (congr _ base quotientPos)⟩

/-- The bounded likelihood spectral-gap estimate for any enumeration of the support. -/
theorem spectralGap_reweightOn (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz)
    {m M : ℝ} (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.spectralGap ≤ (C.reweightOn w i hw support hz).spectralGap := by
  have pos (x : α) := hm.trans_le (lower x)
  obtain ⟨q, hq, eq⟩ := C.quotient_reweight_eq_reweightOn w i pos support hz
  rw [← eq]
  exact (C.spectralGap_reweight w pos hm lower upper).trans ((C.reweight w pos).spectralGap_le_quotient q hq)

/-- The bounded likelihood log-Sobolev estimate for any enumeration of the support. -/
theorem logSobolevConst_reweightOn (w : α → ℝ) (i : σ ↪ α) (hw) (support) (hz)
    {m M : ℝ} (hm : 0 < m) (lower : ∀ x, m ≤ w x) (upper : ∀ x, w x ≤ M) :
    ((m / M : ℝ) : EReal) * C.logSobolevConst ≤ (C.reweightOn w i hw support hz).logSobolevConst := by
  have pos (x : α) := hm.trans_le (lower x)
  obtain ⟨q, hq, eq⟩ := C.quotient_reweight_eq_reweightOn w i pos support hz
  rw [← eq]
  exact (C.logSobolevConst_reweight w pos hm lower upper).trans
    ((C.reweight w pos).logSobolevConst_le_quotient q hq)

omit [Fintype α] in
/-- Barker's acceptance probability times the source weight. -/
noncomputable def barkerWeight (a b : ℝ) : ℝ := a * b / (a + b)

private theorem barkerWeight_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ barkerWeight a b := div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

private theorem barkerWeight_symm (a b : ℝ) : barkerWeight a b = barkerWeight b a := by
  rw [barkerWeight, barkerWeight, mul_comm a b, add_comm a b]

private theorem barkerWeight_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : barkerWeight a b ≤ a := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · simp only [barkerWeight, ← hz, div_zero]
    exact ha
  · apply (div_le_iff₀ hz).mpr
    calc
      a * b ≤ a * (a + b) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) ha

private theorem min_le_two_barkerWeight (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ 2 * barkerWeight a b := by
  rw [barkerWeight, ← mul_div_assoc]
  apply (le_div_iff₀ (add_pos ha hb)).mpr
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]
  · rw [min_eq_right hba]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hba)]

/-- Barker reweighting with the same stationary law as Metropolis reweighting. -/
noncomputable def barker (w : α → ℝ) (hw : ∀ x, 0 < w x) : ReversibleChain α :=
  C.reweightOnWith barkerWeight (by exact barkerWeight_nonneg) (by exact barkerWeight_symm)
    (by exact barkerWeight_le)
    w (Function.Embedding.refl α) (fun x => (hw x).le)
    (fun x => iff_of_true (hw x) ⟨x, rfl⟩) (by exact C.mean_pos w hw)

theorem barker_mass (w : α → ℝ) (hw : ∀ x, 0 < w x) (x : α) :
    (C.barker w hw).mass x = (C.reweight w hw).mass x := rfl

theorem barker_flow_ne (w : α → ℝ) (hw : ∀ x, 0 < w x) {x y : α} (h : x ≠ y) :
    (C.barker w hw).flow x y = C.flow x y * barkerWeight (w x) (w y) / C.mean w :=
  C.reweightOnWith_flow_ne _ _ _ _ _ _ _ _ _ h

theorem quotient_barker (q : α → β) (hq : Function.Surjective q) (w : β → ℝ) (hw : ∀ x, 0 < w x) :
    (C.barker (w ∘ q) (fun x => hw (q x))).quotient q hq = (C.quotient q hq).barker w hw :=
  C.quotient_reweightOnWith barkerWeight barkerWeight_nonneg barkerWeight_symm barkerWeight_le
    q hq w (fun x => (hw x).le) ((C.quotient q hq).mean_pos w hw)
    (Function.Embedding.refl α) (Function.Embedding.refl β) q hq
    (fun x => iff_of_true (hw (q x)) ⟨x, rfl⟩) (fun x => iff_of_true (hw x) ⟨x, rfl⟩) (fun _ => rfl)

/-- In the off-diagonal ordering of Peskun, Barker flow is between half of
Metropolis flow and Metropolis flow. The two chains have equal masses. -/
theorem barker_flow_compare (w : α → ℝ) (hw : ∀ x, 0 < w x) {x y : α} (h : x ≠ y) :
    (C.barker w hw).flow x y ≤ (C.reweight w hw).flow x y ∧
      (C.reweight w hw).flow x y ≤ 2 * (C.barker w hw).flow x y := by
  rw [C.barker_flow_ne w hw h, reweight, C.reweightOn_flow_ne _ _ _ _ _ h]
  change C.flow x y * barkerWeight (w x) (w y) / C.mean w ≤
    C.flow x y * min (w x) (w y) / C.mean w ∧
    C.flow x y * min (w x) (w y) / C.mean w ≤ 2 * (C.flow x y * barkerWeight (w x) (w y) / C.mean w)
  have hz := (C.mean_pos w hw).le
  constructor
  · apply div_le_div_of_nonneg_right _ hz
    apply mul_le_mul_of_nonneg_left _ (C.flow_nonneg x y)
    exact le_min (barkerWeight_le _ _ (hw x).le (hw y).le)
      (barkerWeight_symm _ _ ▸ barkerWeight_le _ _ (hw y).le (hw x).le)
  · rw [← mul_div_assoc, mul_left_comm 2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_two_barkerWeight _ _ (hw x) (hw y)) (C.flow_nonneg x y)) hz

theorem barker_dirichlet_compare (w : α → ℝ) (hw : ∀ x, 0 < w x) (f : α → ℝ) :
    (C.barker w hw).dirichlet f f ≤ (C.reweight w hw).dirichlet f f ∧
      (C.reweight w hw).dirichlet f f ≤ 2 * (C.barker w hw).dirichlet f f := by
  constructor
  · simpa only [one_mul] using
      (C.barker w hw).dirichlet_compare_of_flow (C.reweight w hw) 1
        (fun _ _ h => by simpa only [one_mul] using (C.barker_flow_compare w hw h).1) f
  · have lower := (C.reweight w hw).dirichlet_compare_of_flow (C.barker w hw) (1 / 2)
        (fun _ _ h => by linarith [(C.barker_flow_compare w hw h).2]) f
    linarith

/-- Multiply the original proposal by the square root of the likelihood ratio. -/
noncomputable def sqrtProposalScore (w : α → ℝ) (x y : α) : ℝ :=
  C.kernel x y * Real.sqrt (w y / w x)

/-- Normalize the square-root scores separately in each row. -/
noncomputable def sqrtProposal (w : α → ℝ) (x y : α) : ℝ :=
  C.sqrtProposalScore w x y / ∑ z, C.sqrtProposalScore w x z

theorem sqrtProposal_nonneg (w : α → ℝ) (x y : α) : 0 ≤ C.sqrtProposal w x y :=
  div_nonneg (mul_nonneg (C.kernel_nonneg _ _) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun z _ => mul_nonneg (C.kernel_nonneg x z) (Real.sqrt_nonneg _))

theorem sqrtProposal_sum (w : α → ℝ) (hw : ∀ x, 0 < w x) (x : α) : ∑ y, C.sqrtProposal w x y = 1 := by
  have edge : ∃ y, 0 < C.kernel x y := by
    by_contra! h
    have zero (y : α) : C.kernel x y = 0 := le_antisymm (h y) (C.kernel_nonneg _ _)
    simpa only [zero, Finset.sum_const_zero, zero_ne_one] using C.kernel_sum x
  obtain ⟨y, hy⟩ := edge
  have pos : 0 < ∑ z, C.sqrtProposalScore w x z :=
    Finset.sum_pos' (fun z _ => mul_nonneg (C.kernel_nonneg _ _) (Real.sqrt_nonneg _))
      ⟨y, Finset.mem_univ _, mul_pos hy (Real.sqrt_pos_of_pos (div_pos (hw y) (hw x)))⟩
  simp only [sqrtProposal, ← Finset.sum_div, div_self pos.ne']

/-- Use the row-normalized square-root proposal with the Metropolis–Hastings
acceptance rule for the same stationary law as Metropolis reweighting. -/
noncomputable def sqrtMetropolisHastings (w : α → ℝ) (hw : ∀ x, 0 < w x) : ReversibleChain α :=
  let p := (C.reweight w hw).mass
  fillDiagonal p (fun x y => min (p x * C.sqrtProposal w x y) (p y * C.sqrtProposal w y x))
    (C.reweight w hw).mass_pos (C.reweight w hw).mass_sum
    (by
      intro x y
      exact le_min (mul_nonneg ((C.reweight w hw).mass_pos x).le (C.sqrtProposal_nonneg w x y))
        (mul_nonneg ((C.reweight w hw).mass_pos y).le (C.sqrtProposal_nonneg w y x)))
    (by intro _ _; exact min_comm _ _)
    (by
      intro x
      calc
        _ ≤ ∑ y, p x * C.sqrtProposal w x y := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = p x := by rw [← Finset.mul_sum, C.sqrtProposal_sum w hw, mul_one])

theorem sqrtMetropolisHastings_flow_ne (w : α → ℝ) (hw : ∀ x, 0 < w x) {x y : α} (h : x ≠ y) :
    (C.sqrtMetropolisHastings w hw).flow x y =
      min ((C.reweight w hw).mass x * C.sqrtProposal w x y)
        ((C.reweight w hw).mass y * C.sqrtProposal w y x) := by
  simp only [sqrtMetropolisHastings, fillDiagonal, ite_eq_right h, add_zero]

/-- A real loss gives likelihood proportional to the exponential of its negative. -/
noncomputable def tilt (loss : α → ℝ) : ReversibleChain α :=
  C.reweight (fun x => Real.exp (-loss x)) (by intro x; exact Real.exp_pos _)

/-- A bounded loss preserves both variational constants up to the exponential
of the negative length of its bounding interval. -/
theorem tilt_constants (loss : α → ℝ) {lo hi : ℝ}
    (lower : ∀ x, lo ≤ loss x) (upper : ∀ x, loss x ≤ hi) :
    (Real.exp (lo - hi) : EReal) * C.spectralGap ≤ (C.tilt loss).spectralGap ∧
      (Real.exp (lo - hi) : EReal) * C.logSobolevConst ≤ (C.tilt loss).logSobolevConst := by
  have factor : Real.exp (-hi) / Real.exp (-lo) = Real.exp (lo - hi) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have low (x : α) := Real.exp_le_exp.mpr (neg_le_neg (upper x))
  have high (x : α) := Real.exp_le_exp.mpr (neg_le_neg (lower x))
  constructor
  · simpa only [factor, tilt] using
      C.spectralGap_reweight _ (fun _ => Real.exp_pos _) (Real.exp_pos _) low high
  · simpa only [factor, tilt] using
      C.logSobolevConst_reweight _ (fun _ => Real.exp_pos _) (Real.exp_pos _) low high

theorem quotient_tilt (q : α → β) (hq : Function.Surjective q) (loss : β → ℝ) :
    (C.tilt (loss ∘ q)).quotient q hq = (C.quotient q hq).tilt loss :=
  C.quotient_reweight q hq (fun x => Real.exp (-loss x)) (fun _ => Real.exp_pos _)

/-- The zero-one likelihood of passing a test. -/
noncomputable def testWeight (passing : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ passing then 1 else 0

omit [Fintype α] in
theorem testWeight_nonneg (passing : Set α) (x : α) : 0 ≤ testWeight passing x := by
  classical
  by_cases h : x ∈ passing <;> simp [testWeight, h]

omit [Fintype α] in
theorem testWeight_support (passing : Set α) (x : α) :
    0 < testWeight passing x ↔ x ∈ Set.range (Function.Embedding.subtype (· ∈ passing)) := by
  classical
  constructor
  · intro h
    have xmem : x ∈ passing := by by_contra! hn; simp [testWeight, hn] at h
    exact ⟨⟨x, xmem⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    simp [testWeight, x.property]

theorem mean_testWeight_pos (passing : Set α) (nonempty : passing.Nonempty) :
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
