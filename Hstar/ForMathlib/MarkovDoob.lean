module

public import Hstar.ForMathlib.MarkovResistance
public import Hstar.ForMathlib.MarkovTilt
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite Doob transforms and committor energy

A nonnegative potential transforms the transitions on its positive support.
Harmonic rows have the exact Doob transition formula. At a superharmonic
boundary the unused probability is assigned to holding, giving a reversible
chain that agrees with the conditioned transitions up to the boundary.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β σ τ : Type*} [Fintype α] [Fintype β] [Fintype σ] [Fintype τ]
variable (C : ReversibleChain α)

/-- The one-step average of the potential is at most the potential on its positive support. -/
def IsSuperharmonicOnSupport (h : α → ℝ) : Prop :=
  ∀ x, 0 < h x → (∑ y, C.kernel x y * h y) ≤ h x

/-- A committor in the unit interval is superharmonic wherever it is positive. -/
theorem IsEquilibrium.superharmonicOnSupport {A B : Set α} {h : α → ℝ}
    (eq : C.IsEquilibrium A B h) (upper : ∀ x, h x ≤ 1) : C.IsSuperharmonicOnSupport h := by
  intro x hx
  by_cases ha : x ∈ A
  · rw [eq.1.1 x ha, ← C.kernel_sum x]
    exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (C.kernel_nonneg x y) (upper y)
  · have hb : x ∉ B := fun hb => hx.ne' (eq.1.2 x hb)
    exact le_of_eq (eq.2 x (fun hx => hx.elim ha hb)).symm

/-- Normalization constant for the Doob stationary law. -/
noncomputable def doobNormalizer (h : α → ℝ) : ℝ := C.mean (fun x => h x ^ 2)

theorem doobNormalizer_pos (h : α → ℝ) (pos : ∃ x, 0 < h x) : 0 < C.doobNormalizer h := by
  obtain ⟨x, hx⟩ := pos
  exact Finset.sum_pos' (fun y _ => mul_nonneg (C.mass_pos y).le (sq_nonneg (h y)))
    ⟨x, Finset.mem_univ _, mul_pos (C.mass_pos x) (sq_pos_of_pos hx)⟩

private theorem doob_sum_support (h : α → ℝ) (i : σ ↪ α) (hn : ∀ x, 0 ≤ h x)
    (support : ∀ x, 0 < h x ↔ x ∈ Set.range i) (f : α → ℝ) :
    (∑ y, f (i y) * h (i y)) = ∑ y, f y * h y := by
  apply sum_embedding_eq i (fun x => f x * h x)
  intro y hy
  rw [le_antisymm (le_of_not_gt fun p => hy ((support y).mp p)) (hn y), mul_zero]

private theorem doob_proposed_flow_row (h : α → ℝ) (i : σ ↪ α) (hn : ∀ x, 0 ≤ h x)
    (support : ∀ x, 0 < h x ↔ x ∈ Set.range i) (x : σ) :
    (∑ y, C.flow (i x) (i y) * (h (i x) * h (i y)) / C.doobNormalizer h) =
      (C.mass (i x) * h (i x)) * (∑ y, C.kernel (i x) y * h y) / C.doobNormalizer h := by
  rw [← Finset.sum_div]
  congr 1
  have sum := doob_sum_support h i hn support (fun y => C.flow (i x) y * h (i x))
  simp only [mul_assoc] at sum
  rw [sum]
  have expand (y : α) : C.flow (i x) y * (h (i x) * h y) =
      (C.mass (i x) * h (i x)) * (C.kernel (i x) y * h y) := by
    rw [← C.mass_mul_kernel]
    ring
  simp only [expand, ← Finset.mul_sum]

/-- The Doob chain on the positive support of a nonnegative potential.
The stationary mass is proportional to the old mass times the square of
the potential. Superharmonicity supplies the holding probability. -/
noncomputable def doobOn (h : α → ℝ) (i : σ ↪ α) (hn : ∀ x, 0 ≤ h x)
    (support : ∀ x, 0 < h x ↔ x ∈ Set.range i) (hz : 0 < C.doobNormalizer h)
    (super : C.IsSuperharmonicOnSupport h) : ReversibleChain σ :=
  fillDiagonal (fun x => C.mass (i x) * h (i x) ^ 2 / C.doobNormalizer h)
    (fun x y => C.flow (i x) (i y) * (h (i x) * h (i y)) / C.doobNormalizer h)
    (by
      intro x
      exact div_pos (mul_pos (C.mass_pos _) (sq_pos_of_pos ((support _).mpr ⟨x, rfl⟩))) hz)
    (by
      rw [← Finset.sum_div]
      have sum := doob_sum_support h i hn support (fun x => C.mass x * h x)
      simp only [mul_assoc, ← sq] at sum
      rw [sum]
      exact div_self hz.ne')
    (by intro x y; exact div_nonneg (mul_nonneg (C.flow_nonneg _ _) (mul_nonneg (hn _) (hn _))) hz.le)
    (by intro x y; rw [C.flow_symm (i x) (i y), mul_comm (h (i x))])
    (by
      intro x
      rw [C.doob_proposed_flow_row h i hn support x, sq, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (super _ ((support _).mpr ⟨x, rfl⟩))
          (mul_nonneg (C.mass_pos _).le (hn _))) hz.le)

theorem doobOn_mass (h : α → ℝ) (i : σ ↪ α) (hn) (support) (hz) (super) (x : σ) :
    (C.doobOn h i hn support hz super).mass x = C.mass (i x) * h (i x) ^ 2 / C.doobNormalizer h := rfl

theorem doobOn_flow_ne (h : α → ℝ) (i : σ ↪ α) (hn) (support) (hz) (super)
    {x y : σ} (hne : x ≠ y) :
    (C.doobOn h i hn support hz super).flow x y =
      C.flow (i x) (i y) * (h (i x) * h (i y)) / C.doobNormalizer h := by
  simp only [doobOn, fillDiagonal, ite_eq_right hne, add_zero]

private theorem doobOn_proposed_flow_div_mass (h : α → ℝ) (i : σ ↪ α) (hn) (support) (hz) (super)
    (x y : σ) :
    C.flow (i x) (i y) * (h (i x) * h (i y)) / C.doobNormalizer h /
        (C.doobOn h i hn support hz super).mass x =
      C.kernel (i x) (i y) * (h (i y) / h (i x)) := by
  have hx : 0 < h (i x) := (support _).mpr ⟨x, rfl⟩
  rw [C.doobOn_mass, div_div_div_cancel_right₀ hz.ne', kernel]
  field_simp [hx.ne', (C.mass_pos (i x)).ne']

/-- At a harmonic state the Doob transition formula holds for every destination,
including the original holding transition. -/
theorem doobOn_kernel_of_harmonic (h : α → ℝ) (i : σ ↪ α) (hn) (support) (hz) (super)
    (x y : σ) (harmonic : h (i x) = ∑ z, C.kernel (i x) z * h z) :
    (C.doobOn h i hn support hz super).kernel x y = C.kernel (i x) (i y) * (h (i y) / h (i x)) := by
  have sum : (∑ z, C.flow (i x) (i z) * (h (i x) * h (i z)) / C.doobNormalizer h) =
      C.mass (i x) * h (i x) ^ 2 / C.doobNormalizer h := by
    rw [C.doob_proposed_flow_row h i hn support x, ← harmonic, sq, mul_assoc]
  rw [← C.doobOn_proposed_flow_div_mass h i hn support hz super x y]
  unfold kernel
  congr 1
  simp only [doobOn, fillDiagonal, sum, sub_self, ite_self, add_zero]

theorem doobOn_kernel_ne (h : α → ℝ) (i : σ ↪ α) (hn) (support) (hz) (super)
    {x y : σ} (hne : x ≠ y) :
    (C.doobOn h i hn support hz super).kernel x y = C.kernel (i x) (i y) * (h (i y) / h (i x)) := by
  rw [kernel, C.doobOn_flow_ne h i hn support hz super hne]
  exact C.doobOn_proposed_flow_div_mass h i hn support hz super x y

/-- The Doob law of a committor on its positive support. -/
noncomputable def committorDoob (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hasSource : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    ReversibleChain {x // 0 < h x} :=
  C.doobOn h (Function.Embedding.subtype (fun x => 0 < h x)) (fun x => (unit x).1)
    (by intro x; exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩)
    (by
      obtain ⟨x, hx⟩ := hasSource
      exact C.doobNormalizer_pos h ⟨x, by rw [eq.1.1 x hx]; exact zero_lt_one⟩)
    (by exact IsEquilibrium.superharmonicOnSupport C eq (fun x => (unit x).2))

theorem committorDoob_kernel (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hasSource : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x y : {x // 0 < h x}) (hx : (x : α) ∉ A) :
    (C.committorDoob A B h hasSource eq unit).kernel x y = C.kernel x y * (h y / h x) := by
  apply C.doobOn_kernel_of_harmonic h
  exact eq.2 x (fun hh => hh.elim hx (fun hb => x.property.ne' (eq.1.2 x hb)))

/-- Stop the committor-conditioned walk upon entering the one-boundary. -/
noncomputable def stoppedCommittorKernel (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hasSource : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x y : {x // 0 < h x}) : ℝ := by
  classical
  exact if (x : α) ∈ A then if x = y then 1 else 0 else (C.committorDoob A B h hasSource eq unit).kernel x y

theorem stoppedCommittorKernel_nonneg (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hasSource : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x y : {x // 0 < h x}) : 0 ≤ C.stoppedCommittorKernel A B h hasSource eq unit x y := by
  classical
  by_cases hx : (x : α) ∈ A
  · simp only [stoppedCommittorKernel, ite_eq_left hx]
    split <;> norm_num
  · simpa only [stoppedCommittorKernel, ite_eq_right hx] using
      (C.committorDoob A B h hasSource eq unit).kernel_nonneg x y

theorem stoppedCommittorKernel_sum (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hasSource : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : {x // 0 < h x}) : ∑ y, C.stoppedCommittorKernel A B h hasSource eq unit x y = 1 := by
  classical
  by_cases hx : (x : α) ∈ A
  · simp only [stoppedCommittorKernel, ite_eq_left hx, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [stoppedCommittorKernel, ite_eq_right hx, (C.committorDoob A B h hasSource eq unit).kernel_sum]

theorem quotient_doobNormalizer (q : α → β) (hq : Function.Surjective q) (H : β → ℝ) :
    (C.quotient q hq).doobNormalizer H = C.doobNormalizer (H ∘ q) :=
  C.quotient_mean q hq (fun a => H a ^ 2)

theorem quotient_superharmonicOnSupport (q : α → β) (hq : Function.Surjective q) (H : β → ℝ)
    (raw : C.IsSuperharmonicOnSupport (H ∘ q)) : (C.quotient q hq).IsSuperharmonicOnSupport H := by
  classical
  intro a ha
  apply (mul_le_mul_iff_of_pos_left ((C.quotient q hq).mass_pos a)).mp
  rw [C.mass_mul_quotient_kernel_sum q hq]
  change sumFiber q (fun x => C.mass x * ∑ y, C.kernel x y * H (q y)) a ≤ sumFiber q C.mass a * H a
  simp only [sumFiber, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (C.mass_pos x).le
  have eq := (Finset.mem_filter.mp hx).2
  rw [← eq]
  exact raw x (by change 0 < H (q x); rwa [eq])

/-- Quotienting the positive states commutes with the Doob transform of
a class potential. Superharmonicity is required on the raw chain. -/
theorem quotient_doobOn (q : α → β) (hq : Function.Surjective q) (H : β → ℝ)
    (hn : ∀ a, 0 ≤ H a) (hz : 0 < (C.quotient q hq).doobNormalizer H)
    (i : σ ↪ α) (j : τ ↪ β) (r : σ → τ) (hr : Function.Surjective r)
    (hi : ∀ x, 0 < H (q x) ↔ x ∈ Set.range i) (hj : ∀ a, 0 < H a ↔ a ∈ Set.range j)
    (comm : ∀ x, q (i x) = j (r x))
    (rawSuper : C.IsSuperharmonicOnSupport (H ∘ q)) :
    (C.doobOn (H ∘ q) i (fun x => hn (q x)) hi
        (C.quotient_doobNormalizer q hq H ▸ hz) rawSuper).quotient r hr =
      (C.quotient q hq).doobOn H j hn hj hz (C.quotient_superharmonicOnSupport q hq H rawSuper) := by
  classical
  have normalizer := C.quotient_doobNormalizer q hq H
  have rawPos := normalizer ▸ hz
  let classSuper := C.quotient_superharmonicOnSupport q hq H rawSuper
  have full (a : τ) (x : α) (hx : q x = j a) : x ∈ Set.range i :=
    (hi x).mp (hx ▸ (hj (j a)).mpr ⟨a, rfl⟩)
  apply ext_of_flow_ne
  · funext a
    change sumFiber r (fun x => C.mass (i x) * H (q (i x)) ^ 2 / C.doobNormalizer (H ∘ q)) a =
      sumFiber q C.mass (j a) * H (j a) ^ 2 / (C.quotient q hq).doobNormalizer H
    rw [sumFiber_support q i j r comm (full a) (fun x => C.mass x * H (q x) ^ 2 / C.doobNormalizer (H ∘ q)),
      normalizer]
    simp only [sumFiber, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  · intro a b hab
    let f (x y : α) := C.flow x y * (H (q x) * H (q y)) / C.doobNormalizer (H ∘ q)
    let D := C.doobOn (H ∘ q) i (fun x => hn (q x)) hi rawPos rawSuper
    change sumFiber r (fun x => sumFiber r (D.flow x) b) a =
      ((C.quotient q hq).doobOn H j hn hj hz classSuper).flow a b
    have replace : sumFiber r (fun x => sumFiber r (D.flow x) b) a =
        sumFiber r (fun x => sumFiber r (fun y => f (i x) (i y)) b) a := by
      unfold sumFiber
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have apart : x ≠ y := fun h => hab ((Finset.mem_filter.mp hx).2.symm.trans (h ▸ (Finset.mem_filter.mp hy).2))
      exact C.doobOn_flow_ne _ _ _ _ _ _ apart
    rw [replace]
    simp_rw [sumFiber_support q i j r comm (full b)]
    rw [sumFiber_support q i j r comm (full a) (fun x => sumFiber q (f x) (j b)),
      (C.quotient q hq).doobOn_flow_ne H j hn hj hz classSuper hab, normalizer]
    change _ = sumFiber q (fun x => sumFiber q (C.flow x) (j b)) (j a) *
      (H (j a) * H (j b)) / C.doobNormalizer (H ∘ q)
    simp only [f, sumFiber, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]

/-- The capacity increase under quotienting is exactly the energy of the
difference between the raw committor and the lifted quotient committor. -/
theorem capacity_quotient_sub_eq_dirichlet (q : α → β) (hq : Function.Surjective q)
    {A B : Set β} {h : α → ℝ} {H : β → ℝ}
    (hh : C.IsEquilibrium (q ⁻¹' A) (q ⁻¹' B) h)
    (hH : (C.quotient q hq).IsEquilibrium A B H) :
    (C.quotient q hq).capacity A B - C.capacity (q ⁻¹' A) (q ⁻¹' B) =
      C.dirichlet (h - H ∘ q) (h - H ∘ q) := by
  have cross : C.dirichlet h (h - H ∘ q) = 0 := by
    apply C.dirichlet_eq_zero_of_equilibrium hh
    intro x hx
    rcases hx with hx | hx
    · exact sub_eq_zero.mpr ((hh.1.1 x hx).trans (hH.1.1 (q x) hx).symm)
    · exact sub_eq_zero.mpr ((hh.1.2 x hx).trans (hH.1.2 (q x) hx).symm)
  rw [C.dirichlet_sub_right] at cross
  rw [(C.quotient q hq).capacity_eq_of_equilibrium hH, C.capacity_eq_of_equilibrium hh,
    C.quotient_dirichlet, C.dirichlet_sub_left, C.dirichlet_sub_right, C.dirichlet_sub_right,
    C.dirichlet_symm (H ∘ q) h]
  linarith

end Hstar.ReversibleChain
