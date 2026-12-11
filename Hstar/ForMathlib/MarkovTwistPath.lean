module

public import Hstar.ForMathlib.MarkovHittingBudget
public import Hstar.ForMathlib.MarkovTwist
import Hstar.ForMathlib.MarkovTwistComparison

/-!
# Finite path weights for twisted and decision-only guidance

A path likelihood ratio has local residual factors and a terminal
correction. Row errors compound only at positions where the law changes.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar

/-- The transition product for a path, conditional on its initial state.
The kernel can depend on the step index. -/
noncomputable def pathWeight {α : Type*} (K : ℕ → α → α → ℝ) (x : ℕ → α) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, K i (x i) (x (i + 1))

namespace ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

/-- The local multiplicative Bellman residual of a positive potential. -/
noncomputable def twistResidual (h : α → ℝ) (x : α) : ℝ := C.twistAverage h x / h x

/-- The path change of measure including the endpoint correction. This
multiplicative formulation is also valid on zero-probability paths. -/
theorem pathWeight_twist_identity (h : α → ℝ) (hp : ∀ x, 0 < h x) (x : ℕ → α) (n : ℕ) :
    pathWeight (fun _ => C.kernel) x n =
      pathWeight (fun _ => (C.twist h hp).kernel) x n *
        (h (x 0) / h (x n) * ∏ i ∈ Finset.range n, C.twistResidual h (x i)) := by
  induction n with
  | zero => simp [pathWeight, (hp (x 0)).ne']
  | succ n ih =>
    simp only [pathWeight, Finset.prod_range_succ] at ih ⊢
    rw [ih, C.twist_kernel, twistResidual]
    field_simp [(hp (x n)).ne', (hp (x (n + 1))).ne', (C.twistAverage_pos h hp (x n)).ne']

/-- With harmonic interior rows, all paths with the same initial value and
terminal potential have the same importance weight. -/
theorem pathWeight_twist_of_harmonic (h : α → ℝ) (hp : ∀ x, 0 < h x) (x : ℕ → α) (n : ℕ)
    (hh : ∀ i < n, C.twistAverage h (x i) = h (x i)) :
    pathWeight (fun _ => C.kernel) x n =
      pathWeight (fun _ => (C.twist h hp).kernel) x n * (h (x 0) / h (x n)) := by
  rw [C.pathWeight_twist_identity h hp x n, Finset.prod_eq_one, mul_one]
  intro i hi
  rw [twistResidual, hh i (Finset.mem_range.mp hi), div_self (hp (x i)).ne']

/-- Every successful first-hit path of the exact committor chain has
the same importance weight for a fixed start, even when the committor
vanishes outside the path. -/
theorem pathWeight_committor_firstHit (A B : Set α) (h : α → ℝ) [Fintype {x // 0 < h x}]
    (hs : A.Nonempty) (eq : C.IsEquilibrium A B h) (unit : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : ℕ → {x // 0 < h x}) (n : ℕ) (first : ∀ i < n, (x i : α) ∉ A)
    (last : (x n : α) ∈ A) :
    pathWeight (fun _ u v => C.kernel u.val v.val) x n =
      h (x 0) * pathWeight (fun _ => (C.committorDoob A B h hs eq unit).kernel) x n := by
  have telescope (k : ℕ) (before : ∀ i < k, (x i : α) ∉ A) :
      pathWeight (fun _ u v => C.kernel u.val v.val) x k * h (x k) =
        h (x 0) * pathWeight (fun _ => (C.committorDoob A B h hs eq unit).kernel) x k := by
    induction k with
    | zero => simp [pathWeight]
    | succ k ih =>
      have prev := ih (fun i hi => before i (Nat.lt_succ_of_lt hi))
      simp only [pathWeight] at prev
      simp only [pathWeight, Finset.prod_range_succ]
      rw [C.committorDoob_kernel A B h hs eq unit _ _ (before k (Nat.lt_succ_self k)), ← mul_assoc, ← prev]
      field_simp [(x k).property.ne']
  have result := telescope n first
  rw [eq.1.1 _ last, mul_one] at result
  exact result

/-- When the local log residual is bounded, the reference path mass
lies within the exponential band after the endpoint correction. -/
theorem pathWeight_twist_residual_band (h : α → ℝ) (hp : ∀ x, 0 < h x) (x : ℕ → α) (n : ℕ)
    {δ : ℝ} (band : ∀ i < n, Real.exp (-δ) ≤ C.twistResidual h (x i) ∧
      C.twistResidual h (x i) ≤ Real.exp δ) :
    let p := pathWeight (fun _ => (C.twist h hp).kernel) x n * (h (x 0) / h (x n))
    p * Real.exp (-(n : ℝ) * δ) ≤ pathWeight (fun _ => C.kernel) x n ∧
      pathWeight (fun _ => C.kernel) x n ≤ p * Real.exp ((n : ℝ) * δ) := by
  dsimp only
  rw [C.pathWeight_twist_identity h hp x n, ← mul_assoc, neg_mul, ← mul_neg,
    Real.exp_nat_mul, Real.exp_nat_mul]
  have hp' : 0 ≤ pathWeight (fun _ => (C.twist h hp).kernel) x n * (h (x 0) / h (x n)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => (C.twist h hp).kernel_nonneg (x i) (x (i + 1)))
      (div_nonneg (hp _).le (hp _).le)
  constructor <;> apply mul_le_mul_of_nonneg_left _ hp'
  · rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i hi => (band i (Finset.mem_range.mp hi)).1)
  · rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
    exact Finset.prod_le_prod₀
      (fun i hi => (Real.exp_pos _).le.trans (band i (Finset.mem_range.mp hi)).1)
      (fun i hi => (band i (Finset.mem_range.mp hi)).2)

/-- A forced transition remains forced after any positive twist. -/
theorem twist_kernel_eq_one_of_eq_one (h : α → ℝ) (hp : ∀ x, 0 < h x) (x y : α)
    (hxy : C.kernel x y = 1) : (C.twist h hp).kernel x y = 1 := by
  classical
  have rest : ∀ z ≠ y, C.kernel x z = 0 := by
    intro z hne
    have bound := Finset.single_le_sum (s := Finset.univ.erase y)
      (f := C.kernel x) (fun z _ => C.kernel_nonneg x z) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ y), C.kernel_sum, hxy, sub_self] at bound
    exact le_antisymm bound (C.kernel_nonneg x z)
  have avg : C.twistAverage h x = h y := by
    rw [twistAverage, Finset.sum_eq_single y, hxy, one_mul]
    · intro z _ hne
      rw [rest z hne, zero_mul]
    · simp
  rw [C.twist_kernel, avg, hxy, one_mul, div_self (hp y).ne']

/-- A transition comparison is only needed before hitting the target.
The finite-horizon success certificate loses at most one factor per step. -/
theorem hitBy_ge_of_kernel_ge [DecidableEq α] (D : ReversibleChain α) (A : Finset α) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (band : ∀ x ∉ A, ∀ y, a * C.kernel x y ≤ D.kernel x y)
    (n : ℕ) (x : α) : a ^ n * C.hitBy A n x ≤ D.hitBy A n x := by
  induction n generalizing x with
  | zero => simp [hitBy, survival]
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [C.hitBy_eq_one A hx, D.hitBy_eq_one A hx, mul_one]
      exact pow_le_one₀ ha ha'
    · rw [C.hitBy_succ_of_not_mem A hx, D.hitBy_succ_of_not_mem A hx, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ = (a * C.kernel x y) * (a ^ n * C.hitBy A n y) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul (band x hx y) (ih y)
          (mul_nonneg (pow_nonneg ha _) (C.hitBy_nonneg A n y)) (D.kernel_nonneg x y)

/-- Bounded log-value error gives a stopped finite-horizon hitting
comparison. The target row is irrelevant to this conclusion. -/
theorem hitBy_twist_log_band [DecidableEq α] (h : α → ℝ) (hp : ∀ x, 0 < h x) {ε : ℝ}
    (he : 0 ≤ ε) (lower : ∀ x, Real.exp (-ε) ≤ h x) (upper : ∀ x, h x ≤ Real.exp ε)
    (A : Finset α) (n : ℕ) (x : α) :
    let D := C.twist h hp
    let a := Real.exp (-(n : ℝ) * (2 * ε))
    a * C.hitBy A n x ≤ D.hitBy A n x ∧ a * D.hitBy A n x ≤ C.hitBy A n x := by
  let D := C.twist h hp
  have aexp : 0 < Real.exp (-(2 * ε)) := Real.exp_pos _
  have aone : Real.exp (-(2 * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  have row (y z : α) := C.twist_kernel_band h hp (Real.exp_pos _) (Real.exp_pos _) lower upper y z
  have lo (y z : α) : Real.exp (-(2 * ε)) * C.kernel y z ≤ D.kernel y z := by
    simpa only [← Real.exp_sub, show -ε - ε = -(2 * ε) by ring] using (row y z).1
  have hi (y z : α) : Real.exp (-(2 * ε)) * D.kernel y z ≤ C.kernel y z := by
    have bound : D.kernel y z ≤ Real.exp (2 * ε) * C.kernel y z := by
      simpa only [← Real.exp_sub, show ε - -ε = 2 * ε by ring] using (row y z).2
    calc
      _ ≤ Real.exp (-(2 * ε)) * (Real.exp (2 * ε) * C.kernel y z) :=
        mul_le_mul_of_nonneg_left bound aexp.le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨C.hitBy_ge_of_kernel_ge D A aexp.le aone (fun y _ => lo y) n x,
    D.hitBy_ge_of_kernel_ge C A aexp.le aone (fun y _ => hi y) n x⟩

end ReversibleChain

/-- The path distortion depends on the number of queried rows on the path.
At all other positions the reference and actual factors agree. -/
theorem pathWeight_query_band {α : Type*} (K Q : ℕ → α → α → ℝ) (x : ℕ → α) (n : ℕ)
    (query : ℕ → Prop) [DecidablePred query] {e : ℝ}
    (kn : ∀ i < n, 0 ≤ K i (x i) (x (i + 1)))
    (qn : ∀ i < n, 0 ≤ Q i (x i) (x (i + 1)))
    (unchanged : ∀ i < n, ¬query i → Q i (x i) (x (i + 1)) = K i (x i) (x (i + 1)))
    (band : ∀ i < n, query i →
      Real.exp (-e) * K i (x i) (x (i + 1)) ≤ Q i (x i) (x (i + 1)) ∧
      Q i (x i) (x (i + 1)) ≤ Real.exp e * K i (x i) (x (i + 1))) :
    let d : ℕ := ((Finset.range n).filter query).card
    Real.exp (-(d : ℝ) * e) * pathWeight K x n ≤ pathWeight Q x n ∧
      pathWeight Q x n ≤ Real.exp ((d : ℝ) * e) * pathWeight K x n := by
  dsimp only
  have prod (a : ℝ) :
      (∏ i ∈ Finset.range n, (if query i then Real.exp a else 1) * K i (x i) (x (i + 1))) =
        Real.exp ((((Finset.range n).filter query).card : ℝ) * a) * pathWeight K x n := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Real.exp_nat_mul, pathWeight]
  constructor
  · rw [neg_mul, ← mul_neg, ← prod (-e)]
    apply Finset.prod_le_prod₀
    · exact fun i hi => mul_nonneg (by split <;> positivity) (kn i (Finset.mem_range.mp hi))
    · intro i hi
      have hin := Finset.mem_range.mp hi
      by_cases h : query i
      · simpa only [ite_eq_left h] using (band i hin h).1
      · simp only [ite_eq_right h, one_mul, unchanged i hin h, le_refl]
  · rw [← prod e]
    apply Finset.prod_le_prod₀ (fun i hi => qn i (Finset.mem_range.mp hi))
    intro i hi
    have hin := Finset.mem_range.mp hi
    by_cases h : query i
    · simpa only [ite_eq_left h] using (band i hin h).2
    · simp only [ite_eq_right h, one_mul, unchanged i hin h, le_refl]

/-- Erasing certified forced rows leaves the exact probability of the
path. This applies before as well as after a positive normalized twist
when the base rows have a unique successor. -/
theorem pathWeight_eq_prod_of_forced {α : Type*} (K : ℕ → α → α → ℝ) (x : ℕ → α) (n : ℕ)
    (query : ℕ → Prop) [DecidablePred query]
    (forced : ∀ i < n, ¬query i → K i (x i) (x (i + 1)) = 1) :
    pathWeight K x n = ∏ i ∈ (Finset.range n).filter query, K i (x i) (x (i + 1)) := by
  calc
    _ = ∏ i ∈ Finset.range n, if query i then K i (x i) (x (i + 1)) else 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : query i
      · simp [h]
      · simp only [ite_eq_right h, forced i (Finset.mem_range.mp hi) h]
    _ = _ := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- Multiplicative value accuracy on a queried row gives a log path
likelihood error of at most twice the per-value error times query count. -/
theorem ReversibleChain.pathWeight_queried_twist {α : Type*} [Fintype α] (C : ReversibleChain α)
    (h : ℕ → α → ℝ) (hp : ∀ i x, 0 < h i x) {ε : ℝ}
    (lower : ∀ i x, Real.exp (-ε) ≤ h i x) (upper : ∀ i x, h i x ≤ Real.exp ε)
    (x : ℕ → α) (n : ℕ) (query : ℕ → Prop) [DecidablePred query] :
    let Q := fun i => if query i then (C.twist (h i) (hp i)).kernel else C.kernel
    let d : ℕ := ((Finset.range n).filter query).card
    Real.exp (-(d : ℝ) * (2 * ε)) * pathWeight (fun _ => C.kernel) x n ≤ pathWeight Q x n ∧
      pathWeight Q x n ≤ Real.exp ((d : ℝ) * (2 * ε)) * pathWeight (fun _ => C.kernel) x n := by
  apply pathWeight_query_band
  · exact fun i _ => C.kernel_nonneg (x i) (x (i + 1))
  · intro i _
    split
    · exact (C.twist (h i) (hp i)).kernel_nonneg _ _
    · exact C.kernel_nonneg _ _
  · intro i _ hi
    simp only [ite_eq_right hi]
  · intro i _ hi
    have bound := C.twist_kernel_band (h i) (hp i) (Real.exp_pos _) (Real.exp_pos _)
      (lower i) (upper i) (x i) (x (i + 1))
    simpa only [ite_eq_left hi, ← Real.exp_sub, show -ε - ε = -(2 * ε) by ring,
      show ε - -ε = 2 * ε by ring] using bound

end Hstar
