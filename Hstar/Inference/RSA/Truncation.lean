module

public import Hstar.Inference.RSA.Stability

/-!
# Uniform log odds bounds after deleting worlds and utterances

Compare a finite reference table against a submatrix with the same
weights on retained indices. The error depends only on the likelihood
range and the ratios of omitted to retained weights on the two axes.
-/

@[expose] public noncomputable section

namespace Hstar.Inference.RSA

variable {I J : Type*} {lo hi : ℝ}

/-- The common scale is immaterial to normalized probabilities. -/
private def Controlled (p x : I → ℝ) (k : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, t * p i ≤ Real.exp (x i) ∧ Real.exp (x i) ≤ k * t * p i

variable [Fintype J] [Nonempty J] {A : I → J → ℝ}

/-- One alternating normalization in log scaling coordinates. -/
private def halfStep (A : I → J → ℝ) (p : I → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  Real.log (p i) - logSum A x i

private theorem half_controlled (hl : 0 < lo) (hh : 0 < hi)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    {p : I → ℝ} (pp : ∀ i, 0 < p i) (x : J → ℝ) :
    Controlled p (halfStep A p x) (hi / lo) := by
  let S := ∑ j, Real.exp (x j)
  have ps : 0 < S := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨1 / (hi * S), by positivity, fun i => ?_⟩
  let z := ∑ j, A i j * Real.exp (x j)
  have low : lo * S ≤ z := by
    unfold S z
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (lower i j) (Real.exp_pos _).le
  have high : z ≤ hi * S := by
    unfold S z
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (upper i j) (Real.exp_pos _).le
  have pz := (mul_pos hl ps).trans_le low
  unfold halfStep logSum
  rw [Real.exp_sub, Real.exp_log (pp i), Real.exp_log pz]
  constructor
  · rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (pp i).le pz high
  · refine (div_le_div_of_nonneg_left (pp i).le (mul_pos hl ps) low).trans_eq ?_
    field_simp

variable [DecidableEq J]

/-- The omitted mass ratio multiplied by the squared likelihood ratio. -/
def tailCost (lo hi : ℝ) (p : J → ℝ) (s : Finset J) : ℝ :=
  (hi / lo) ^ 2 * ((∑ j ∈ sᶜ, p j) / ∑ j ∈ s, p j)

omit [Nonempty J] in
private theorem sum_gap (hl : 0 < lo) (hh : 0 < hi)
    {a : J → ℝ} (lower : ∀ j, lo ≤ a j) (upper : ∀ j, a j ≤ hi)
    {p x : J → ℝ} (pp : ∀ j, 0 < p j) (hx : Controlled p x (hi / lo))
    (s : Finset J) [Nonempty s] :
    Real.log (∑ j, a j * Real.exp (x j)) - Real.log (∑ j : s, a j * Real.exp (x j)) ∈
      Set.Icc (0 : ℝ) (tailCost lo hi p s) := by
  obtain ⟨t, ht, h⟩ := hx
  let z (j : J) := a j * Real.exp (x j)
  have pos (j : J) := mul_pos (hl.trans_le (lower j)) (Real.exp_pos (x j))
  have ne : s.Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  have ps := Finset.sum_pos (s := s) (fun j _ => pp j) ne
  have head : lo * t * (∑ j ∈ s, p j) ≤ ∑ j ∈ s, z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_assoc]
      exact mul_le_mul (lower j) (h j).1 (mul_pos ht (pp j)).le (hl.trans_le (lower j)).le
  have tail : ∑ j ∈ sᶜ, z j ≤ hi * (hi / lo * t) * (∑ j ∈ sᶜ, p j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_assoc hi]
      exact mul_le_mul (upper j) (h j).2 (Real.exp_pos _).le hh.le
  have l := mul_pos (mul_pos hl ht) ps
  have den := l.trans_le head
  have nn : 0 ≤ ∑ j ∈ sᶜ, z j := Finset.sum_nonneg fun j _ => (pos j).le
  change Real.log (∑ j, z j) - Real.log (∑ j : s, z j) ∈ _
  rw [Finset.sum_coe_sort s z, ← Finset.sum_add_sum_compl s z]
  refine ⟨sub_nonneg.mpr (Real.log_le_log den (le_add_of_nonneg_right nn)), ?_⟩
  rw [← Real.log_div (add_pos_of_pos_of_nonneg den nn).ne' den.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg den nn) den)).trans ?_
  rw [add_div, div_self den.ne', add_sub_cancel_left]
  refine ((div_le_div_of_nonneg_left nn l head).trans
    (div_le_div_of_nonneg_right tail l.le)).trans_eq ?_
  unfold tailCost
  field_simp

omit [Nonempty J] in
private theorem half_error (hl : 0 < lo) (hh : 0 < hi)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    {p x : J → ℝ} (pp : ∀ j, 0 < p j) (hx : Controlled p x (hi / lo))
    (v : I → ℝ) (s : Finset J) [Nonempty s] (t : Finset I)
    {y : s → ℝ} {d : ℝ} (hy : OscillationBound (fun j : s => x j - y j) d) :
    OscillationBound (fun i : t => halfStep A v x i -
      halfStep (fun i : t => fun j : s => A i j) (fun i => v i) y i)
      (tailCost lo hi p s + (1 - lo / hi) * d) := by
  let B (i : t) (j : s) := A i j
  let z (j : s) := x j
  have contract := logSum_contracts B hl (fun i j => lower i j) (fun i j => upper i j) hy
  let gap (i : t) := logSum A x i - logSum B z i
  have h (i : t) : gap i ∈ Set.Icc (0 : ℝ) (tailCost lo hi p s) :=
    sum_gap hl hh (lower i) (upper i) pp hx s
  intro i j
  have g : |gap i - gap j| ≤ tailCost lo hi p s :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (h j).1).trans (h i).2, (sub_le_self _ (h i).1).trans (h j).2⟩
  let Δ (i : t) := logSum B z i - logSum B y i
  have e (i : t) : halfStep A v x i - halfStep B (fun i => v i) y i = -(gap i + Δ i) := by
    unfold halfStep gap Δ
    ring
  change |halfStep A v x i - halfStep B (fun i => v i) y i -
    (halfStep A v x j - halfStep B (fun i => v i) y j)| ≤ _
  rw [e, e, show -(gap i + Δ i) - -(gap j + Δ j) = -((gap i - gap j) + (Δ i - Δ j)) by ring, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add g (contract i j))

variable [Fintype I] [Nonempty I] [DecidableEq I]

omit [DecidableEq I] [DecidableEq J] in
private theorem orbit (pos : ∀ i j, 0 < A i j) {p : I → ℝ} {v : J → ℝ}
    (pp : ∀ i, 0 < p i) (pv : ∀ j, 0 < v j) (k : ℕ) :
    (listenerStep 1 p v)^[k] (scaledListener A (Real.log ∘ p)) =
      scaledListener A ((rawUpdate A p v)^[k] (Real.log ∘ p)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [Function.iterate_succ_apply', ih, listenerStep_one A p v i pos pp pv,
      Function.iterate_succ_apply']
    exact scaledListener_shift A _ _

/-- At rationality one, delete arbitrary worlds and utterances, keeping
at least one of each. At all reasoning depths, log odds between retained
worlds differ by at most the weighted sum of the two tail costs divided
by the contraction slack. -/
theorem truncation_uniform (hl : 0 < lo)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    {p : I → ℝ} {v : J → ℝ} (pp : ∀ i, 0 < p i) (pv : ∀ j, 0 < v j)
    (s : Finset I) (t : Finset J) [Nonempty s] [Nonempty t]
    (n : ℕ) (i j : s) (u : t) :
    let B := fun i : s => fun j : t => A i j
    let q := fun i : s => p i
    let w := fun j : t => v j
    let c := 1 - lo / hi
    |logOdds ((listenerStep 1 p v)^[n] (scaledListener A (Real.log ∘ p))) i j u -
      logOdds ((listenerStep 1 q w)^[n] (scaledListener B (Real.log ∘ q))) i j u| ≤
      (tailCost lo hi v t + c * tailCost lo hi p s) / (1 - c ^ 2) := by
  intro B q w c
  have lh := (lower i u).trans (upper i u)
  have hh := hl.trans_le lh
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one hh).mpr lh)
  have hlt : c < 1 := sub_lt_self _ (div_pos hl hh)
  have hd : 0 < 1 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc zero_le_one).mpr hlt |>.trans_eq (one_pow 2))
  let D := (tailCost lo hi v t + c * tailCost lo hi p s) / (1 - c ^ 2)
  have eq : tailCost lo hi v t + c * (tailCost lo hi p s + c * D) = D := by
    have e : D * (1 - c ^ 2) = tailCost lo hi v t + c * tailCost lo hi p s := div_mul_cancel₀ _ hd.ne'
    linarith
  let x (k : ℕ) := (rawUpdate A p v)^[k] (Real.log ∘ p)
  let y (k : ℕ) := (rawUpdate B q w)^[k] (Real.log ∘ q)
  let AT (j : J) (i : I) := A i j
  have ctl (k : ℕ) : Controlled p (x k) (hi / lo) := by
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun a => ?_⟩
      simp only [x, Function.iterate_zero, id_eq, Function.comp_apply, Real.exp_log (pp a), one_mul,
        mul_one, le_refl, true_and]
      exact le_mul_of_one_le_left (pp a).le ((one_le_div hl).mpr lh)
    | succ k =>
      unfold x
      rw [Function.iterate_succ_apply']
      exact half_controlled hl hh lower upper pp (halfStep AT v (x k))
  have bound (k : ℕ) : OscillationBound (fun a : s => x k a - y k a) D := by
    induction k with
    | zero =>
      have hD : 0 ≤ D := by
        have np (r : Finset I) := Finset.sum_nonneg (s := r) (fun i _ => (pp i).le)
        have nv (r : Finset J) := Finset.sum_nonneg (s := r) (fun j _ => (pv j).le)
        exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _)
          (div_nonneg (nv _) (nv _))) (mul_nonneg hc (mul_nonneg (sq_nonneg _)
          (div_nonneg (np _) (np _))))) hd.le
      intro a b
      simpa [x, y, q] using hD
    | succ k ih =>
      have h := half_error hl hh (A := AT) (fun a b => lower b a) (fun a b => upper b a)
        pp (ctl k) v s t ih
      have g := half_error hl hh lower upper pv
        (half_controlled hl hh (A := AT) (fun a b => lower b a) (fun a b => upper b a) pv (x k)) p t s h
      simp only [x, y, Function.iterate_succ_apply']
      exact fun a b => (g a b).trans_eq eq
  have pos (a : I) (b : J) := hl.trans_le (lower a b)
  rw [orbit pos pp pv, orbit (A := B) (fun a b => pos a b) (fun a => pp a) (fun b => pv b),
    odds_scaled pos, odds_scaled (A := B) (fun a b => pos a b)]
  change |Real.log (A i u) - Real.log (A j u) + (x n i - x n j) -
    (Real.log (A i u) - Real.log (A j u) + (y n i - y n j))| ≤ D
  rw [add_sub_add_left_eq_sub, show x n i - x n j - (y n i - y n j) =
    x n i - y n i - (x n j - y n j) by ring]
  exact bound n i j

end Hstar.Inference.RSA
