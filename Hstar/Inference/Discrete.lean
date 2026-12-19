module

public import Hstar.Inference.Empirical
public import Hstar.Inference.RSA.Listener
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Nested conditioning on discrete spaces

Coordinate and total mass convergence replace a uniform summable envelope
on the approximating measures. A bounded likelihood can vary with them.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Hstar.Inference.Discrete

variable {I : Type*}

/-- Approximate finite measures with no mass escaping to infinity. -/
structure Approx (P : ℕ → I → ℝ) (p : I → ℝ) : Prop where
  nonneg : ∀ n i, 0 ≤ P n i
  summable : ∀ n, Summable (P n)
  limit : Summable p
  point : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i))
  mass : Tendsto (fun n => ∑' i, P n i) atTop (𝓝 (∑' i, p i))

variable {P : ℕ → I → ℝ} {p : I → ℝ} {F : ℕ → I → ℝ} {f : I → ℝ}

theorem Approx.pos (h : Approx P p) (i : I) : 0 ≤ p i :=
  ge_of_tendsto (h.point i) (Eventually.of_forall fun n => h.nonneg n i)

private theorem weighted {x g : I → ℝ} (sx : Summable x) (pos : ∀ i, 0 ≤ x i)
    (b : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) : Summable (fun i => x i * g i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (pos i) (b i).1)
    (fun i => mul_le_of_le_one_right (pos i) (b i).2) sx

/-- Bounded convergence for varying discrete measures and varying scores. -/
theorem Approx.evidence (h : Approx P p) (b : ∀ n i, F n i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => ∑' i, P n i * F n i) atTop (𝓝 (∑' i, p i * f i)) := by
  let m (n : ℕ) (i : I) := min (P n i) (p i)
  have hm (i : I) : Tendsto (fun n => m n i) atTop (𝓝 (p i)) := by
    simpa [m] using (h.point i).min (tendsto_const_nhds (x := p i))
  have mp (n : ℕ) (i : I) : 0 ≤ m n i := le_min (h.nonneg n i) (h.pos i)
  have ms (n : ℕ) : Summable (m n) :=
    Summable.of_nonneg_of_le (mp n) (fun _ => min_le_right _ _) h.limit
  have l : Tendsto (fun n => ∑' i, m n i * F n i) atTop (𝓝 (∑' i, p i * f i)) := by
    apply tendsto_tsum_of_dominated_convergence h.limit (fun i => (hm i).mul (hf i))
    filter_upwards with n i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mp n i) (b n i).1)]
    exact (mul_le_of_le_one_right (mp n i) (b n i).2).trans (min_le_right _ _)
  have lm : Tendsto (fun n => ∑' i, m n i) atTop (𝓝 (∑' i, p i)) := by
    apply tendsto_tsum_of_dominated_convergence h.limit hm
    filter_upwards with n i
    rw [Real.norm_eq_abs, abs_of_nonneg (mp n i)]
    exact min_le_right _ _
  have u := l.add (h.mass.sub lm)
  rw [sub_self, add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro n
    exact (weighted (ms n) (mp n) (b n)).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_right (min_le_left _ _) (b n i).1)
      (weighted (h.summable n) (h.nonneg n) (b n))
  · intro n
    dsimp only
    rw [← (h.summable n).tsum_sub (ms n),
      ← (weighted (ms n) (mp n) (b n)).tsum_add ((h.summable n).sub (ms n))]
    refine (weighted (h.summable n) (h.nonneg n) (b n)).tsum_le_tsum (fun i => ?_)
      ((weighted (ms n) (mp n) (b n)).add ((h.summable n).sub (ms n)))
    have hi : m n i ≤ P n i := min_le_left _ _
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hi) (b n i).2]

/-- Normalize a column of scores against a discrete prior. -/
def condition {J : Type*} (x : I → ℝ) (A : I → J → ℝ) (i : I) (j : J) : ℝ :=
  x i * A i j / ∑' k, x k * A k j

variable {J : Type*} {A : I → J → ℝ} {B : ℕ → I → J → ℝ}

/-- Scores need only be positive in the limit. -/
structure Scores (B : ℕ → I → J → ℝ) (A : I → J → ℝ) : Prop where
  bounded : ∀ n i j, B n i j ∈ Set.Icc (0 : ℝ) 1
  positive : ∀ i j, 0 < A i j
  point : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (A i j))

theorem Scores.conditioned (h : Scores B A) (m : Approx P p) (hp : ∀ i, 0 < p i) :
    Scores (fun n => condition (P n) (B n)) (condition p A) := by
  have den (i : I) (j : J) : 0 < ∑' k, p k * A k j := by
    have hb (k : I) : A k j ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto (h.point k j) (Eventually.of_forall fun n => h.bounded n k j)
    exact (weighted m.limit m.pos hb).tsum_pos
      (fun k => mul_nonneg (m.pos k) (hb k).1) i (mul_pos (hp i) (h.positive i j))
  constructor
  · intro n i j
    have nn (k : I) := mul_nonneg (m.nonneg n k) (h.bounded n k j).1
    have le := (weighted (m.summable n) (m.nonneg n)
      (fun k => h.bounded n k j)).le_tsum i (fun k _ => nn k)
    exact ⟨div_nonneg (nn i) ((nn i).trans le), div_le_one_of_le₀ le ((nn i).trans le)⟩
  · exact fun i j => div_pos (mul_pos (hp i) (h.positive i j)) (den i j)
  · exact fun i j => ((m.point i).mul (h.point i j)).div
      (m.evidence (fun n k => h.bounded n k j) (fun k => h.point k j)) (den i j).ne'

/-- Transpose scores and apply the speaker's rationality exponent. -/
def power (r : ℝ) (L : I → J → ℝ) (j : J) (i : I) : ℝ := L i j ^ r

theorem Scores.powered (h : Scores B A) {r : ℝ} (hr : 0 < r) :
    Scores (fun n => power r (B n)) (power r A) := by
  refine ⟨?_, fun j i => Real.rpow_pos_of_pos (h.positive i j) _, ?_⟩
  · exact fun n j i => ⟨Real.rpow_nonneg (h.bounded n i j).1 _,
      Real.rpow_le_one (h.bounded n i j).1 (h.bounded n i j).2 hr.le⟩
  · exact fun j i => (h.point i j).rpow_const (Or.inl (h.positive i j).ne')

def step (r : ℝ) (x : I → ℝ) (v : J → ℝ) (L : I → J → ℝ) : I → J → ℝ :=
  condition x (fun i j => condition v (power r L) j i)

/-- Fixed-depth convergence of recursive listeners on discrete spaces,
including approximations with growing finite support. -/
theorem listener_limit {V : ℕ → J → ℝ} {v : J → ℝ} {r : ℝ} (hr : 0 < r)
    (m : Approx P p) (u : Approx V v) (hp : ∀ i, 0 < p i) (hv : ∀ j, 0 < v j)
    (h : Scores B A) (k : ℕ) :
    Scores (fun n => (step r (P n) (V n))^[k] (condition (P n) (B n)))
      ((step r p v)^[k] (condition p A)) := by
  induction k with
  | zero => exact h.conditioned m hp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have g := (ih.powered hr).conditioned u hv
    exact Scores.conditioned
      ⟨fun n i j => g.bounded n j i, fun i j => g.positive j i, fun i j => g.point j i⟩ m hp

/-- The discrete recursion specializes to the finite listener definition. -/
theorem step_finite [Fintype I] [Fintype J] (r : ℝ) (v : J → ℝ) :
    step r p v A = RSA.listenerStep r p v A := by
  funext i j
  simp only [step, condition, power, tsum_fintype, RSA.listenerStep, RSA.speaker]

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For probability histograms, the total mass hypothesis is automatic
once the coordinate means sum to one. Start at one sample. -/
theorem empirical [Countable I] (X : Sample μ I) (hm : HasSum X.mean 1)
    (hn : ∀ᵐ ω ∂μ, ∀ n i, 0 ≤ X.weights ω (n + 1) i)
    (hs : ∀ᵐ ω ∂μ, ∀ n, HasSum (X.weights ω (n + 1)) 1) :
    ∀ᵐ ω ∂μ, Approx (fun n => X.weights ω (n + 1)) X.mean := by
  filter_upwards [X.consistent, hn, hs] with ω h pos mass
  refine ⟨pos, fun n => (mass n).summable, hm.summable, ?_, ?_⟩
  · exact fun i => (tendsto_pi_nhds.mp h i).comp (tendsto_add_atTop_nat 1)
  · simp only [hm.tsum_eq, fun n => (mass n).tsum_eq, tendsto_const_nhds]

/-- Truncating a summable prior along any exhaustion gives admissible
approximations, without renormalizing the retained weights. -/
theorem truncation [DecidableEq I] (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (S : ℕ → Finset I) (cover : ∀ i, ∀ᶠ n in atTop, i ∈ S n) :
    Approx (fun n i => if i ∈ S n then p i else 0) p := by
  let X (n : ℕ) (i : I) := if i ∈ S n then p i else 0
  have bounds (n : ℕ) (i : I) : 0 ≤ X n i ∧ X n i ≤ p i := by
    unfold X
    split <;> simp [hp i]
  have lim (i : I) : Tendsto (fun n => X n i) atTop (𝓝 (p i)) :=
    tendsto_const_nhds.congr' ((cover i).mono fun n h => (ite_eq_left h).symm)
  refine ⟨fun n i => (bounds n i).1, fun n => Summable.of_nonneg_of_le
    (fun i => (bounds n i).1) (fun i => (bounds n i).2) hs, hs, lim, ?_⟩
  apply tendsto_tsum_of_dominated_convergence hs lim
  filter_upwards with n i
  rw [Real.norm_eq_abs, abs_of_nonneg (bounds n i).1]
  exact (bounds n i).2

/-- Pointwise convergence alone permits a unit mass to escape. -/
theorem escaping_mass :
    let X := fun n i : ℕ => if i = n then (1 : ℝ) else 0
    (∀ i, Tendsto (fun n => X n i) atTop (𝓝 0)) ∧
      (∀ n, ∑' i, X n i = 1) ∧ ¬ Approx X (fun _ => 0) := by
  intro X
  have mass (n : ℕ) : ∑' i, X n i = 1 := by simp [X]
  refine ⟨fun i => tendsto_const_nhds.congr' ?_, mass, fun h => ?_⟩
  · filter_upwards [eventually_gt_atTop i] with n hn
    exact (ite_eq_right hn.ne).symm
  · have ht := h.mass
    simp only [mass, tsum_zero] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Hstar.Inference.Discrete
