module

public import Hstar.Inference.SMC.Sequential
public import Hstar.Inference.MissingMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Sequential error with growing finite approximations

Work on one discrete ambient space. Extend approximate masses by zero.
All bounds are pathwise, and the ordering and count of retained states
can change between steps.
-/

@[expose] public noncomputable section

namespace Hstar.Inference.SMC.Growing

open Filter Topology

variable {I : Type*}

def Test (f : I → ℝ) : Prop := ∀ i, f i ∈ Set.Icc (0 : ℝ) 1

def mass (p f : I → ℝ) : ℝ := ∑' i, p i * f i

def Close (p q : I → ℝ) (e : ℝ) : Prop :=
  ∀ f, Test f → |mass p f - mass q f| ≤ e

def bayes (p l f : I → ℝ) : ℝ := mass p (l * f) / mass p l

structure Measure (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  sum : Summable p

variable {p q l g f : I → ℝ} {e η : ℝ}

theorem Test.mul (hl : Test l) (hf : Test f) : Test (l * f) := fun i =>
  ⟨mul_nonneg (hl i).1 (hf i).1, (mul_le_of_le_one_right (hl i).1 (hf i).2).trans (hl i).2⟩

theorem Measure.weight (hp : Measure p) (hf : Test f) :
    Summable fun i => p i * f i :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hp.pos i) (hf i).1)
    (fun i => mul_le_of_le_one_right (hp.pos i) (hf i).2) hp.sum

private theorem Measure.test_le (hp : Measure p) (hl : Test l) (hf : Test f) :
    mass p (l * f) ∈ Set.Icc 0 (mass p l) :=
  ⟨tsum_nonneg fun i => mul_nonneg (hp.pos i) (hl.mul hf i).1,
    (hp.weight (hl.mul hf)).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hl i).1 (hf i).2) (hp.pos i)) (hp.weight hl)⟩

private theorem Measure.complement (hp : Measure p) (hl : Test l) (hf : Test f) :
    mass p (l * (1 - f)) = mass p l - mass p (l * f) := by
  unfold mass
  rw [← (hp.weight hl).tsum_sub (hp.weight (hl.mul hf))]
  exact tsum_congr fun i => by simp [mul_sub]

private theorem weight_error (hq : Measure q) (hl : Test l) (hg : Test g)
    (close : Close p q e) (err : mass q (fun i => |l i - g i|) ≤ η) (hf : Test f) :
    |mass p (l * f) - mass q (g * f)| ≤ e + η := by
  refine (abs_sub_le _ (mass q (l * f)) _).trans (add_le_add (close _ (hl.mul hf)) ?_)
  have ht : Test (fun i => |l i - g i|) := fun i =>
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg i).1).trans (hl i).2,
      (sub_le_self _ (hl i).1).trans (hg i).2⟩⟩
  let r (i : I) := q i * (l * f) i - q i * (g * f) i
  have le (i : I) : ‖r i‖ ≤ q i * |l i - g i| := by
    simp only [r, Pi.mul_apply, Real.norm_eq_abs, ← mul_sub, ← sub_mul, abs_mul,
      abs_of_nonneg (hq.pos i), abs_of_nonneg (hf i).1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hf i).2) (hq.pos i)
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (r i)) le (hq.weight ht)
  unfold mass
  rw [← (hq.weight (hl.mul hf)).tsum_sub (hq.weight (hg.mul hf)), ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum le (hq.weight ht)).trans err)

/-- If both numerator and complementary numerator are controlled, the
normalization penalty is one inverse evidence factor. -/
private theorem normalize_error {x y z w d : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hy : y ∈ Set.Icc 0 w) (h : |x - y| ≤ d) (hc : |z - x - (w - y)| ≤ d) :
    |x / z - y / w| ≤ d / z := by
  rw [div_sub_div _ _ hz.ne' hw.ne', abs_div, abs_of_pos (mul_pos hz hw),
    div_le_div_iff₀ (mul_pos hz hw) hz, mul_left_comm d z w, mul_comm _ z,
    mul_le_mul_iff_right₀ hz]
  have eq : x * w - z * y = (x - y) * (w - y) - (z - x - (w - y)) * y := by ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonneg hy.1]
  exact (add_le_add (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy.2))
    (mul_le_mul_of_nonneg_right hc hy.1)).trans_eq (by ring)

/-- The score error need only be small on average under the approximation.
Scores can depend on the entire population. -/
theorem bayes_error (hp : Measure p) (hq : Measure q) (hl : Test l) (hg : Test g)
    (zp : 0 < mass p l) (zq : 0 < mass q g) (close : Close p q e)
    (err : mass q (fun i => |l i - g i|) ≤ η) (hf : Test f) :
    |bayes p l f - bayes q g f| ≤ (e + η) / mass p l := by
  have hc : Test (1 - f) := fun i =>
    ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩
  refine normalize_error zp zq (hq.test_le hg hf) (weight_error hq hl hg close err hf) ?_
  rw [← hp.complement hl hf, ← hq.complement hg hf]
  exact weight_error hq hl hg close err hc

/-- The same conditioning estimate with the computable approximate
evidence as denominator and the same approximate score weighting. -/
theorem empirical_error (hp : Measure p) (hq : Measure q) (hl : Test l) (hg : Test g)
    (zp : 0 < mass p l) (zq : 0 < mass q g) (close : Close p q e)
    (err : mass q (fun i => |l i - g i|) ≤ η) (hf : Test f) :
    |bayes p l f - bayes q g f| ≤ (e + η) / mass q g := by
  have hc : Test (1 - f) := fun i =>
    ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩
  rw [abs_sub_comm]
  refine normalize_error zq zp (hp.test_le hl hf) ?_ ?_
  · rw [abs_sub_comm]
    exact weight_error hq hl hg close err hf
  · rw [← hp.complement hl hf, ← hq.complement hg hf, abs_sub_comm]
    exact weight_error hq hl hg close err hc

/-- Initialize a growing filter from a normalized finite restriction.
The test identity permits any representation of that cache. -/
theorem cache_initial (hp : Measure p) (norm : ∑' i, p i = 1) (s : Finset I)
    (pos : 0 < ∑ i ∈ s, p i) (rep : ∀ f, Test f → mass q f = cacheMean s p f) :
    Close p q (missing p s) := by
  intro f hf
  rw [rep f hf]
  simpa only [fullMean, norm, div_one, mass] using truncation_error hp.sum hp.pos pos hf

/-- A transition acts backwards on tests. Approximation error r includes
any rounding or sampling of its output. Exact invariance for either the
reference or the empirical posterior suffices. -/
theorem step_error {p' q' : I → ℝ} {r : ℝ} (hp : Measure p) (hq : Measure q)
    (hl : Test l) (hg : Test g) (zp : 0 < mass p l) (zq : 0 < mass q g)
    (close : Close p q e) (err : mass q (fun i => |l i - g i|) ≤ η)
    (step : ∀ f, Test f → mass p' f = bayes p l f)
    (K : (I → ℝ) → I → ℝ) (valid : ∀ f, Test f → Test (K f))
    (stationary : (∀ f, Test f → bayes p l (K f) = bayes p l f) ∨
      (∀ f, Test f → bayes q g (K f) = bayes q g f))
    (move : ∀ f, Test f → |bayes q g (K f) - mass q' f| ≤ r) :
    Close p' q' ((e + η) / mass p l + r) := by
  intro f hf
  rw [step f hf]
  refine (abs_sub_le _ (bayes q g (K f)) _).trans (add_le_add ?_ (move f hf))
  rcases stationary with h | h
  · rw [← h f hf]
    exact bayes_error hp hq hl hg zp zq close err (valid f hf)
  · rw [h f hf]
    exact bayes_error hp hq hl hg zp zq close err hf

/-- A systematic resampling error bound valid simultaneously for every
test, including tests pulled back through a stochastic transition. -/
theorem systematic_test {J : Type*} [Fintype J] [LinearOrder J] {n : ℕ} (hn : 0 < n)
    (s : ℝ) (x f : J → ℝ) (hf : Test f) :
    |(∑ j, x j * f j) - ∑ j, systematic n s x j * f j| ≤ (Fintype.card J : ℝ) / n := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, 1 / (n : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (hf j).1, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf j).2).trans (systematic_error hn s x j)
    _ = _ := by simp [div_eq_mul_inv]

/-- Error budget for k observations. -/
def budget (init : ℝ) (Z score rounding : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | k + 1 => (budget init Z score rounding k + score k) / Z k + rounding k

/-- A complete trajectory. A different finite support may be used at
each time and for each sample count. Only its integration error enters. -/
structure Track (P Q L G : ℕ → I → ℝ) (init : ℝ) (score rounding : ℕ → ℝ)
    (K : ℕ → (I → ℝ) → I → ℝ) : Prop where
  initial : Close (P 0) (Q 0) init
  ref : ∀ k, Measure (P k)
  approx : ∀ k, Measure (Q k)
  literal : ∀ k, Test (L k)
  estimated : ∀ k, Test (G k)
  evidence : ∀ k, 0 < mass (P k) (L k)
  retained : ∀ k, 0 < mass (Q k) (G k)
  error : ∀ k, mass (Q k) (fun i => |L k i - G k i|) ≤ score k
  step : ∀ k f, Test f → mass (P (k+1)) f = bayes (P k) (L k) f
  valid : ∀ k f, Test f → Test (K k f)
  stationary : ∀ k, (∀ f, Test f → bayes (P k) (L k) (K k f) = bayes (P k) (L k) f) ∨
    (∀ f, Test f → bayes (Q k) (G k) (K k f) = bayes (Q k) (G k) f)
  move : ∀ k f, Test f → |bayes (Q k) (G k) (K k f) - mass (Q (k+1)) f| ≤ rounding k

theorem Track.bound {P Q L G : ℕ → I → ℝ} {init : ℝ} {score rounding : ℕ → ℝ}
    {K : ℕ → (I → ℝ) → I → ℝ} (h : Track P Q L G init score rounding K) (k : ℕ) :
    Close (P k) (Q k) (budget init (fun j => mass (P j) (L j)) score rounding k) := by
  induction k with
  | zero => exact h.initial
  | succ k ih =>
    exact step_error (h.ref k) (h.approx k) (h.literal k) (h.estimated k)
      (h.evidence k) (h.retained k) ih (h.error k) (h.step k) (K k) (h.valid k)
      (h.stationary k) (h.move k)

/-- Vanishing component errors imply consistency at each fixed horizon,
uniformly over queries that may themselves change with the budget. -/
theorem growing_limit {P L : ℕ → I → ℝ} {Q G : ℕ → ℕ → I → ℝ}
    {init : ℕ → ℝ} {score rounding : ℕ → ℕ → ℝ}
    {K : ℕ → ℕ → (I → ℝ) → I → ℝ}
    (h : ∀ᶠ n in atTop, Track P (Q n) L (G n) (init n) (score n) (rounding n) (K n))
    (hi : Tendsto init atTop (𝓝 0))
    (hs : ∀ k, Tendsto (fun n => score n k) atTop (𝓝 0))
    (hr : ∀ k, Tendsto (fun n => rounding n k) atTop (𝓝 0))
    (k : ℕ) (F : ℕ → I → ℝ) (hf : ∀ n, Test (F n)) :
    Tendsto (fun n => mass (P k) (F n) - mass (Q n k) (F n)) atTop (𝓝 0) := by
  let Z (j : ℕ) := mass (P j) (L j)
  have lim (j : ℕ) : Tendsto (fun n => budget (init n) Z (score n) (rounding n) j) atTop (𝓝 0) := by
    induction j with
    | zero => exact hi
    | succ j ih => simpa [budget] using ((ih.add (hs j)).div_const (Z j)).add (hr j)
  refine squeeze_zero_norm' ?_ (lim k)
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs]
  exact hn.bound k _ (hf n)

end Hstar.Inference.SMC.Growing
