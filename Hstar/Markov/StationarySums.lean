module

public import Hstar.Markov.OracleKernel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite stationary sums and Poisson equations
-/

@[expose] public noncomputable section

namespace Hstar.OracleKernel

variable {α : Type*} [Fintype α] (K : OracleKernel α)

def transition : Module.End ℝ (α → ℝ) where
  toFun f i := ∑ j, K.step i j * f j
  map_add' f g := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t f := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem transition_apply (f i) : K.transition f i = ∑ j, K.step i j * f j := rfl

theorem transition_bound {f : α → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) (i) :
    |K.transition f i| ≤ M := by
  rw [transition_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, K.step i j * M := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (K.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (h j) (K.nonneg i j)
    _ = _ := by rw [← Finset.sum_mul, K.row_sum, one_mul]

theorem discounted_exists (f : α → ℝ) {t : ℝ} (ht : |t| < 1) :
    ∃ g : α → ℝ, ∀ i, g i = f i + t * ∑ j, K.step i j * g j := by
  let D := (LinearMap.id : Module.End ℝ (α → ℝ)) - t • K.transition
  have hi : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext i
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) ⟨i, Finset.mem_univ _⟩
    have he : x j - t * K.transition x j = 0 := congrFun hx j
    have hb := K.transition_bound (fun k => hj k (Finset.mem_univ _)) j
    have h' : |x j| ≤ |t| * |x j| := by
      calc
        _ = |t| * |K.transition x j| := by rw [← abs_mul, ← sub_eq_zero.mp he]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    exact abs_nonpos_iff.mp ((hj i (Finset.mem_univ _)).trans (by nlinarith [abs_nonneg (x j)]))
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective hi f
  exact ⟨g, fun i => sub_eq_iff_eq_add.mp (congrFun hg i)⟩

def moment (p f g : α → ℝ) := ∑ i, p i * f i * g i

variable {p : α → ℝ}

theorem moment_sub (f g h : α → ℝ) :
    moment p f (g - h) = moment p f g - moment p f h := by
  simp [moment, mul_sub, Finset.sum_sub_distrib]

theorem moment_zero (hp : ∀ i, 0 < p i) {h : α → ℝ} (hz : moment p h h ≤ 0) :
    h = 0 := by
  have hn (i) : 0 ≤ p i * h i * h i := by
    rw [mul_assoc]
    exact mul_nonneg (hp i).le (mul_self_nonneg _)
  have he := hz.antisymm (Finset.sum_nonneg fun i _ => hn i)
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp he i (Finset.mem_univ _)
  simpa [(hp i).ne'] using hh

theorem harmonic_orthogonal (hp : ∀ i, 0 < p i) (hs : K.IsStationary p)
    {h : α → ℝ} (hh : K.transition h = h) (g : α → ℝ) :
    moment p (g - K.transition g) h = 0 := by
  have hm (x : α → ℝ) : ∑ i, ∑ j, p i * K.step i j * x j = ∑ j, p j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, show ∑ i, p i * K.step i j = p j from congrFun hs j]
  have hn (i j) : 0 ≤ p i * K.step i j * (h j - h i) ^ 2 :=
    mul_nonneg (mul_nonneg (hp i).le (K.nonneg i j)) (sq_nonneg _)
  have hz : ∑ i, ∑ j, p i * K.step i j * (h j - h i) ^ 2 = 0 := by
    have he (i) : ∑ j, p i * K.step i j * (h j - h i) ^ 2 =
        (∑ j, p i * K.step i j * h j ^ 2) - p i * h i ^ 2 := by
      have hi : ∑ j, K.step i j * h j = h i := congrFun hh i
      calc
        _ = ∑ j, (p i * K.step i j * h j ^ 2 - 2 * p i * h i * (K.step i j * h j) +
            p i * h i ^ 2 * K.step i j) := Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, K.row_sum, hi]; ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, hm (fun i => h i ^ 2), sub_self]
  have he (i j) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn i j)).mp
      hz i (Finset.mem_univ _)) j (Finset.mem_univ _)
  simp only [moment, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  simp only [mul_assoc]
  rw [← hm (fun i => g i * h i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transition_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases mul_eq_zero.mp (he i j) with ha | ha
  · rw [mul_eq_zero.mp ha |>.resolve_left (hp i).ne']
    ring
  · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp ha)]
    ring

theorem decompose (hp : ∀ i, 0 < p i) (hs : K.IsStationary p) (f : α → ℝ) :
    ∃ g h, K.transition h = h ∧ g - K.transition g + h = f := by
  let D := (LinearMap.id : Module.End ℝ (α → ℝ)) - K.transition
  have hz : D.range ⊓ D.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨⟨g, rfl⟩, hx⟩
    have hh : K.transition (D g) = D g :=
      (sub_eq_zero.mp (show D g - K.transition (D g) = 0 from hx)).symm
    exact moment_zero hp (K.harmonic_orthogonal hp hs hh g).le
  have hall : D.range ⊔ D.ker = Top.top := by
    apply Submodule.eq_top_of_finrank_eq
    have he := Submodule.finrank_sup_add_finrank_inf_eq D.range D.ker
    rw [hz, finrank_bot, add_zero, D.finrank_range_add_finrank_ker] at he
    exact he
  obtain ⟨_, ⟨g, rfl⟩, h, hh, he⟩ := Submodule.mem_sup.mp
    (show f ∈ D.range ⊔ D.ker by rw [hall]; trivial)
  exact ⟨g, h, (sub_eq_zero.mp (show h - K.transition h = 0 from hh)).symm, he⟩

open Filter Topology

/-- Stationary second moment of the sum of n observations, by lag.
For centered f this is the variance of the sum. -/
def sumMoment (p f : α → ℝ) (n : ℕ) : ℝ :=
  2 * (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
    moment p f ((K.transition ^ j) f)) - n * moment p f f

def HasVarianceRate (p f : α → ℝ) (v : ℝ) : Prop :=
  Tendsto (fun n : ℕ => K.sumMoment p f n / n) atTop (𝓝 v)

private theorem telescope (p g : α → ℝ) (n : ℕ) :
    let f := g - K.transition g
    ∑ j ∈ Finset.range n, moment p f ((K.transition ^ j) f) =
      moment p f g - moment p f ((K.transition ^ n) g) := by
  intro f
  rw [← Finset.sum_range_sub' (fun j => moment p f ((K.transition ^ j) g)) n |>.trans
    (show moment p f ((K.transition ^ 0) g) - moment p f ((K.transition ^ n) g) =
      moment p f g - moment p f ((K.transition ^ n) g) from rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [map_sub, moment_sub, pow_succ]
  rfl

private theorem boundedMoment (p f y : α → ℝ) :
    ∃ M : ℝ, ∀ n : ℕ, |moment p f ((K.transition ^ n) y)| ≤ M := by
  let B := ∑ i, |y i|
  have hb (n : ℕ) (i) : |(K.transition ^ n) y i| ≤ B := by
    induction n generalizing i with
    | zero =>
      exact Finset.single_le_sum (f := fun i => |y i|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    | succ n ih =>
      rw [pow_succ']
      exact K.transition_bound ih i
  refine ⟨∑ i, |p i * f i| * B, fun n => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n i) (abs_nonneg _)

theorem poisson_rate (hp : ∀ i, 0 < p i) (hs : K.IsStationary p)
    (f g : α → ℝ) (hf : g - K.transition g = f) :
    K.HasVarianceRate p f (2 * moment p f g - moment p f f) := by
  obtain ⟨y, h, hh, hg⟩ := K.decompose hp hs g
  have h0 : moment p f h = 0 := hf ▸ K.harmonic_orthogonal hp hs hh g
  let a (n : ℕ) := moment p f ((K.transition ^ n) y)
  have he (n : ℕ) : moment p f ((K.transition ^ n) g) = a n - a (n + 1) := by
    have hh' : (K.transition ^ n) h = h := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; change (K.transition ^ n) (K.transition h) = h; rw [hh, ih]
    rw [← hg, map_add, hh', map_sub]
    have ha (x) : moment p f (x + h) = moment p f x := by
      unfold moment at *
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h0, add_zero]
    rw [ha, moment_sub]
    unfold a
    rw [pow_succ]
    rfl
  have ht (n : ℕ) : ∑ j ∈ Finset.range n, moment p f ((K.transition ^ j) f) =
      moment p f g - moment p f ((K.transition ^ n) g) := by
    simpa only [hf] using K.telescope p g n
  have hv (n : ℕ) : K.sumMoment p f n =
      n * (2 * moment p f g - moment p f f) - 2 * (a 1 - a (n + 1)) := by
    unfold sumMoment
    simp_rw [ht, he]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => a (i + 1))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  obtain ⟨M, hm⟩ := K.boundedMoment p f y
  have ha : Tendsto (fun n : ℕ => a (n + 1) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat M)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hm _) (by positivity)
  have hb := tendsto_const_nhds (x := 2 * moment p f g - moment p f f) |>.sub
    (((tendsto_const_div_atTop_nhds_zero_nat (a 1)).sub ha).const_mul 2)
  rw [sub_zero, mul_zero, sub_zero] at hb
  apply hb.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hv]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- A finite variance rate forces centering separately on each closed class. -/
theorem poisson_of_rate (hp : ∀ i, 0 < p i) (hs : K.IsStationary p)
    (f : α → ℝ) {v : ℝ} (hv : K.HasVarianceRate p f v) :
    ∃ g, g - K.transition g = f := by
  obtain ⟨g, h, hh, hg⟩ := K.decompose hp hs f
  let u := g - K.transition g
  have he (j : ℕ) : moment p f ((K.transition ^ j) f) =
      moment p u ((K.transition ^ j) u) + moment p h h := by
    have hh' : (K.transition ^ j) h = h := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ]; change (K.transition ^ j) (K.transition h) = h; rw [hh, ih]
    have ho : moment p u h = 0 := K.harmonic_orthogonal hp hs hh g
    have ho' : moment p h ((K.transition ^ j) u) = 0 := by
      have hx : (K.transition ^ j) u =
          (K.transition ^ j) g - K.transition ((K.transition ^ j) g) := by
        unfold u
        rw [map_sub]
        congr 1
        exact congrArg (fun A : Module.End ℝ (α → ℝ) => A g)
          ((pow_succ K.transition j).symm.trans (pow_succ' K.transition j))
      rw [hx, ← K.harmonic_orthogonal hp hs hh ((K.transition ^ j) g)]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [show f = u + h from hg.symm, map_add, hh']
    unfold moment at ho ho' ⊢
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, ho, ho', add_zero,
      zero_add]
  have he0 : moment p f f = moment p u u + moment p h h := he 0
  have hd (n : ℕ) : K.sumMoment p f n - K.sumMoment p u n = n ^ 2 * moment p h h := by
    have ht (m : ℕ) : (∑ k ∈ Finset.range m, ∑ _j ∈ Finset.range (k + 1), moment p h h) =
        (m : ℝ) * (m + 1) / 2 * moment p h h := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    simp only [sumMoment, he, he0, Finset.sum_add_distrib, ht]
    ring
  have hu := K.poisson_rate hp hs u g rfl
  unfold HasVarianceRate at hv hu
  have hz : Tendsto (fun _ : ℕ => moment p h h) atTop (𝓝 0) := by
    apply ((hv.sub hu).div_atTop tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sub_div, hd]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h0 := moment_zero hp (tendsto_nhds_unique tendsto_const_nhds hz).le
  exact ⟨g, by simpa only [h0, add_zero] using hg⟩

end Hstar.OracleKernel
