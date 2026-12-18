module

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Hstar.Diffusion.Quadratic.EGraphCertificate
import Hstar.Diffusion.Quadratic.HornTight
public import Hstar.Diffusion.Quadratic.LimitEntropy
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# Geometric convergence for one-class Horn certificates
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology

variable {A B X E : Type} {G : Grammar A B} {M : Algebra A B X}

private theorem compare (u : Law X) (v : Law B) (s : ℝ) (f g : B → X → ℝ)
    (k : B → X → ℝ)
    (h : ∀ b x, f b x ≤ g b x + s * k b x) :
    v.expect (fun b => u.expect (f b)) ≤ v.expect (fun b => u.expect (g b)) +
      s * v.expect (fun b => u.expect (k b)) := by
  simp only [← Law.scale, ← Law.expect_add]
  exact v.mono fun b => u.mono (h b)

/-- A uniform bound on the two probabilities of passing a change in one input
through a binary production. The two sibling laws can come from different times. -/
structure ErasureControl (G : Grammar A B) (M : Algebra A B X) (N : ℕ) (r : ℝ) where
  keepL : B → X → Prop
  keepR : B → X → Prop
  eraseL : ∀ b y, ¬ keepL b y → ∀ x z, M.op b x y = M.op b z y
  eraseR : ∀ b x, ¬ keepR b x → ∀ y z, M.op b x y = M.op b x z
  rate : ∀ n ≥ N, ∀ m ≥ N,
    G.p * G.operations.expect (fun b => (evolve G M n).prob {y | keepL b y}) +
    G.p * G.operations.expect (fun b => (evolve G M m).prob {x | keepR b x}) ≤ r

namespace ErasureControl

variable {N : ℕ} {r : ℝ} (T : ErasureControl G M N r) (hr0 : 0 ≤ r)

include T hr0 in
/-- Uniform comparison of any two late iterates on all tests valued in [0,1]. -/
theorem comparison (k m n : ℕ) (hm : N + k ≤ m) (hn : N + k ≤ n)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (evolve G M m).expect f ≤ (evolve G M n).expect f + r^k := by
  classical
  induction k generalizing m n f with
  | zero =>
    rw [pow_zero]
    have h1 := (Law.mono (evolve G M m) fun x => (hf x).2).trans_eq (Law.expect_const _ _)
    have h0 := (Law.expect_const (evolve G M n) 0).symm.le.trans
      (Law.mono _ fun x => (hf x).1)
    linarith
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
    cases n with
    | zero => omega
    | succ n =>
    let u := evolve G M m
    let v := evolve G M n
    let F := fun b x y => f (M.op b x y)
    let L := fun b y => if T.keepL b y then (1 : ℝ) else 0
    let R := fun b x => if T.keepR b x then (1 : ℝ) else 0
    have hL (b : B) (y : X) :
        u.expect (fun x => F b x y) ≤ v.expect (fun x => F b x y) + r^k * L b y := by
      unfold L
      split
      · rw [mul_one]
        exact ih _ _ (by omega) (by omega) _ fun _ => hf _
      · next h =>
        have hc : (fun x => F b x y) = fun _ => F b y y :=
          funext fun x => congrArg f (T.eraseL b y h x y)
        simp only [hc, Law.expect_const, mul_zero, add_zero, le_refl]
    have hR (b : B) (x : X) :
        u.expect (F b x) ≤ v.expect (F b x) + r^k * R b x := by
      unfold R
      split
      · rw [mul_one]
        exact ih _ _ (by omega) (by omega) _ fun _ => hf _
      · next h =>
        have hc : F b x = fun _ => F b x x :=
          funext fun y => congrArg f (T.eraseR b x h y x)
        rw [hc, Law.expect_const, Law.expect_const, mul_zero, add_zero]
    have h₁ := compare u G.operations (r^k) (fun b x => u.expect (F b x))
      (fun b x => v.expect (F b x)) R hR
    have h₂ := compare v G.operations (r^k) (fun b y => u.expect fun x => F b x y)
      (fun b y => v.expect fun x => F b x y) L hL
    have sw (a : Law X) (b : B) : v.expect (fun y => a.expect fun x => F b x y) =
        a.expect (fun x => v.expect (F b x)) := (Law.swap a v (F b)).symm
    simp only [sw] at h₂
    have hrate : G.p * G.operations.expect (fun b => v.expect (L b)) +
        G.p * G.operations.expect (fun b => u.expect (R b)) ≤ r :=
      T.rate n (by omega) m (by omega)
    rw [evolve, evolve, expect_step, expect_step, add_assoc, pow_succ]
    apply add_le_add le_rfl
    change G.p * G.operations.expect (fun b => u.expect fun x => u.expect (F b x)) ≤
      G.p * G.operations.expect (fun b => v.expect fun x => v.expect (F b x)) + _
    linarith only [mul_le_mul_of_nonneg_left h₁ G.valid.1,
      mul_le_mul_of_nonneg_left h₂ G.valid.1, mul_le_mul_of_nonneg_left hrate (pow_nonneg hr0 k)]

include T hr0 in
theorem limit (hr : r < 1) :
    ∃ μ : X → ℝ, (∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 := by
  classical
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
  have hc (x : X) : CauchySeq (fun n => (evolve G M n).mass x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := (decay.eventually (gt_mem_nhds hε)).exists
    have hb (m n : ℕ) (hm : N+k ≤ m) (hn : N+k ≤ n) :
        (evolve G M m).mass x ≤ (evolve G M n).mass x + r^k :=
      T.comparison hr0 k m n hm hn _ fun _ => by split <;> simp
    refine ⟨N+k, fun m hm n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    change r^k < ε at hk
    constructor <;> linarith [hb m n hm hn, hb n m hn hm]
  choose μ hμ using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨μ, hμ, hasSum_of_isLUB_of_nonneg 1 (fun x =>
    ge_of_tendsto (hμ x) (Eventually.of_forall fun _ => Law.mass_nonneg _ _)) ?_⟩
  constructor
  · rintro _ ⟨s, rfl⟩
    apply le_of_tendsto (tendsto_finsetSum s fun x _ => hμ x)
    exact Eventually.of_forall fun n => by
      rw [← Law.prob_finset]
      exact (Law.prob_bounds _ _).2
  intro b hb
  by_contra! h
  obtain ⟨k, hk⟩ := (decay.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
  obtain ⟨s, ht⟩ := (evolve G M (N+k)).total
  have hle : 1 ≤ (∑ x ∈ s, μ x) + r^k := by
    apply ge_of_tendsto ((tendsto_finsetSum s fun x _ => hμ x).add_const (r^k))
    filter_upwards [eventually_ge_atTop (N+k)] with n hn
    rw [← ht s (by rfl), ← Law.prob_finset, ← Law.prob_finset]
    exact T.comparison hr0 k _ _ le_rfl hn _ fun _ => by split <;> simp
  change r^k < 1-b at hk
  linarith [show ∑ x ∈ s, μ x ≤ b from hb (Set.mem_range_self s)]

end ErasureControl

theorem finiteEntropy_of_tendsto {μ : X → ℝ}
    (hμ : ∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x)))
    (hb : BoundedEntropy G M) : FiniteEntropy μ := by
  obtain ⟨C, hC⟩ := hb
  have hi (u : Law X) (x : X) : 0 ≤ u.mass x * -Real.log (u.mass x) :=
    mul_nonneg (u.mass_nonneg x)
      (neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x)))
  have ht (x : X) : Tendsto (fun n => (evolve G M n).mass x *
      -Real.log ((evolve G M n).mass x)) atTop (𝓝 (μ x * -Real.log (μ x))) := by
    simpa only [mul_neg, Function.comp_apply] using (Real.continuous_mul_log.continuousAt.tendsto.comp (hμ x)).neg
  apply summable_of_sum_le (c := C) (fun x =>
    ge_of_tendsto (ht x) (Eventually.of_forall fun n => hi _ _))
  intro s
  apply le_of_tendsto (tendsto_finsetSum s fun x _ => ht x)
  apply Eventually.of_forall
  intro n
  apply le_trans _ (hC n)
  obtain ⟨t, h⟩ := (evolve G M n).finite_sum
  classical
  unfold entropy
  rw [h (s ∪ t) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ => hi _ _

namespace HornTable

variable [Fintype E] {EG : EGraph M E} {N : ℕ}
  (T : HornTable G M EG (fun _ => ()) N)
  {r : ℝ} (hr0 : 0 ≤ r) (hs : T.weightedRate (EG.iter G N) (fun _ => 1) () ≤ r)

private def control (hs : T.weightedRate (EG.iter G N) (fun _ => 1) () ≤ r) : ErasureControl G M N r where
  keepL b y := T.keepL b y y
  keepR b x := T.keepR b x x
  eraseL b y h x z := by
    obtain ⟨e, he, _, rfl⟩ := not_not.mp h
    exact T.eqL b () e he z (T.memL b () e he z rfl) x (T.memL b () e he x rfl)
  eraseR b x h y z := by
    obtain ⟨e, he, _, rfl⟩ := not_not.mp h
    exact T.eqR b () e he z (T.memR b () e he z rfl) y (T.memR b () e he y rfl)
  rate n hn m hm := by
    classical
    let u := evolve G M m
    let v := evolve G M n
    let L := fun b y => if T.keepL b y y then (1 : ℝ) else 0
    let R := fun b x => if T.keepR b x x then (1 : ℝ) else 0
    obtain ⟨x, _⟩ : ∃ x : X, True := by
      obtain ⟨s, ht⟩ := u.total
      have hh := ht s (by rfl)
      by_contra! h
      have : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => h x
      simp [this] at hh
    have hl : G.p * G.operations.expect (fun b => v.expect (L b)) ≤
        T.weightedRateL (EG.iter G N) (fun _ => 1) () :=
      (T.survival G.valid.1 _ (fun _ => zero_lt_one) n (by omega)).1 () x rfl
    have hr : G.p * G.operations.expect (fun b => u.expect (R b)) ≤
        T.weightedRateR (EG.iter G N) (fun _ => 1) () :=
      (T.survival G.valid.1 _ (fun _ => zero_lt_one) m (by omega)).2 () x rfl
    exact (add_le_add hl hr).trans hs

include hr0 hs in
/-- Uniform comparison of any two late iterates on all tests valued in [0,1]. -/
theorem scalar_comparison (k m n : ℕ) (hm : N + k ≤ m) (hn : N + k ≤ n)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (evolve G M m).expect f ≤ (evolve G M n).expect f + r^k :=
  (T.control hs).comparison hr0 k m n hm hn f hf

include hr0 hs in
theorem scalar_limit (hr : r < 1) :
    ∃ μ : X → ℝ, (∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 :=
  (T.control hs).limit hr0 hr

include hr0 hs in
theorem scalar_finite_limit (hr : r < 1) (hp : 0 < G.p) (hl : G.p < 1) :
    ∃ μ : X → ℝ, (∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  obtain ⟨μ, hμ, hsum⟩ := T.scalar_limit hr0 hs hr
  exact ⟨μ, hμ, hsum, finiteEntropy_of_tendsto hμ (T.boundedEntropy hp hl
    (fun _ => 1) (fun _ => zero_lt_one) hr0 hr (fun _ => by simpa using hs))⟩

end HornTable

end Hstar.Diffusion.Quadratic
