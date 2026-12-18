module

public import Hstar.Diffusion.Quadratic.Erasing
public import Hstar.Diffusion.Quadratic.LimitEntropy
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# Demand-aware lower expectations and convergence for left-erasing equations
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

namespace Erasing

variable {M : Algebra A B X} (K : Erasing M) (G : Grammar A B)

open Classical in
/-- Demand-aware lower expectation: when the left argument erases the right,
the output resolves immediately without requiring the right argument to resolve. -/
def cut : ℕ → (X → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => (1 - G.p) * (reset G M).expect f +
      G.p * G.operations.expect (fun b => cut n fun x =>
        if x ∈ K.erases b then f (K.target b x) else cut n fun y => f (M.op b x y))

theorem cut_mono (n : ℕ) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    K.cut G n f ≤ K.cut G n g := by
  classical
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cut, cut]
    refine add_le_add (mul_le_mul_of_nonneg_left (Law.mono _ h) (sub_nonneg.mpr G.valid.2))
      (mul_le_mul_of_nonneg_left (G.operations.mono fun b => ih fun x => ?_) G.valid.1)
    split
    · exact h _
    · exact ih fun y => h _

theorem cut_mul (n : ℕ) (f : X → ℝ) (c : ℝ) :
    K.cut G n (fun x => f x * c) = K.cut G n f * c := by
  classical
  have mul {Y : Type} (u : Law Y) (g : Y → ℝ) :
      u.expect (fun y => g y * c) = u.expect g * c := by
    obtain ⟨s, hs⟩ := u.finite_sum
    simp only [hs s (by rfl), Finset.sum_mul, mul_assoc]
  induction n generalizing f with
  | zero => simp [cut]
  | succ n ih =>
    rw [cut, cut]
    have hinner : ∀ b,
        (fun x => if x ∈ K.erases b then f (K.target b x) * c
          else K.cut G n fun y => f (M.op b x y) * c) =
        (fun x => (if x ∈ K.erases b then f (K.target b x)
          else K.cut G n fun y => f (M.op b x y)) * c) := by
      intro b
      funext x
      split <;> simp [ih]
    simp_rw [hinner, ih, mul]
    ring

theorem cut_add (n : ℕ) (f g : X → ℝ) :
    K.cut G n (fun x => f x + g x) = K.cut G n f + K.cut G n g := by
  classical
  induction n generalizing f g with
  | zero => simp [cut]
  | succ n ih =>
    rw [cut, cut, cut]
    have hinner : ∀ b,
        (fun x => if x ∈ K.erases b then f (K.target b x) + g (K.target b x)
          else K.cut G n fun y => f (M.op b x y) + g (M.op b x y)) =
        (fun x => (if x ∈ K.erases b then f (K.target b x)
          else K.cut G n fun y => f (M.op b x y)) +
          (if x ∈ K.erases b then g (K.target b x)
          else K.cut G n fun y => g (M.op b x y))) := by
      intro b
      funext x
      split <;> simp [ih]
    simp_rw [hinner, ih, Law.expect_add]
    ring

@[simp] theorem cut_zero (n : ℕ) : K.cut G n (fun _ => 0) = 0 := by
  simpa using K.cut_mul G n (fun _ => 0) 0

theorem cut_nonneg (n : ℕ) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ K.cut G n f := by
  rw [← K.cut_zero G n]
  exact K.cut_mono G n h

theorem cut_increasing {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    Monotone (fun n => K.cut G n f) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing f with
  | zero => exact K.cut_nonneg G 1 h
  | succ n ih =>
    conv_lhs => rw [cut]
    conv_rhs => rw [cut]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (G.operations.mono fun b => ?_) G.valid.1)
    refine (ih (fun x => by
      split
      · exact h _
      · exact K.cut_nonneg G n fun y => h _)).trans (K.cut_mono G _ fun x => ?_)
    split
    · exact le_rfl
    · exact ih fun y => h _

theorem cut_le (n : ℕ) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    K.cut G n f ≤ (evolve G M n).expect f := by
  classical
  induction n generalizing f with
  | zero =>
    change 0 ≤ _
    rw [← (evolve G M 0).expect_const 0]
    exact Law.mono _ h
  | succ n ih =>
    rw [cut, evolve, expect_step]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (G.operations.mono fun b => ?_) G.valid.1)
    refine (ih (fun x => by
      split
      · exact h _
      · exact K.cut_nonneg G n fun y => h _)).trans (Law.mono _ fun x => ?_)
    split
    · next hx =>
      have heq : (evolve G M n).expect (fun y => f (M.op b x y)) = f (K.target b x) := by
        simp only [K.eq_target b x hx, Law.expect_const]
      rw [heq]
    · exact ih fun y => h _

theorem cut_sum (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Finset X, K.cut G n f = ∑ x ∈ s, K.cut G n (atom x) * f x := by
  classical
  obtain ⟨s, hs⟩ := (evolve G M n).finite_sum
  let g := fun y => ∑ x ∈ s, atom x y * f x
  have he : ∀ y, g y = if y ∈ s then f y else 0 := by
    intro y
    simp [g, atom, ite_mul]
  have h : ∀ y, 0 ≤ f y - g y := by
    intro y
    rw [he]
    split <;> simp [hf]
  have hz : (evolve G M n).expect (fun y => f y - g y) = 0 := by
    rw [hs s (by rfl)]
    exact Finset.sum_eq_zero fun y hy => by simp [he, hy]
  have eq := le_antisymm ((K.cut_le G n h).trans_eq hz) (K.cut_nonneg G n h)
  refine ⟨s, ?_⟩
  have aux (t : Finset X) : K.cut G n (fun y => ∑ x ∈ t, atom x y * f x) =
      ∑ x ∈ t, K.cut G n (atom x) * f x := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih => simp only [Finset.sum_insert hx, K.cut_add, K.cut_mul, ih]
  rw [← aux]
  have hh := K.cut_add G n (fun y => f y - g y) g
  simpa only [sub_add_cancel, eq, zero_add] using hh

/-- Total resolved mass at depth `n` under the demand-aware cut. -/
def resolved (n : ℕ) : ℝ := K.cut G n (fun _ => 1)

open Classical in
/-- Resolved erasing probability at depth `n`. -/
def mass (n : ℕ) : ℝ :=
  G.operations.expect fun b => K.cut G n fun x => if x ∈ K.erases b then 1 else 0

/-- Limiting resolved erasing probability. -/
def limitMass : ℝ := ⨆ n, K.mass G n

/-- Exact retained mass for binary weight `p` and erasing probability `m`. -/
def retention (p m : ℝ) : ℝ := if p * (2 - m) ≤ 1 then 1 else (1 - p + p * m) / p

theorem resolved_bounds (n : ℕ) : 0 ≤ K.resolved G n ∧ K.resolved G n ≤ 1 :=
  ⟨K.cut_nonneg G n (fun _ => zero_le_one),
    (K.cut_le G n (fun _ => zero_le_one)).trans_eq (Law.expect_const _ _)⟩

theorem mass_le_prob (n : ℕ) : K.mass G n ≤ K.prob G (evolve G M n) := by
  classical
  unfold mass prob
  exact G.operations.mono fun b => K.cut_le G n fun x => by split <;> simp

theorem mass_bounds (n : ℕ) : 0 ≤ K.mass G n ∧ K.mass G n ≤ K.resolved G n := by
  classical
  constructor
  · unfold mass
    rw [← G.operations.expect_const 0]
    exact G.operations.mono fun b => K.cut_nonneg G n fun x => by split <;> simp
  · unfold mass resolved
    rw [← G.operations.expect_const (K.cut G n (fun _ => 1))]
    exact G.operations.mono fun b => K.cut_mono G n fun x => by split <;> simp

theorem mass_increasing : Monotone (K.mass G) := by
  classical
  intro i j hij
  unfold mass
  exact G.operations.mono fun b =>
    K.cut_increasing G (fun x => by split <;> simp) hij

theorem mass_le_limitMass (n : ℕ) : K.mass G n ≤ K.limitMass G :=
  le_ciSup ⟨1, by rintro _ ⟨k, rfl⟩; exact (K.mass_bounds G k).2.trans (K.resolved_bounds G k).2⟩ n

theorem mass_tendsto : Tendsto (K.mass G) atTop (𝓝 (K.limitMass G)) :=
  tendsto_atTop_ciSup (K.mass_increasing G)
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (K.mass_bounds G k).2.trans (K.resolved_bounds G k).2⟩

theorem limitMass_bounds : 0 ≤ K.limitMass G ∧ K.limitMass G ≤ 1 :=
  ⟨(K.mass_bounds G 0).1.trans (K.mass_le_limitMass G 0),
    le_of_tendsto (K.mass_tendsto G)
      (Eventually.of_forall fun n => (K.mass_bounds G n).2.trans (K.resolved_bounds G n).2)⟩

theorem resolved_succ (n : ℕ) :
    K.resolved G (n + 1) =
      1 - G.p + G.p * (K.mass G n + (K.resolved G n - K.mass G n) * K.resolved G n) := by
  classical
  have hconst : ∀ c : ℝ, K.cut G n (fun _ => c) = K.resolved G n * c := by
    intro c
    simpa only [one_mul, resolved] using K.cut_mul G n (fun _ => 1) c
  have hsub : ∀ b,
      K.cut G n (fun x => if x ∈ K.erases b then (1 : ℝ) else K.resolved G n) =
        K.cut G n (fun x => if x ∈ K.erases b then 1 else 0) +
          (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) *
            K.resolved G n := by
    intro b
    have hsplit : (fun x => if x ∈ K.erases b then (1 : ℝ) else K.resolved G n) =
        (fun x => (if x ∈ K.erases b then (1 : ℝ) else 0) +
          (if x ∈ K.erases b then (0 : ℝ) else 1) * K.resolved G n) := by
      funext x
      by_cases hx : x ∈ K.erases b <;> simp [hx]
    have hcomp : K.cut G n (fun x => if x ∈ K.erases b then (1 : ℝ) else 0) +
        K.cut G n (fun x => if x ∈ K.erases b then (0 : ℝ) else 1) = K.resolved G n := by
      rw [← K.cut_add]
      unfold resolved
      congr 1
      funext x
      by_cases hx : x ∈ K.erases b <;> simp [hx]
    rw [hsplit, K.cut_add, K.cut_mul]
    rw [show K.cut G n (fun x => if x ∈ K.erases b then (0 : ℝ) else 1) =
      K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0) by linarith]
  unfold resolved
  rw [cut, Law.expect_const, mul_one]
  congr 1
  congr 1
  have hinner : (fun b => K.cut G n fun x =>
      if x ∈ K.erases b then (1 : ℝ) else K.cut G n fun _ => 1) =
      (fun b => K.cut G n (fun x => if x ∈ K.erases b then 1 else 0) +
        (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) *
          K.resolved G n) := by
    funext b
    exact hsub b
  rw [hinner, Law.expect_add]
  congr 1
  obtain ⟨s, hs⟩ := G.operations.finite_sum
  rw [hs s (by rfl)]
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hdiff : (∑ b ∈ s, G.operations.mass b *
      (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0))) =
      (∑ b ∈ s, G.operations.mass b * K.resolved G n) -
      (∑ b ∈ s, G.operations.mass b * K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff, ← hs s (by rfl), ← hs s (by rfl), Law.expect_const]
  rfl

theorem retention_le_one {p m : ℝ} (hp : 0 ≤ p) : retention p m ≤ 1 := by
  unfold retention
  split
  · exact le_rfl
  · next h =>
    have hp' : 0 < p := by
      rcases hp.eq_or_lt with rfl | hpos
      · simp at h
      · exact hpos
    exact (div_le_iff₀ hp').mpr (by linarith)

theorem resolved_le (n : ℕ) :
    K.resolved G n ≤ retention G.p (K.limitMass G) := by
  unfold retention
  split
  · exact (K.resolved_bounds G n).2
  · next h =>
    have hp : 0 < G.p := by
      rcases G.valid.1.eq_or_lt with hz | hpos
      · simp [← hz] at h
      · exact hpos
    have hm_le := K.limitMass_bounds G
    let q := (1 - G.p + G.p * K.limitMass G) / G.p
    have hq0 : 0 ≤ q := div_nonneg (by nlinarith [G.valid.2]) hp.le
    have hq1 : q ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have hq_eq : 1 - G.p + G.p * (K.limitMass G + (q - K.limitMass G) * q) = q := by
      have hmul : G.p * q = 1 - G.p + G.p * K.limitMass G := mul_div_cancel₀ _ hp.ne'
      have h1 : G.p * q ^ 2 = (1 - G.p + G.p * K.limitMass G) * q := by
        calc G.p * q ^ 2 = (G.p * q) * q := by ring
          _ = (1 - G.p + G.p * K.limitMass G) * q := by rw [hmul]
      linarith
    induction n with
    | zero => exact hq0
    | succ n ih =>
      rw [K.resolved_succ G n]
      have htn := K.resolved_bounds G n
      have hmn := K.mass_le_limitMass G n
      have h1 : K.mass G n * (1 - K.resolved G n) ≤ K.limitMass G * (1 - K.resolved G n) :=
        mul_le_mul_of_nonneg_right hmn (by linarith)
      have h2 : K.limitMass G + (K.resolved G n - K.limitMass G) * K.resolved G n ≤
          K.limitMass G + (q - K.limitMass G) * q := by
        have hdiff : 0 ≤ q - K.resolved G n := sub_nonneg.mpr ih
        have hqm : K.limitMass G ≤ q := by
          rw [show q = (1 - G.p + G.p * K.limitMass G) / G.p from rfl, le_div_iff₀ hp]
          nlinarith [G.valid.2]
        nlinarith [mul_nonneg hdiff (show 0 ≤ q + K.resolved G n - K.limitMass G by linarith)]
      have h3 : K.mass G n + (K.resolved G n - K.mass G n) * K.resolved G n ≤
          K.limitMass G + (q - K.limitMass G) * q := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h3 hp.le]

theorem resolved_tendsto :
    Tendsto (K.resolved G) atTop (𝓝 (retention G.p (K.limitMass G))) := by
  let t := ⨆ n, K.resolved G n
  have ht : Tendsto (K.resolved G) atTop (𝓝 t) :=
    tendsto_atTop_ciSup (K.cut_increasing G fun _ => zero_le_one)
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (K.resolved_bounds G n).2⟩
  have hb : t ≤ retention G.p (K.limitMass G) :=
    le_of_tendsto ht (Eventually.of_forall (K.resolved_le G))
  have hnext := (tendsto_add_atTop_iff_nat 1).mpr ht
  simp only [K.resolved_succ G] at hnext
  have hm := K.mass_tendsto G
  have heq : t = 1 - G.p + G.p * (K.limitMass G + (t - K.limitMass G) * t) :=
    tendsto_nhds_unique hnext
      (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (hm.add ((ht.sub hm).mul ht))))
  suffices t = retention G.p (K.limitMass G) by rwa [← this]
  apply le_antisymm hb
  by_contra! hh
  have ht1 : t < 1 := hh.trans_le (retention_le_one G.valid.1)
  have hfac : G.p * t < 1 - G.p + G.p * K.limitMass G := by
    unfold retention at hh
    split at hh
    · by_cases hz : G.p = 0
      · simp [hz]
      · have hpos := lt_of_le_of_ne G.valid.1 (Ne.symm hz)
        nlinarith [mul_lt_mul_of_pos_left ht1 hpos]
    · next h =>
      have hp : 0 < G.p := by
        rcases G.valid.1.eq_or_lt with hz | hpos
        · simp [← hz] at h
        · exact hpos
      linarith [(lt_div_iff₀ hp).mp hh]
  nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hfac)]

/-- Demand-aware lower limit mass at each atom. -/
def lowerMass (x : X) : ℝ := ⨆ n, K.cut G n (atom x)

theorem cut_atom_le (n : ℕ) (x : X) :
    K.cut G n (atom x) ≤ (evolve G M n).mass x := K.cut_le G n (atom_nonneg x)

private theorem atom_bdd (x : X) : BddAbove (Set.range fun n => K.cut G n (atom x)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (K.cut_atom_le G n x).trans (Law.mass_le_one _ _)⟩

theorem cut_le_lowerMass (n : ℕ) (x : X) : K.cut G n (atom x) ≤ K.lowerMass G x :=
  le_ciSup (K.atom_bdd G x) n

theorem cut_tendsto (x : X) :
    Tendsto (fun n => K.cut G n (atom x)) atTop (𝓝 (K.lowerMass G x)) :=
  tendsto_atTop_ciSup (K.cut_increasing G (atom_nonneg x)) (K.atom_bdd G x)

theorem lowerMass_nonneg (x : X) : 0 ≤ K.lowerMass G x :=
  K.cut_le_lowerMass G 0 x

theorem lowerMass_le_one (x : X) : K.lowerMass G x ≤ 1 :=
  le_of_tendsto (K.cut_tendsto G x)
    (Eventually.of_forall fun n => (K.cut_atom_le G n x).trans (Law.mass_le_one _ _))

theorem cut_finset (n : ℕ) (s : Finset X) :
    (∑ x ∈ s, K.cut G n (atom x)) ≤ K.resolved G n := by
  classical
  have he : K.cut G n (fun y => if y ∈ s then 1 else 0) =
      ∑ x ∈ s, K.cut G n (atom x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, ← ih, ← K.cut_add]
      congr 1
      funext y
      by_cases hy : y = x <;> simp [atom, hy, hx]
  rw [← he]
  exact K.cut_mono G n fun _ => by split <;> simp

theorem lowerMass_hasSum : HasSum (K.lowerMass G) (retention G.p (K.limitMass G)) := by
  apply hasSum_of_isLUB_of_nonneg _ (K.lowerMass_nonneg G)
  constructor
  · rintro _ ⟨s, rfl⟩
    exact le_of_tendsto (tendsto_finsetSum s fun x _ => K.cut_tendsto G x)
      (Eventually.of_forall fun n => (K.cut_finset G n s).trans (K.resolved_le G n))
  · intro b hb
    apply le_of_tendsto (K.resolved_tendsto G)
    apply Eventually.of_forall
    intro n
    obtain ⟨s, hs⟩ := K.cut_sum G n (fun _ => 1) fun _ => zero_le_one
    simp only [mul_one] at hs
    exact hs.trans_le ((Finset.sum_le_sum fun x _ => K.cut_le_lowerMass G n x).trans
      (hb (Set.mem_range_self s)))

/-- Normalized iterates converge atomwise to the demand-aware lower limit mass. -/
def AtomLimit : Prop :=
  ∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (K.lowerMass G x))

theorem atomLimit_of_finite_upper
    (h : ∀ s : Finset X, ∀ b > retention G.p (K.limitMass G),
      ∀ᶠ n in atTop, (evolve G M n).prob s < b) :
    K.AtomLimit G := by
  classical
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact ((K.cut_tendsto G x).eventually (lt_mem_nhds hb)).mono fun n hn =>
      lt_of_lt_of_le hn (K.cut_atom_le G n x)
  intro b hb
  let q := retention G.p (K.limitMass G)
  let d := (b - K.lowerMass G x) / 3
  have hd : 0 < d := by unfold d; linarith
  have hs : Tendsto (fun s : Finset X => ∑ y ∈ s, K.lowerMass G y) atTop (𝓝 q) :=
    K.lowerMass_hasSum G
  obtain ⟨s, hx, hsum⟩ := ((eventually_ge_atTop ({x} : Finset X)).and
    (hs.eventually (lt_mem_nhds (show q - d < q by linarith)))).exists
  have hxs : x ∈ s := hx (Finset.mem_singleton_self x)
  have ht := tendsto_finsetSum (s.erase x) fun y _ => K.cut_tendsto G y
  filter_upwards [h s (q + d) (by linarith),
    ht.eventually (lt_mem_nhds (show (∑ y ∈ s.erase x, K.lowerMass G y) - d <
      ∑ y ∈ s.erase x, K.lowerMass G y by linarith))] with n hu hl
  rw [Law.prob_finset, ← Finset.add_sum_erase _ _ hxs] at hu
  change q - d < ∑ y ∈ s, K.lowerMass G y at hsum
  rw [← Finset.add_sum_erase _ _ hxs] at hsum
  have hh := Finset.sum_le_sum (s := s.erase x) fun y _ => K.cut_atom_le G n y
  change (∑ y ∈ s.erase x, K.lowerMass G y) - d < ∑ y ∈ s.erase x, K.cut G n (atom y) at hl
  unfold d at *
  linarith

theorem atomLimit_of_le (hp : G.p * (2 - K.limitMass G) ≤ 1) : K.AtomLimit G := by
  apply K.atomLimit_of_finite_upper G
  intro s b hb
  simp only [retention, hp, ↓reduceIte] at hb
  exact Eventually.of_forall fun n => lt_of_le_of_lt ((evolve G M n).prob_bounds _).2 hb

theorem limit_of_le (hp : G.p * (2 - K.limitMass G) ≤ 1) :
    K.AtomLimit G ∧ HasSum (K.lowerMass G) 1 :=
  ⟨K.atomLimit_of_le G hp, by simpa [retention, hp] using K.lowerMass_hasSum G⟩

/-- Sum of absolute differences between `evolve n` and `K.lowerMass`. -/
def discrepancy (n : ℕ) : ℝ := ∑' x, |(evolve G M n).mass x - K.lowerMass G x|

theorem discrepancy_bounds (n : ℕ) :
    1 - retention G.p (K.limitMass G) ≤ K.discrepancy G n ∧
    K.discrepancy G n ≤ 1 + retention G.p (K.limitMass G) - 2 * K.resolved G n := by
  classical
  obtain ⟨s, hs⟩ := K.cut_sum G n (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hs
  let f := fun x => if x ∈ s then K.cut G n (atom x) else 0
  have hf : HasSum f (K.resolved G n) := by
    have he : K.resolved G n = ∑ x ∈ s, f x :=
      hs.trans (Finset.sum_congr rfl fun x hx => by simp [f, hx])
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [f, hx]
  have hu := evolve_total G M n
  have hv := K.lowerMass_hasSum G
  have hh := (hu.add hv).sub (hf.add hf)
  have hle : ∀ x, |(evolve G M n).mass x - K.lowerMass G x| ≤
      (evolve G M n).mass x + K.lowerMass G x - (f x + f x) := by
    intro x
    have ha : f x ≤ K.cut G n (atom x) := by
      unfold f
      split
      · exact le_rfl
      · exact K.cut_nonneg G n (atom_nonneg x)
    rw [abs_le]
    constructor <;> linarith [ha.trans (K.cut_atom_le G n x), ha.trans (K.cut_le_lowerMass G n x)]
  have hsum := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hh.summable
  constructor
  · exact hasSum_le (fun _ => le_abs_self _) (hu.sub hv) hsum.hasSum
  · rw [two_mul]
    exact hasSum_le hle hsum.hasSum hh

theorem discrepancy_tendsto :
    Tendsto (K.discrepancy G) atTop (𝓝 (1 - retention G.p (K.limitMass G))) := by
  have ht : Tendsto (fun n => 1 + retention G.p (K.limitMass G) - 2 * K.resolved G n) atTop
      (𝓝 (1 + retention G.p (K.limitMass G) - 2 * retention G.p (K.limitMass G))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (K.resolved_tendsto G))
  rw [show 1 + retention G.p (K.limitMass G) - 2 * retention G.p (K.limitMass G) =
    1 - retention G.p (K.limitMass G) by ring] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (K.discrepancy_bounds G n).1) (fun n => (K.discrepancy_bounds G n).2)

/-- Below the erasing threshold, finite-time entropy is uniformly bounded on any algebra. -/
theorem boundedEntropy_of_lt (hp : 0 < G.p) (hl : G.p < 1)
    (hpm : G.p * (2 - K.limitMass G) < 1) : BoundedEntropy G M := by
  let δ := (1 - G.p * (2 - K.limitMass G)) / (2 * G.p)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hpm) (by positivity)
  have hev := (K.mass_tendsto G).eventually (lt_mem_nhds (show K.limitMass G - δ < K.limitMass G by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  apply K.boundedEntropy_of_eventually_lt G hp hl (m := K.limitMass G - δ) (N := N)
  · intro n hn
    exact (hN n hn).le.trans (K.mass_le_prob G n)
  · have hmul : G.p * δ = (1 - G.p * (2 - K.limitMass G)) / 2 := by
      dsimp only [δ]
      field_simp [hp.ne']
    linarith

/-- Any atomwise limit under uniformly bounded entropy has finite limiting entropy. -/
theorem finiteEntropy_of_bounded (hl : K.AtomLimit G) (h : Positive G) (hg : Generated M)
    (hb : BoundedEntropy G M) : FiniteEntropy (K.lowerMass G) := by
  obtain ⟨C, hC⟩ := hb
  have hpos : ∀ x, 0 < K.lowerMass G x := by
    intro x
    obtain ⟨k, hk⟩ := hg x
    obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
    exact hc.trans_le (ge_of_tendsto (hl x) ((eventually_ge_atTop k).mono hm))
  have hinfo : ∀ x, 0 ≤ -Real.log (K.lowerMass G x) := fun x =>
    neg_nonneg.mpr (Real.log_nonpos (K.lowerMass_nonneg G x) (K.lowerMass_le_one G x))
  apply summable_of_sum_le (c := C) (fun x => mul_nonneg (K.lowerMass_nonneg G x) (hinfo x))
  intro s
  apply le_of_tendsto (tendsto_finsetSum s fun x _ =>
    (hl x).mul (((hl x).log (hpos x).ne').neg))
  apply Eventually.of_forall
  intro n
  apply le_trans _ (hC n)
  let u := evolve G M n
  obtain ⟨r, hr⟩ := u.finite_sum
  classical
  unfold entropy
  rw [hr (s ∪ r) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ =>
    mul_nonneg (u.mass_nonneg x)
      (neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x)))

theorem finiteEntropy_of_lt (h : Positive G) (hg : Generated M)
    (hpm : G.p * (2 - K.limitMass G) < 1) : FiniteEntropy (K.lowerMass G) :=
  K.finiteEntropy_of_bounded G (K.atomLimit_of_le G hpm.le) h hg
    (K.boundedEntropy_of_lt G h.binary h.nullary hpm)

/-- At or below the erasing threshold, tightness follows from TV convergence whenever
the algebra is generated (so finite balls exhaust the carrier). -/
theorem tight_of_le (hg : Generated M) (hpm : G.p * (2 - K.limitMass G) ≤ 1) :
    Tight G M := by
  intro ε hε
  have hsum : HasSum (K.lowerMass G) 1 := (K.limit_of_le G hpm).2
  have htv : Tendsto (K.discrepancy G) atTop (𝓝 0) := by
    simpa [retention, hpm] using K.discrepancy_tendsto G
  obtain ⟨s, hs⟩ := (hsum.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith))).exists
  have hfin : ∀ᶠ n in atTop, K.discrepancy G n < ε / 2 :=
    htv.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  rw [Filter.eventually_atTop] at hfin
  obtain ⟨N, hN⟩ := hfin
  let r1 := s.sup (minSize M hg)
  let r := max r1 (2 ^ N)
  have hsub : (s : Set X) ⊆ ball M r := fun x hx =>
    (mem_ball_iff M hg x r).mpr ((Finset.le_sup (f := minSize M hg) hx).trans (le_max_left _ _))
  refine ⟨r, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hcov : (evolve G M n).prob (ball M (2 ^ n)) = 1 := by
      clear hs hN hsub r1 r hn hε ε
      induction n with
      | zero =>
        unfold evolve Law.prob reset
        rw [Law.expect_map]
        have h1 : ∀ a, M.gen a ∈ ball M 1 := fun a => ⟨1, le_rfl, .gen a⟩
        simp [h1, Law.expect_const]
      | succ k ih =>
        apply le_antisymm ((evolve G M (k + 1)).prob_bounds _).2
        have h1 : 1 - G.p + G.p * ((evolve G M k).prob (ball M (2 ^ k))) ^ 2 ≤
            (evolve G M (k + 1)).prob (ball M (2 ^ (k + 1))) := by
          classical
          rw [evolve]
          unfold Law.prob
          rw [expect_step]
          have hr : G.generators.expect (fun a =>
              if M.gen a ∈ ball M (2 ^ (k + 1)) then (1 : ℝ) else 0) = 1 := by
            have ha : ∀ a, M.gen a ∈ ball M (2 ^ (k + 1)) := fun a =>
              ⟨1, Nat.one_le_two_pow, .gen a⟩
            simp [ha, Law.expect_const]
          rw [hr, mul_one]
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ G.valid.1
          change ((evolve G M k).prob (ball M (2 ^ k))) ^ 2 ≤ _
          rw [← (evolve G M k).both, ← G.operations.expect_const ((evolve G M k).expect _)]
          apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
          split
          · next hxy =>
            obtain ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩ := hxy
            have hm : M.op b x y ∈ ball M (2 ^ (k + 1)) :=
              ⟨i + j, by rw [Nat.pow_succ]; omega, .op b hx hy⟩
            simp [hm]
          · split <;> simp
        rw [ih] at h1
        linarith
    have hle : (evolve G M n).prob (ball M (2 ^ n)) ≤ (evolve G M n).prob (ball M r) := by
      apply Law.prob_mono
      rintro x ⟨i, hi, hx⟩
      exact ⟨i, hi.trans ((Nat.pow_le_pow_right (by omega) hn).trans (le_max_right _ _)), hx⟩
    linarith
  · have hge : N ≤ n := by omega
    have hdn := hN n hge
    have hsum_diff : (∑ x ∈ s, K.lowerMass G x) - (evolve G M n).prob s ≤ K.discrepancy G n := by
      rw [Law.prob_finset, ← Finset.sum_sub_distrib]
      have h1 : (∑ x ∈ s, (K.lowerMass G x - (evolve G M n).mass x)) ≤
          ∑ x ∈ s, |(evolve G M n).mass x - K.lowerMass G x| :=
        Finset.sum_le_sum fun x _ => by
          rw [abs_sub_comm]
          exact le_abs_self _
      have hsumm : Summable (fun x => |(evolve G M n).mass x - K.lowerMass G x|) := by
        have hle : ∀ x, |(evolve G M n).mass x - K.lowerMass G x| ≤
            (evolve G M n).mass x + K.lowerMass G x := fun x => by
          rw [abs_le]
          constructor <;> linarith [(evolve G M n).mass_nonneg x, K.lowerMass_nonneg G x]
        exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle
          ((evolve_total G M n).add (K.lowerMass_hasSum G)).summable
      exact h1.trans (hsumm.sum_le_tsum s fun x _ => abs_nonneg _)
    have hmono := Law.prob_mono (evolve G M n) hsub
    linarith

end Erasing

end Hstar.Diffusion.Quadratic
