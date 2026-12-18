module

public import Hstar.Diffusion.Quadratic.FiberCollapse
public import Hstar.Diffusion.Quadratic.Growth
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# Fiber-mass bounds for two-sided erasure, Horn absorption, and combinator K

Instantiates `FiberCollapse` with reusable constructors for:
1. Arbitrary right- and left-fiber collapse (covering total erasure and
   Horn-conditional absorption such as `y ≤ x → x ⊔ y = x`).
2. Two-sided total erasure (`p * (2 - m_L - m_R) < 1 → BoundedEntropy`).
3. Higher-order erasure from the `K` combinator (`K x y = x`), showing that
   the infinite family `{K x}` contributes at least `p * ρ(app) * m(K)` to
   the left-erasing probability on any algebra validating `K x y = x`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X ι : Type}

/-- Right-fiber mass lower bound: if `M.op b x y'` is constant over `y' ∈ S`
and equals `M.op b x y`, then `(step G M u).mass (M.op b x y)` captures the
full mass `u.prob S`. -/
theorem mass_op_fiberR_le (G : Grammar A B) (M : Algebra A B X) (u : Law X)
    (b : B) (x y : X) (S : Set X) (hS : ∀ y' ∈ S, M.op b x y' = M.op b x y) :
    G.p * (G.operations.mass b * (u.mass x * u.prob S)) ≤ (step G M u).mass (M.op b x y) := by
  classical
  unfold Law.mass
  rw [expect_step]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
    ((reset G M).mass_nonneg (M.op b x y))) (mul_le_mul_of_nonneg_left ?_ G.valid.1)
  have h1 : G.operations.mass b * (u.mass x * u.prob S) =
      G.operations.expect (fun c => u.expect fun z => u.expect fun w =>
        if c = b ∧ z = x ∧ w ∈ S then 1 else 0) := by
    rw [← Law.expect_single]
    congr 1; funext c
    by_cases hc : c = b
    · simp only [hc, true_and, ↓reduceIte]
      rw [← Law.expect_single]
      congr 1; funext z
      by_cases hz : z = x
      · simp [hz, Law.prob]
      · simp [hz, Law.expect_const]
    · simp [hc, Law.expect_const]
  change G.operations.mass b * (u.mass x * u.prob S) ≤ _
  rw [h1]
  apply Law.mono; intro c; apply Law.mono; intro z; apply Law.mono; intro w
  split
  · next h =>
    rcases h with ⟨rfl, rfl, hw⟩
    simp [hS w hw]
  · split <;> simp

/-- Left-fiber mass lower bound: if `M.op b x' y` is constant over `x' ∈ S`
and equals `M.op b x y`, then `(step G M u).mass (M.op b x y)` captures the
full mass `u.prob S`. -/
theorem mass_op_fiberL_le (G : Grammar A B) (M : Algebra A B X) (u : Law X)
    (b : B) (x y : X) (S : Set X) (hS : ∀ x' ∈ S, M.op b x' y = M.op b x y) :
    G.p * (G.operations.mass b * (u.prob S * u.mass y)) ≤ (step G M u).mass (M.op b x y) := by
  classical
  unfold Law.mass
  rw [expect_step]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
    ((reset G M).mass_nonneg (M.op b x y))) (mul_le_mul_of_nonneg_left ?_ G.valid.1)
  have h1 : G.operations.mass b * (u.prob S * u.mass y) =
      G.operations.expect (fun c => u.expect fun z => u.expect fun w =>
        if c = b ∧ z ∈ S ∧ w = y then 1 else 0) := by
    rw [← Law.expect_single]
    congr 1; funext c
    by_cases hc : c = b
    · simp only [hc, true_and, ↓reduceIte]
      have hinner : (fun z => u.expect fun w => if z ∈ S ∧ w = y then (1 : ℝ) else 0) =
          (fun z => (if z ∈ S then (1 : ℝ) else 0) * u.mass y) := by
        funext z
        by_cases hz : z ∈ S
        · simp [hz, Law.mass]
        · simp [hz, Law.expect_const]
      rw [hinner]
      obtain ⟨s, hs⟩ := u.finite_sum
      simp only [hs s (Finset.Subset.refl s), Law.prob, Finset.sum_mul, mul_assoc]
    · simp [hc, Law.expect_const]
  change G.operations.mass b * (u.prob S * u.mass y) ≤ _
  rw [h1]
  apply Law.mono; intro c; apply Law.mono; intro z; apply Law.mono; intro w
  split
  · next h =>
    rcases h with ⟨rfl, hz, rfl⟩
    simp [hS z hz]
  · split <;> simp

/-- General two-sided absorption data for a single law `u`:
for each `(b, x)` a right-absorbed set `absorbR b x` on which `M.op b x` is constant,
and for each `(b, y)` a left-absorbed set `absorbL b y` on which `M.op b · y` is constant,
each carrying mass at least `floor > 0` whenever triggered. -/
structure AbsorptionStep (M : Algebra A B X) (u : Law X) where
  absorbR : B → X → Set X
  absorbL : B → X → Set X
  eqR : ∀ b x, ∀ y ∈ absorbR b x, ∀ y' ∈ absorbR b x, M.op b x y' = M.op b x y
  eqL : ∀ b y, ∀ x ∈ absorbL b y, ∀ x' ∈ absorbL b y, M.op b x' y = M.op b x y
  floor : ℝ
  floor_pos : 0 < floor
  floor_le_one : floor ≤ 1
  probR_ge : ∀ b x y, y ∈ absorbR b x → floor ≤ u.prob (absorbR b x)
  probL_ge : ∀ b x y, x ∈ absorbL b y → floor ≤ u.prob (absorbL b y)

/-- Any `AbsorptionStep` yields a `FiberStep` that drops `-log u(x)` when `x ∈ absorbL b y`
and drops `-log u(y)` when `y ∈ absorbR b x` (choosing one side if both hold),
with uniform additive slack `-log floor`. -/
def AbsorptionStep.toFiberStep {G : Grammar A B} {M : Algebra A B X} {u : Law X}
    (hp : 0 < G.p) (A' : AbsorptionStep M u) : FiberStep G M u where
  keepL b x y := x ∉ A'.absorbL b y ∨ y ∈ A'.absorbR b x
  keepR b x y := y ∉ A'.absorbR b x
  slack := -Real.log A'.floor
  slack_nonneg := neg_nonneg.mpr (Real.log_nonpos A'.floor_pos.le A'.floor_le_one)
  bound b x y hb hx hy := by
    classical
    by_cases hr : y ∈ A'.absorbR b x
    · simp only [hr, or_true, not_true_eq_false, ↓reduceIte, add_zero]
      have hprob : A'.floor ≤ u.prob (A'.absorbR b x) := A'.probR_ge b x y hr
      have hmass := mass_op_fiberR_le G M u b x y (A'.absorbR b x) (A'.eqR b x y hr)
      have hpos : 0 < G.p * (G.operations.mass b * (u.mass x * A'.floor)) :=
        mul_pos hp (mul_pos hb (mul_pos hx A'.floor_pos))
      have hle : G.p * (G.operations.mass b * (u.mass x * A'.floor)) ≤
          (step G M u).mass (M.op b x y) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprob hx.le) hb.le) hp.le).trans hmass
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx A'.floor_pos)).ne',
        Real.log_mul hb.ne' (mul_pos hx A'.floor_pos).ne',
        Real.log_mul hx.ne' A'.floor_pos.ne'] at hlog
      linarith
    · by_cases hl : x ∈ A'.absorbL b y
      · simp only [hr, hl, not_true_eq_false, not_false_eq_true, or_self, ↓reduceIte, add_zero]
        have hprob : A'.floor ≤ u.prob (A'.absorbL b y) := A'.probL_ge b x y hl
        have hmass := mass_op_fiberL_le G M u b x y (A'.absorbL b y) (A'.eqL b y x hl)
        have hpos : 0 < G.p * (G.operations.mass b * (A'.floor * u.mass y)) :=
          mul_pos hp (mul_pos hb (mul_pos A'.floor_pos hy))
        have hle : G.p * (G.operations.mass b * (A'.floor * u.mass y)) ≤
            (step G M u).mass (M.op b x y) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprob hy.le) hb.le) hp.le).trans hmass
        have hlog := Real.log_le_log hpos hle
        rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos A'.floor_pos hy)).ne',
          Real.log_mul hb.ne' (mul_pos A'.floor_pos hy).ne',
          Real.log_mul A'.floor_pos.ne' hy.ne'] at hlog
        linarith
      · simp only [hr, hl, not_false_eq_true, or_false, ↓reduceIte]
        have hmass := mass_op_le G M u b x y
        have hpos : 0 < G.p * (G.operations.mass b * (u.mass x * u.mass y)) :=
          mul_pos hp (mul_pos hb (mul_pos hx hy))
        have hlog := Real.log_le_log hpos hmass
        rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
          Real.log_mul hb.ne' (mul_pos hx hy).ne',
          Real.log_mul hx.ne' hy.ne'] at hlog
        have hslack : 0 ≤ -Real.log A'.floor :=
          neg_nonneg.mpr (Real.log_nonpos A'.floor_pos.le A'.floor_le_one)
        linarith

/-- Full set of left-erasing elements for binary operation `b` in `M`. -/
def leftErasers (M : Algebra A B X) (b : B) : Set X :=
  {x | ∀ y z, M.op b x y = M.op b x z}

/-- Full set of right-erasing elements for binary operation `b` in `M`. -/
def rightErasers (M : Algebra A B X) (b : B) : Set X :=
  {y | ∀ x z, M.op b x y = M.op b z y}

open Classical in
/-- Two-sided total erasure bound on any algebra `M`: if left-erasing and
right-erasing probabilities eventually stay above `mL` and `mR` with
`G.p * (2 - mL - mR) < 1` (and whenever both sides erase simultaneously, the
left-erasing set has mass at least `c > 0`), then finite-time entropy is
uniformly bounded. -/
theorem twoSidedErasing_boundedEntropy (G : Grammar A B) (M : Algebra A B X)
    (hp : 0 < G.p) (hl : G.p < 1)
    (KL KR : B → Set X)
    (hKL : ∀ b x, x ∈ KL b → ∀ y z, M.op b x y = M.op b x z)
    (hKR : ∀ b y, y ∈ KR b → ∀ x z, M.op b x y = M.op b z y)
    {mL mR c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {N : ℕ}
    (hmL : ∀ n ≥ N, mL ≤ G.operations.expect fun b => (evolve G M n).prob (KL b))
    (hmR : ∀ n ≥ N, mR ≤ G.operations.expect fun b => (evolve G M n).prob (KR b))
    (hboth : ∀ n ≥ N, ∀ b x y, x ∈ KL b → y ∈ KR b → c ≤ (evolve G M n).prob (KL b))
    (hsub : G.p * (2 - mL - mR) < 1) :
    BoundedEntropy G M := by
  have expect_sub {Y : Type} (v : Law Y) (f g : Y → ℝ) :
      v.expect (fun y => f y - g y) = v.expect f - v.expect g := by
    obtain ⟨s, hs⟩ := v.finite_sum
    rw [hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  let r : ℝ := max 0 (G.p * (2 - mL - mR))
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt zero_lt_one hsub
  have hstep : ∀ n ≥ N, ∀ i : Unit,
      partEntropy (fun _ : X => ()) (evolve G M (n + 1)) i ≤
        (productionEntropy G + G.p * (-Real.log c)) +
          ∑ j : Unit, (G.p * (1 - mR) + G.p * (1 - mL)) *
            partEntropy (fun _ : X => ()) (evolve G M n) j := by
    intro n hn i
    let u := evolve G M n
    have hslack : 0 ≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc0.le hc1)
    let F : FiberStep G M u := {
      keepL := fun b _ y => y ∉ KR b
      keepR := fun b x _ => x ∉ KL b
      slack := -Real.log c
      slack_nonneg := hslack
      bound := fun b x y hb hx hy => by
        by_cases hxL : x ∈ KL b
        · by_cases hyR : y ∈ KR b
          · simp only [hxL, hyR, not_true_eq_false, ↓reduceIte, add_zero]
            have hmass : G.p * (G.operations.mass b * u.prob (KL b)) ≤
                (step G M u).mass (M.op b x y) := by
              unfold Law.mass
              rw [expect_step]
              refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
                ((reset G M).mass_nonneg (M.op b x y))) (mul_le_mul_of_nonneg_left ?_ G.valid.1)
              have h1 : G.operations.mass b * u.prob (KL b) =
                  G.operations.expect (fun b' => u.expect fun x' => u.expect fun _ =>
                    if b' = b ∧ x' ∈ KL b then 1 else 0) := by
                rw [← Law.expect_single]
                congr 1; funext b'
                by_cases hb' : b' = b
                · simp only [hb', true_and, ↓reduceIte]
                  unfold Law.prob
                  congr 1; funext x'
                  by_cases hx' : x' ∈ KL b <;> simp [hx', Law.expect_const]
                · simp [hb', Law.expect_const]
              change G.operations.mass b * u.prob (KL b) ≤ _
              rw [h1]
              apply Law.mono; intro b'; apply Law.mono; intro x'; apply Law.mono; intro y'
              split
              · next h =>
                rcases h with ⟨rfl, hx'⟩
                have heq : M.op b' x' y' = M.op b' x y :=
                  (hKL b' x' hx' y' y).trans (hKR b' y hyR x' x)
                simp [heq]
              · split <;> simp
            have hle : G.p * (G.operations.mass b * c) ≤ (step G M u).mass (M.op b x y) :=
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hboth n hn b x y hxL hyR) hb.le) hp.le).trans hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb hc0)) hle
            rw [Real.log_mul hp.ne' (mul_pos hb hc0).ne', Real.log_mul hb.ne' hc0.ne'] at hlog
            linarith
          · simp only [hxL, hyR, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
            have hmass := mass_op_fiberR_le G M u b x y Set.univ fun y' _ => hKL b x hxL y' y
            have huniv : u.prob Set.univ = 1 := by simp [Law.prob, Law.expect_const]
            rw [huniv, mul_one] at hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb hx)) hmass
            rw [Real.log_mul hp.ne' (mul_pos hb hx).ne', Real.log_mul hb.ne' hx.ne'] at hlog
            linarith
        · by_cases hyR : y ∈ KR b
          · simp only [hxL, hyR, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
            have hmass := mass_op_fiberL_le G M u b x y Set.univ fun x' _ => hKR b y hyR x' x
            have huniv : u.prob Set.univ = 1 := by simp [Law.prob, Law.expect_const]
            rw [huniv, one_mul] at hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb hy)) hmass
            rw [Real.log_mul hp.ne' (mul_pos hb hy).ne', Real.log_mul hb.ne' hy.ne'] at hlog
            linarith
          · simp only [hxL, hyR, not_false_eq_true, ↓reduceIte]
            have hmass := mass_op_le G M u b x y
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hx hy))) hmass
            rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
              Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne'] at hlog
            linarith
    }
    have hL : ∀ i j x, (fun _ : X => ()) x = j →
        G.p * G.operations.expect (fun b => u.expect fun y =>
          if () = i ∧ F.keepL b x y then 1 else 0) ≤ G.p * (1 - mR) := by
      intro i j x _
      cases i
      have hinner : ∀ b, u.expect (fun y => if True ∧ y ∉ KR b then (1 : ℝ) else 0) =
          1 - u.prob (KR b) := by
        intro b
        have hfun : (fun y => if True ∧ y ∉ KR b then (1 : ℝ) else 0) =
            (fun y => (1 : ℝ) - if y ∈ KR b then 1 else 0) := by
          funext y; by_cases hy : y ∈ KR b <;> simp [hy]
        rw [hfun, expect_sub, Law.expect_const]
        rfl
      have h1 : G.operations.expect (fun b => u.expect fun y =>
          if () = () ∧ F.keepL b x y then (1 : ℝ) else 0) =
          1 - G.operations.expect (fun b => u.prob (KR b)) := by
        have : (fun b => u.expect fun y => if () = () ∧ F.keepL b x y then (1 : ℝ) else 0) =
            (fun b => 1 - u.prob (KR b)) := funext fun b => by
          simpa only [F, true_and] using hinner b
        rw [this, expect_sub, Law.expect_const]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith [hmR n hn]) hp.le
    have hR : ∀ i j y, (fun _ : X => ()) y = j →
        G.p * G.operations.expect (fun b => u.expect fun x =>
          if () = i ∧ F.keepR b x y then 1 else 0) ≤ G.p * (1 - mL) := by
      intro i j y _
      cases i
      have hinner : ∀ b, u.expect (fun x => if True ∧ x ∉ KL b then (1 : ℝ) else 0) =
          1 - u.prob (KL b) := by
        intro b
        have hfun : (fun x => if True ∧ x ∉ KL b then (1 : ℝ) else 0) =
            (fun x => (1 : ℝ) - if x ∈ KL b then 1 else 0) := by
          funext x; by_cases hx : x ∈ KL b <;> simp [hx]
        rw [hfun, expect_sub, Law.expect_const]
        rfl
      have h1 : G.operations.expect (fun b => u.expect fun x =>
          if () = () ∧ F.keepR b x y then (1 : ℝ) else 0) =
          1 - G.operations.expect (fun b => u.prob (KL b)) := by
        have : (fun b => u.expect fun x => if () = () ∧ F.keepR b x y then (1 : ℝ) else 0) =
            (fun b => 1 - u.prob (KL b)) := funext fun b => by
          simpa only [F, true_and] using hinner b
        rw [this, expect_sub, Law.expect_const]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith [hmL n hn]) hp.le
    exact partEntropy_step_le G M (fun _ => ()) u hp hl F
      (fun _ _ => G.p * (1 - mR)) (fun _ _ => G.p * (1 - mL))
      (fun i j x h => by convert hL i j x h)
      (fun i j y h => by convert hR i j y h) i
  exact boundedEntropy_of_matrix G M (fun _ => ())
    (fun _ _ => G.p * (1 - mR) + G.p * (1 - mL))
    (fun _ => productionEntropy G + G.p * (-Real.log c)) N hstep
    (fun _ => 1) (fun _ => zero_lt_one) hr0 hr1
    (fun _ => by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul, mul_one]
      have : G.p * (1 - mR) + G.p * (1 - mL) = G.p * (2 - mL - mR) := by ring
      rw [this]
      exact le_max_right _ _)

/-- Higher-order erasure from the `K` combinator (`K x y = x`):
on any algebra validating `∀ x y, M.op app (M.op app K x) y = x`, every partial
application `M.op app K x` is a left-eraser for `app`, so the left-erasing
probability of `step G M u` is at least `G.p * G.operations.mass app * u.mass K`. -/
theorem kCombinator_erasing_prob_le (G : Grammar A B) (M : Algebra A B X)
    (app : B) (K : X) (hK : ∀ x y, M.op app (M.op app K x) y = x) (u : Law X) :
    G.p * G.operations.mass app * u.mass K ≤ (step G M u).prob (leftErasers M app) := by
  classical
  unfold Law.prob
  rw [expect_step]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
    ((reset G M).prob_bounds _).1) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  have h1 : G.operations.mass app * u.mass K =
      G.operations.expect (fun b => u.expect fun x => u.expect fun _ =>
        if b = app ∧ x = K then 1 else 0) := by
    rw [← Law.expect_single]
    congr 1; funext b
    by_cases hb : b = app
    · simp only [hb, true_and, ↓reduceIte]
      unfold Law.mass
      congr 1; funext x
      by_cases hx : x = K <;> simp [hx, Law.expect_const]
    · simp [hb, Law.expect_const]
  rw [h1]
  apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
  split
  · next h =>
    rcases h with ⟨rfl, rfl⟩
    have her : M.op b x y ∈ leftErasers M b := fun z w => by rw [hK y z, hK y w]
    simp [her]
  · split <;> simp

/-- On any algebra with a generator `k` satisfying `K x y = x` for binary operation `app`,
the infinite family `{K x}` forces a strict improvement over `2 * p < 1` for `BoundedEntropy`. -/
theorem kCombinator_boundedEntropy (G : Grammar A B) (M : Algebra A B X)
    (hp : 0 < G.p) (hl : G.p < 1)
    (app : B) (k : A) (hK : ∀ x y, M.op app (M.op app (M.gen k) x) y = x)
    (hsub : G.p * (2 - G.operations.mass app *
      (G.p * G.operations.mass app * ((1 - G.p) * G.generators.mass k))) < 1) :
    BoundedEntropy G M := by
  let KL : B → Set X := fun b => leftErasers M b
  let KR : B → Set X := fun _ => ∅
  apply twoSidedErasing_boundedEntropy G M hp hl KL KR
    (fun b x hx => hx) (fun _ _ hy => hy.elim)
    zero_lt_one le_rfl (N := 2)
    (mL := G.operations.mass app *
      (G.p * G.operations.mass app * ((1 - G.p) * G.generators.mass k)))
    (mR := 0)
  · intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    have hK_mass : (1 - G.p) * G.generators.mass k ≤ (evolve G M (n'' + 1)).mass (M.gen k) :=
      mass_gen_le G M (evolve G M n'') k
    have her : G.p * G.operations.mass app * ((1 - G.p) * G.generators.mass k) ≤
        (evolve G M (n'' + 1 + 1)).prob (KL app) :=
      (mul_le_mul_of_nonneg_left hK_mass
        (mul_nonneg hp.le (G.operations.mass_nonneg app))).trans
        (kCombinator_erasing_prob_le G M app (M.gen k) hK (evolve G M (n'' + 1)))
    have hsingle : G.operations.mass app * (evolve G M (n'' + 1 + 1)).prob (KL app) ≤
        G.operations.expect fun b => (evolve G M (n'' + 1 + 1)).prob (KL b) := by
      classical
      rw [← Law.expect_single]
      apply Law.mono; intro b
      by_cases hb : b = app
      · simp [hb]
      · simp [hb, ((evolve G M (n'' + 1 + 1)).prob_bounds _).1]
    exact (mul_le_mul_of_nonneg_left her (G.operations.mass_nonneg app)).trans hsingle
  · intro n _
    have h0 : (G.operations.expect fun b => (evolve G M n).prob (KR b)) = 0 := by
      have : (fun b => (evolve G M n).prob (KR b)) = fun _ => 0 := funext fun _ => by
        simp [KR, Law.prob, Law.expect_const]
      rw [this, Law.expect_const]
    linarith
  · intro _ _ _ _ _ _ hy; exact hy.elim
  · linarith

end Hstar.Diffusion.Quadratic
