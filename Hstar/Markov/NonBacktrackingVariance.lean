module

public import Hstar.Markov.NonBacktracking
public import Hstar.Markov.StationarySums

/-!
# Comparison of discounted and Poisson equations on oriented edges
-/

@[expose] public noncomputable section

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

private def pair (x y : C.PositiveEdge → ℝ) :=
  ∑ i, C.edgeFlowMass i * x i * y i

private theorem sym (x y) : C.pair x y = C.pair y x :=
  Finset.sum_congr rfl fun i _ => by ring

private def P (i j : C.PositiveEdge) := C.outgoing i.val.1 j

private def Q (i j : C.PositiveEdge) := C.nonBacktrackingKernel.step (C.reverseEdge i) j

private def act (K : C.PositiveEdge → C.PositiveEdge → ℝ) (x : C.PositiveEdge → ℝ)
    (i : C.PositiveEdge) := ∑ j, K i j * x j

private def L (x : C.PositiveEdge → ℝ) := C.act C.P x - C.act C.Q x

private theorem pRow (i) : ∑ j, C.P i j = 1 := by
  simpa [P, C.kernel_sum] using C.outgoing_sum i.val.1 (fun _ => 1)

private theorem qRow (i) : ∑ j, C.Q i j = 1 := C.nonBacktrackingKernel.row_sum _

private theorem pb (i j) : C.edgeFlowMass i * C.P i j = C.edgeFlowMass j * C.P j i := by
  by_cases h : i.val.1 = j.val.1
  · simp [P, outgoing, edgeFlowMass, kernel, h]
    ring
  · simp [P, outgoing, h, Ne.symm h]

private theorem qb (i j) : C.edgeFlowMass i * C.Q i j = C.edgeFlowMass j * C.Q j i := by
  simpa only [Q, C.edgeFlowMass_reverseEdge, reverseEdge_reverseEdge] using
    C.nonBacktrackingKernel_skew_balance (C.reverseEdge i) j

private theorem selfAdj (K : C.PositiveEdge → C.PositiveEdge → ℝ)
    (hb : ∀ i j, C.edgeFlowMass i * K i j = C.edgeFlowMass j * K j i) (x y) :
    C.pair x (C.act K y) = C.pair y (C.act K x) := by
  simp only [pair, act, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination x j * y i * hb j i

private theorem energy (K : C.PositiveEdge → C.PositiveEdge → ℝ)
    (hb : ∀ i j, C.edgeFlowMass i * K i j = C.edgeFlowMass j * K j i)
    (hr : ∀ i, ∑ j, K i j = 1) (x : C.PositiveEdge → ℝ) (s : ℝ) :
    (∑ i, ∑ j, C.edgeFlowMass i * K i j * (x i ^ 2 + x j ^ 2 + s * x i * x j)) =
      2 * C.pair x x + s * C.pair x (C.act K x) := by
  have he : (∑ i, ∑ j, C.edgeFlowMass i * K i j * x i ^ 2) = C.pair x x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hr]
    ring
  have he' : (∑ i, ∑ j, C.edgeFlowMass i * K i j * x j ^ 2) = C.pair x x := by
    rw [← he, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hb]
  simp only [mul_add, Finset.sum_add_distrib, he, he', two_mul]
  congr 1
  simp only [pair, act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem posL (x) : 0 ≤ C.pair x (C.L x) := by
  have h := C.energy C.Q C.qb C.qRow x (-2)
  have h' := C.energy C.P C.pb C.pRow x (-2)
  have he : 2 * C.pair x x + -2 * C.pair x (C.act C.P x) ≤
      2 * C.pair x x + -2 * C.pair x (C.act C.Q x) := by
    rw [← h, ← h']
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      apply le_of_eq
      ring
    apply mul_le_mul_of_nonneg_right _ (by nlinarith [sq_nonneg (x i - x j)])
    apply mul_le_mul_of_nonneg_left _ (C.edgeFlowMass_pos i).le
    unfold P outgoing Q
    split_ifs with hconn
    · exact C.nonBacktrackingKernel_ge_reversible hconn
        (fun heq => hij (Subtype.ext (Prod.ext hconn heq)))
    · exact C.nonBacktrackingKernel.nonneg _ _
  simp only [L, pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at he ⊢
  linarith

private theorem subR (x y z) : C.pair x (y - z) = C.pair x y - C.pair x z := by
  simp only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem subL (x y z) : C.pair (x - y) z = C.pair x z - C.pair y z := by
  rw [C.sym, C.subR, C.sym z x, C.sym z y]

private theorem actSub (K x y) : C.act K (x - y) = C.act K x - C.act K y := by
  funext i
  simp only [act, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem fixP (x) : C.act C.P (C.act C.P x) = C.act C.P x ∧
    C.act C.Q (C.act C.P x) = C.act C.P x := by
  have he (i j : C.PositiveEdge) (h : i.val.1 = j.val.1) :
      C.act C.P x j = C.act C.P x i := by simp only [act, P, h]
  constructor
  · funext i
    change ∑ j, C.P i j * C.act C.P x j = _
    conv_rhs => rw [← one_mul (C.act _ _ _), ← C.pRow i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.val.1 = j.val.1
    · rw [he i j h]
    · simp [P, outgoing, h]
  · funext i
    change ∑ j, C.Q i j * C.act C.P x j = _
    conv_rhs => rw [← one_mul (C.act _ _ _), ← C.qRow i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.val.1 = j.val.1
    · rw [he i j h]
    · rw [Q, C.nonBacktrackingKernel_step_of_not_conn h, zero_mul, zero_mul]

private theorem orth (x y) : C.pair (C.act C.P x) (C.L y) = 0 := by
  rw [L, C.subR, C.selfAdj _ C.pb, C.selfAdj _ C.qb, (C.fixP x).1, (C.fixP x).2,
    sub_self]

private theorem boundL (x) :
    C.pair x (C.L x) ≤ C.pair x x - C.pair (C.act C.P x) (C.act C.P x) := by
  have hh (y) : 0 ≤ 2 * C.pair y y + 2 * C.pair y (C.act C.Q y) := by
    rw [← C.energy _ C.qb C.qRow]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (C.edgeFlowMass_pos i).le (C.nonBacktrackingKernel.nonneg _ _)) ?_
    nlinarith [sq_nonneg (y i + y j)]
  have h := hh (x - C.act C.P x)
  rw [C.actSub, (C.fixP x).2] at h
  simp only [C.subL, C.subR] at h
  rw [C.selfAdj _ C.qb (C.act C.P x), (C.fixP x).2, C.sym (C.act C.P x) x] at h
  rw [C.selfAdj _ C.pb (C.act C.P x) x, (C.fixP x).1] at h
  rw [L, C.subR, C.selfAdj _ C.pb (C.act C.P x), (C.fixP x).1]
  linarith

private theorem normL (x) : C.pair (C.L x) (C.L x) ≤ C.pair x (C.L x) := by
  have h := C.posL (x - C.L x)
  have hh : C.L (x - C.L x) = C.L x - C.L (C.L x) := by
    unfold L
    rw [C.actSub C.P x, C.actSub C.Q x]
    abel
  rw [hh, C.subL, C.subR, C.subR] at h
  have he : C.pair x (C.L (C.L x)) = C.pair (C.L x) (C.L x) := by
    rw [L, C.subR, C.selfAdj _ C.pb, C.selfAdj _ C.qb, ← C.subR]
    rfl
  have hb := C.boundL (C.L x)
  have hn (y) : 0 ≤ C.pair y y := Finset.sum_nonneg fun i _ => by
    rw [mul_assoc]
    exact mul_nonneg (C.edgeFlowMass_pos _).le (mul_self_nonneg _)
  linarith [hn (C.act C.P (C.L x))]

private def rev (x : C.PositiveEdge → ℝ) (i : C.PositiveEdge) := x (C.reverseEdge i)

private theorem revPair (x y) : C.pair (C.rev x) y = C.pair x (C.rev y) := by
  let r := Equiv.mk C.reverseEdge C.reverseEdge C.reverseEdge_reverseEdge C.reverseEdge_reverseEdge
  unfold pair
  rw [← Equiv.sum_comp r]
  simp only [r, Equiv.coe_fn_mk, rev, reverseEdge_reverseEdge, edgeFlowMass_reverseEdge]

private theorem revNorm (x) : C.pair (C.rev x) (C.rev x) = C.pair x x := by
  rw [C.revPair]
  rw [show C.rev (C.rev x) = x by funext i; simp [rev]]

private theorem Lsub (x y) : C.L (x - y) = C.L x - C.L y := by
  unfold L
  rw [C.actSub C.P, C.actSub C.Q]
  abel

private theorem Lsym (x y) : C.pair x (C.L y) = C.pair y (C.L x) := by
  rw [L, L, C.subR, C.subR, C.selfAdj _ C.pb, C.selfAdj _ C.qb]

private theorem compareAux (x y : C.PositiveEdge → ℝ) {t : ℝ} (ht : t ^ 2 ≤ 1)
    (h : ∀ i, C.rev (y - x) i = t * (C.act C.P (y - x) i + C.L x i)) :
    C.pair y (C.L y) ≤ 2 * C.pair y (C.L x) := by
  let z := y - x
  have he : C.pair z z = t ^ 2 *
      (C.pair (C.act C.P z) (C.act C.P z) + C.pair (C.L x) (C.L x)) := by
    rw [← C.revNorm z]
    have ho := C.orth z x
    suffices C.pair (C.rev z) (C.rev z) = t ^ 2 *
        (C.pair (C.act C.P z) (C.act C.P z) + C.pair (C.L x) (C.L x) +
          2 * C.pair (C.act C.P z) (C.L x)) by simpa [ho] using this
    simp only [pair, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show C.rev z i = _ from h i]
    ring
  have hn (w) : 0 ≤ C.pair w w := Finset.sum_nonneg fun i _ => by
    rw [mul_assoc]
    exact mul_nonneg (C.edgeFlowMass_pos _).le (mul_self_nonneg _)
  have hz : C.pair z (C.L z) ≤ C.pair x (C.L x) := by
    have hb := mul_le_of_le_one_left (add_nonneg (hn (C.act C.P z)) (hn (C.L x))) ht
    linarith [C.boundL z, C.normL x]
  unfold z at hz
  rw [C.Lsub, C.subL, C.subR, C.subR, C.Lsym x y] at hz
  linarith

private theorem sourceFix (g : α → ℝ) :
    C.act C.P (g ∘ C.edgeSource) = g ∘ C.edgeSource := by
  funext i
  change ∑ j, C.P i j * g j.val.1 = g i.val.1
  conv_rhs => rw [← one_mul (g _), ← C.pRow i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val.1 = j.val.1
  · rw [h]
  · simp [P, outgoing, h]

private theorem pairEq (a b c : C.PositiveEdge → ℝ) (t : ℝ)
    (h : ∀ i, a i = b i + t * c i) (w) :
    C.pair w a = C.pair w b + t * C.pair w c := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

/-- Weighted outgoing variation of a vertex potential. -/
def turnGain (g : α → ℝ) : ℝ :=
  ∑ i, C.edgeFlowMass i * g i.val.2 *
    ((∑ j, C.outgoing i.val.1 j * g j.val.2) -
     ∑ j, C.nonBacktrackingKernel.step (C.reverseEdge i) j * g j.val.2)

theorem turnGain_nonneg (g : α → ℝ) : 0 ≤ C.turnGain g := C.posL (g ∘ C.edgeTarget)

/-- Quantitative resolvent comparison. At discount one the hypotheses
are Poisson equations. No irreducibility or aperiodicity is required. -/
theorem nonBacktracking_resolvent_le (f g : α → ℝ) (x : C.PositiveEdge → ℝ)
    {t : ℝ} (ht : t ^ 2 ≤ 1)
    (hg : ∀ v, g v = f v + t * ∑ w, C.kernel v w * g w)
    (hx : ∀ i, x i = f i.val.2 + t * ∑ j, C.nonBacktrackingKernel.step i j * x j) :
    (∑ i, C.edgeFlowMass i * f i.val.2 * x i) + t ^ 2 / 2 * C.turnGain g ≤
      ∑ i, C.edgeFlowMass i * f i.val.2 * g i.val.2 := by
  let y := g ∘ C.edgeTarget
  let F := f ∘ C.edgeSource
  have hy (i) : C.rev y i = F i + t * C.act C.P y i := by
    change g i.val.1 = f i.val.1 + t * ∑ j, C.outgoing i.val.1 j * g j.val.2
    rw [C.outgoing_sum, ← hg]
  have hx' (i) : C.rev x i = F i + t * C.act C.Q x i := hx (C.reverseEdge i)
  have hz (i) : C.rev (y - x) i = t * (C.act C.P (y - x) i + C.L x i) := by
    change C.rev y i - C.rev x i = _
    rw [hy, hx', L, C.actSub, Pi.sub_apply, Pi.sub_apply]
    ring
  have hm : C.pair F (y - x) = t * C.pair y (C.L x) := by
    have hh := C.pairEq _ _ _ t hy x
    rw [← C.revPair, C.sym, C.pairEq _ _ _ t hx', C.selfAdj _ C.pb x y] at hh
    rw [L, C.subR, C.subR, C.sym F x, C.sym F y]
    linarith
  have hp : C.act C.P F = F := C.sourceFix f
  have he : C.pair (C.rev F) (y - x) = t ^ 2 * C.pair y (C.L x) := by
    rw [C.revPair]
    have ho := C.orth F x
    rw [hp] at ho
    calc
      _ = t * (C.pair F (C.act C.P (y - x)) + C.pair F (C.L x)) := by
        simp only [pair, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hz]; ring
      _ = _ := by rw [ho, C.selfAdj _ C.pb, hp, C.sym, hm]; ring
  rw [C.subR] at he
  change C.pair (C.rev F) x + t ^ 2 / 2 * C.pair y (C.L y) ≤ C.pair (C.rev F) y
  linarith [mul_le_mul_of_nonneg_left (C.compareAux x y ht hz) (sq_nonneg t)]

private theorem harmonicMean (h : C.PositiveEdge → ℝ)
    (hh : C.nonBacktrackingKernel.transition h = h) :
    C.rev h - C.act C.P h = C.act C.P h - h := by
  let a := C.act C.P h
  let b := C.L h
  have he : C.rev h = a - b := by
    funext i
    have hi : C.act C.Q h i = C.rev h i := congrFun hh (C.reverseEdge i)
    change C.rev h i = C.act C.P h i - (C.act C.P h i - C.act C.Q h i)
    rw [hi]
    ring
  have ho : C.pair a b = 0 := C.orth h h
  have ha : C.pair a a = C.pair h a := by
    unfold a
    rw [C.selfAdj _ C.pb (C.act C.P h) h, (C.fixP h).1]
  have hn := C.revNorm h
  rw [he, C.subL, C.subR, C.subR, C.sym b a, ho] at hn
  have hb : C.pair b b ≤ C.pair h b := C.normL h
  have hz : h - a - b = 0 := by
    apply OracleKernel.moment_zero C.edgeFlowMass_pos
    change C.pair (h - a - b) (h - a - b) ≤ 0
    simp only [C.subL, C.subR]
    rw [C.sym b h, C.sym a h, C.sym b a]
    linarith
  change C.rev h - a = a - h
  rw [he, ← sub_eq_zero.mp hz]
  abel

private theorem liftPoisson (f g : α → ℝ)
    (hg : g - (OracleKernel.ofReversible C).transition g = f) :
    ∃ x, x - C.nonBacktrackingKernel.transition x = f ∘ C.edgeTarget := by
  obtain ⟨x, h, hh, he⟩ := C.nonBacktrackingKernel.decompose C.edgeFlowMass_pos
    C.nonBacktrackingKernel_stationary (f ∘ C.edgeTarget)
  have ha := C.harmonicMean h hh
  let a := C.act C.P h
  have hb : C.rev a = a := by
    have hr := congrArg C.rev ha
    have hr' (u v) : C.rev (u - v) = C.rev u - C.rev v := rfl
    rw [hr', hr', show C.rev (C.rev h) = h by funext i; simp [rev]] at hr
    funext i
    have h₁ := congrFun ha i
    have h₂ := congrFun hr i
    simp only [Pi.sub_apply] at h₁ h₂
    unfold a
    linarith
  have hs (u : α → ℝ) : C.pair (u ∘ C.edgeSource) h = C.pair (u ∘ C.edgeSource) a := by
    unfold a
    rw [C.selfAdj _ C.pb, C.sourceFix, C.sym]
  have ht (u : α → ℝ) : C.pair (u ∘ C.edgeTarget) h = C.pair (u ∘ C.edgeSource) h := by
    change C.pair (C.rev (u ∘ C.edgeSource)) h = _
    have hw := congrArg (C.pair (u ∘ C.edgeSource)) ha
    rw [C.subR, C.subR] at hw
    rw [C.revPair]
    change C.pair _ (C.rev h) - C.pair _ a = C.pair _ a - C.pair _ h at hw
    linarith [hs u]
  have hz : C.pair (f ∘ C.edgeTarget) h = 0 := by
    have hf : f ∘ C.edgeSource = g ∘ C.edgeSource - C.act C.P (g ∘ C.edgeTarget) := by
      funext i
      change f i.val.1 = g i.val.1 - ∑ j, C.outgoing i.val.1 j * g j.val.2
      rw [C.outgoing_sum, ← hg]
      rfl
    rw [ht, hf, C.subL, C.sym _ h, C.sym (C.act C.P _) h, C.selfAdj _ C.pb,
      C.sym h, hs]
    change C.pair _ a - C.pair (C.rev (g ∘ C.edgeSource)) a = 0
    rw [C.revPair, hb, sub_self]
  have ho := C.nonBacktrackingKernel.harmonic_orthogonal C.edgeFlowMass_pos
    C.nonBacktrackingKernel_stationary hh x
  rw [← he] at hz
  have h0 : h = 0 := by
    apply OracleKernel.moment_zero C.edgeFlowMass_pos
    unfold pair at hz
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib] at hz
    unfold OracleKernel.moment at ho ⊢
    linarith
  exact ⟨x, by simpa only [h0, add_zero] using he⟩

open OracleKernel

private theorem marginal (f g : α → ℝ) :
    moment C.edgeFlowMass (f ∘ C.edgeTarget) (g ∘ C.edgeTarget) = moment C.mass f g := by
  have he := sumFiber_mul C.edgeTarget C.edgeFlowMass (fun i => f i * g i)
  simp only [sum_edgeFlowMass_target] at he
  simpa only [moment, Function.comp_apply, mul_assoc] using he.symm

/-- Discounted comparison for every observable, including on disconnected support. -/
theorem discounted_comparison (f : α → ℝ) {t : ℝ} (ht : |t| < 1) :
    ∃ (g : α → ℝ) (x : C.PositiveEdge → ℝ),
      (∀ v, g v = f v + t * ∑ w, C.kernel v w * g w) ∧
      (∀ i, x i = f i.val.2 + t * ∑ j, C.nonBacktrackingKernel.step i j * x j) ∧
      moment C.edgeFlowMass (f ∘ C.edgeTarget) x ≤ moment C.mass f g := by
  obtain ⟨g, hg⟩ := (ofReversible C).discounted_exists f ht
  obtain ⟨x, hx⟩ := C.nonBacktrackingKernel.discounted_exists (f ∘ C.edgeTarget) ht
  refine ⟨g, x, hg, hx, ?_⟩
  rw [← C.marginal]
  exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num))
    (C.turnGain_nonneg g))).trans
    (C.nonBacktracking_resolvent_le f g x (by nlinarith [sq_abs t, abs_nonneg t]) hg hx)

/-- Comparison of the actual limits of stationary sum variances divided by
sample count for centered observables. Positive turn gain implies strict improvement. -/
theorem nonBacktracking_variance_le (f : α → ℝ) {v : ℝ}
    (hv : (ofReversible C).HasVarianceRate C.mass f v) :
    ∃ (w : ℝ) (g : α → ℝ),
      C.nonBacktrackingKernel.HasVarianceRate C.edgeFlowMass (f ∘ C.edgeTarget) w ∧
      g - (ofReversible C).transition g = f ∧ w + C.turnGain g ≤ v ∧ w ≤ v := by
  have hs := ofReversible_stationary C
  obtain ⟨g, hg⟩ := (ofReversible C).poisson_of_rate C.mass_pos hs f hv
  obtain ⟨x, hx⟩ := C.liftPoisson f g hg
  have he := tendsto_nhds_unique hv ((ofReversible C).poisson_rate C.mass_pos hs f g hg)
  refine ⟨_, g, C.nonBacktrackingKernel.poisson_rate C.edgeFlowMass_pos
    C.nonBacktrackingKernel_stationary _ x hx, hg, ?_⟩
  have hb : moment C.edgeFlowMass (f ∘ C.edgeTarget) x + (1 : ℝ) ^ 2 / 2 * C.turnGain g ≤
      moment C.edgeFlowMass (f ∘ C.edgeTarget) (g ∘ C.edgeTarget) := by
    apply C.nonBacktracking_resolvent_le _ _ _ (by norm_num)
    · intro i
      rw [one_mul]
      exact sub_eq_iff_eq_add.mp (congrFun hg i)
    · intro i
      rw [one_mul]
      exact sub_eq_iff_eq_add.mp (congrFun hx i)
  rw [C.marginal] at hb
  rw [C.marginal]
  constructor <;> linarith [C.turnGain_nonneg g]

end Hstar.ReversibleChain
