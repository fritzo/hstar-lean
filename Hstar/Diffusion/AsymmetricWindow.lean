module

public import Hstar.Diffusion.BehavioralSearch
public import Hstar.Markov.HittingBudget
import Hstar.Constants

/-!
# A finite asymmetric loss window for behavioral search

A three-state path joins two sound states through a high-prior false
positive. Separate losses can make the target a stationary majority
while preserving entry to the bridge and reducing backtracking.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.AsymmetricWindow

open Observation.Behavior ReversibleChain

/-- State zero is bottom, state one is top, and the target is the constant
combinator, which returns its first argument. -/
noncomputable def read (x : Fin 3) : Observation.Behavior :=
  if x = 0 then ⊥ else if x = 1 then Top.top else Algebra.denote .k

private theorem interior : (⊥ : Observation.Behavior) < read 2 ∧ read 2 < Top.top := by
  change (⊥ : Observation.Behavior) < Algebra.denote .k ∧
    (Algebra.denote .k : Observation.Behavior) < Top.top
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩
  · intro h
    have test := congrArg (fun x => app (app x Top.top) ⊥) h
    rw [bot_apply, bot_apply, k_apply] at test
    exact Observation.Behavior.bot_ne_top test
  · intro h
    have test := congrArg (fun x => app (app x ⊥) ⊥) h
    rw [k_apply, top_apply, top_apply] at test
    exact Observation.Behavior.bot_ne_top test

/-- The unnormalized behavioral weighting at symmetric and asymmetric
penalties is applied to the same base reversible walk. -/
noncomputable def baseFlow (x y : Fin 3) : ℝ :=
  if x ≠ y ∧ (x = 1 ∨ y = 1) then 1 / 32 else 0

noncomputable def base : ReversibleChain (Fin 3) :=
  fillDiagonal (fun x => if x = 1 then 14 / 16 else 1 / 16) baseFlow
    (by intro x; split_ifs <;> norm_num) (by norm_num [Fin.sum_univ_three])
    (by intro x y; unfold baseFlow; split_ifs <;> norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [baseFlow])
    (by intro x; fin_cases x <;> norm_num [baseFlow, Fin.sum_univ_three])

variable (G : GrammarWeights)

/-- The loss at a state, using the constant combinator as the target. -/
noncomputable def loss (falsePositive missed : ℝ) (x : Fin 3) : ℝ :=
  G.behavioralLoss falsePositive missed (read x) (read 2)

private noncomputable def missedDistance : ℝ := G.directedDist (read 2) ⊥
private noncomputable def falseDistance : ℝ := G.directedDist Top.top (read 2)

private theorem loss_zero (a b : ℝ) : loss G a b 0 = b * missedDistance G := by
  change G.behavioralLoss a b ⊥ (read 2) = _
  rw [GrammarWeights.behavioralLoss, G.directedDist_eq_zero_of_le bot_le, mul_zero, zero_add]
  rfl

private theorem loss_one (a b : ℝ) : loss G a b 1 = a * falseDistance G := by
  change G.behavioralLoss a b Top.top (read 2) = _
  rw [GrammarWeights.behavioralLoss, G.directedDist_eq_zero_of_le le_top, mul_zero, add_zero]
  rfl

private theorem loss_two (a b : ℝ) : loss G a b 2 = 0 := by
  simp [loss, GrammarWeights.behavioralLoss, G.directedDist_eq_zero_of_le (le_refl _)]

/-- The comparison run charges the same positive penalty for either kind of error. -/
noncomputable def symmetric : ReversibleChain (Fin 3) := base.tilt (loss G (Real.log 2) (Real.log 2))

/-- Charge enough for false positives to suppress the bridge in stationarity.
Charge enough for misses that the first step into the bridge is downhill. -/
noncomputable def asymmetric (bridgeLoss startLoss : ℝ) : ReversibleChain (Fin 3) :=
  base.tilt (loss G (bridgeLoss / G.directedDist Top.top (read 2))
    (startLoss / G.directedDist (read 2) ⊥))

/-- Hard soundness retains exactly the states below the target. -/
def passing : Set (Fin 3) := {x | read x ≤ read 2}

noncomputable instance : Fintype passing := Fintype.ofFinite _

/-- The start and target belong to the hard restriction. -/
def hardStart : passing := ⟨0, by change (⊥ : Observation.Behavior) ≤ read 2; exact bot_le⟩

def hardTarget : passing := ⟨2, by change read 2 ≤ read 2; exact le_rfl⟩

noncomputable def hard : ReversibleChain passing := base.condition passing ⟨hardStart, hardStart.property⟩

private theorem hard_misses (n : ℕ) :
    hard.hitBy {hardTarget} n hardStart = 0 := by
  have apart : hardStart ≠ hardTarget := by decide
  have states (x : passing) : x = hardStart ∨ x = hardTarget := by
    rcases x with ⟨x, hx⟩
    fin_cases x
    · exact Or.inl (Subtype.ext rfl)
    · exact False.elim (not_le_of_gt interior.2 hx)
    · exact Or.inr (Subtype.ext rfl)
  have off : hard.kernel hardStart hardTarget = 0 := by
    have condition := base.condition_kernel_ne passing ⟨hardStart, hardStart.property⟩ apart
    rw [show hard.kernel hardStart hardTarget = base.kernel 0 2 from condition]
    change base.kernel 0 2 = 0
    norm_num [base, kernel, fillDiagonal, baseFlow]
  have diag : hard.kernel hardStart hardStart = 1 := by
    have complete : (Finset.univ : Finset passing) = {hardStart, hardTarget} := by
      ext x
      rcases states x with rfl | rfl <;> simp
    have row := hard.kernel_sum hardStart
    rw [complete, Finset.sum_insert (by simpa using apart), Finset.sum_singleton, off, add_zero] at row
    exact row
  have outside : hardStart ∉ ({hardTarget} : Finset passing) := by simpa using apart
  induction n with
  | zero => simp [hitBy, survival, outside]
  | succ n ih =>
    rw [hard.hitBy_succ_of_not_mem {hardTarget} outside n]
    have point (x : passing) : hard.kernel hardStart x * hard.hitBy {hardTarget} n x = 0 := by
      rcases states x with rfl | rfl
      · rw [diag, ih, mul_zero]
      · rw [off, zero_mul]
    simp only [point, Finset.sum_const_zero]

private theorem reweight_edges (w : Fin 3 → ℝ) (pos : ∀ x, 0 < w x) :
    let C := base.reweight w pos
    C.kernel 0 1 = (1 / 2) * min 1 (w 1 / w 0) ∧
      C.kernel 1 0 = (1 / 28) * min 1 (w 0 / w 1) ∧
      C.kernel 1 2 = (1 / 28) * min 1 (w 2 / w 1) ∧ C.kernel 0 2 = 0 := by
  dsimp only [reweight]
  simp only [base.reweightOn_kernel_ne _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    base.reweightOn_kernel_ne _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    base.reweightOn_kernel_ne _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    base.reweightOn_kernel_ne _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 2), Function.Embedding.refl_apply]
  norm_num [base, kernel, fillDiagonal, baseFlow]

private theorem path_hitBy_three (C : ReversibleChain (Fin 3)) (off : C.kernel 0 2 = 0) :
    C.hitBy {2} 3 0 = C.kernel 0 1 * C.kernel 1 2 *
      (3 - C.kernel 0 1 - C.kernel 1 0 - C.kernel 1 2) := by
  have outside0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have outside1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have inside : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by simp
  have h00 : C.hitBy {2} 0 0 = 0 := by simp [hitBy, survival, outside0]
  have h01 : C.hitBy {2} 0 1 = 0 := by simp [hitBy, survival, outside1]
  have h10 : C.hitBy {2} 1 0 = 0 := by
    rw [C.hitBy_succ_of_not_mem {2} outside0 0]
    simp [Fin.sum_univ_three, h00, h01, off]
  have h11 : C.hitBy {2} 1 1 = C.kernel 1 2 := by
    rw [C.hitBy_succ_of_not_mem {2} outside1 0]
    simp [Fin.sum_univ_three, h00, h01, C.hitBy_eq_one _ inside]
  have h20 : C.hitBy {2} 2 0 = C.kernel 0 1 * C.kernel 1 2 := by
    rw [C.hitBy_succ_of_not_mem {2} outside0 1]
    simp [Fin.sum_univ_three, h10, h11, off]
  have h21 : C.hitBy {2} 2 1 = C.kernel 1 1 * C.kernel 1 2 + C.kernel 1 2 := by
    rw [C.hitBy_succ_of_not_mem {2} outside1 1]
    simp [Fin.sum_univ_three, h10, h11, C.hitBy_eq_one _ inside]
  have row0 := C.kernel_sum 0
  have row1 := C.kernel_sum 1
  rw [Fin.sum_univ_three, off, add_zero] at row0
  rw [Fin.sum_univ_three] at row1
  have diag0 : C.kernel 0 0 = 1 - C.kernel 0 1 := by linarith
  have diag1 : C.kernel 1 1 = 1 - C.kernel 1 0 - C.kernel 1 2 := by linarith
  rw [C.hitBy_succ_of_not_mem {2} outside0 2, Fin.sum_univ_three,
    h20, h21, off, zero_mul, add_zero, diag0, diag1]
  ring

private theorem exp_neg_log_of_pos {x : ℝ} (hx : 0 < x) : Real.exp (-Real.log x) = x⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hx]

private theorem mass_majority (w : Fin 3 → ℝ) (pos : ∀ x, 0 < w x) (x : Fin 3)
    (more : base.mean w < 2 * (base.mass x * w x)) : 1 / 2 < (base.reweight w pos).mass x := by
  rw [reweight, reweightOn_mass, Function.Embedding.refl_apply]
  apply (lt_div_iff₀ (base.mean_pos w pos)).mpr
  linarith

/-- Symmetric tilt leaves the false positive a stationary majority.
Asymmetric tilt gives the target a stationary majority and a strictly
higher probability of hitting it by step three. Hard soundness makes
every finite-horizon hit impossible from the sound start. -/
theorem asymmetric_window (critical : 4 * G.app * G.leafWeight ≤ 1)
    {bridgeLoss startLoss : ℝ} (enoughFalse : Real.log 32 ≤ bridgeLoss)
    (enoughMissed : bridgeLoss + Real.log 4 ≤ startLoss) :
    1 / 2 < (symmetric G).mass 1 ∧ 1 / 2 < (asymmetric G bridgeLoss startLoss).mass 2 ∧
      (symmetric G).hitBy {2} 3 0 < (asymmetric G bridgeLoss startLoss).hitBy {2} 3 0 ∧
      ∀ n, hard.hitBy {hardTarget} n hardStart = 0 := by
  let logTwo := Real.log 2
  let symWeight (x : Fin 3) := Real.exp (-loss G logTwo logTwo x)
  let asymWeight (x : Fin 3) := Real.exp (-loss G (bridgeLoss / G.directedDist Top.top (read 2))
    (startLoss / G.directedDist (read 2) ⊥) x)
  have symPos (x : Fin 3) : 0 < symWeight x := Real.exp_pos _
  have asymPos (x : Fin 3) : 0 < asymWeight x := Real.exp_pos _
  have symTwo : symWeight 2 = 1 := by simp [symWeight, loss_two]
  have asymTwo : asymWeight 2 = 1 := by simp [asymWeight, loss_two]
  have rangeBound (x y : Observation.Behavior) : 0 ≤ G.directedDist x y ∧ G.directedDist x y ≤ 1 := by
    have nonnegative (a b : Observation.Behavior) : 0 ≤ G.directedDist a b := by
      classical
      unfold GrammarWeights.directedDist GrammarWeights.probeMass
      exact tsum_nonneg fun c => by
        split_ifs
        · exact (GrammarWeights.infiniteMass_pos critical c).le
        · exact le_rfl
    exact ⟨nonnegative x y, (le_add_of_nonneg_right (nonnegative y x)).trans
      (GrammarWeights.behavioralDist_le_one critical x y)⟩
  have expBound (d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) : 1 / 2 ≤ Real.exp (-(logTwo * d)) ∧
      Real.exp (-(logTwo * d)) ≤ 1 := by
    have logNonneg : 0 ≤ logTwo := Real.log_nonneg (by norm_num)
    have lower := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right logNonneg hd.2))
    rw [exp_neg_log_of_pos (by norm_num : (0 : ℝ) < 2)] at lower
    refine ⟨by simpa only [one_div] using lower, ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg logNonneg hd.1))
  have s0 : 1 / 2 ≤ symWeight 0 ∧ symWeight 0 ≤ 1 := by
    simpa only [symWeight, loss_zero, missedDistance] using expBound _ (rangeBound (read 2) ⊥)
  have s1 : 1 / 2 ≤ symWeight 1 ∧ symWeight 1 ≤ 1 := by
    simpa only [symWeight, loss_one, falseDistance] using expBound _ (rangeBound Top.top (read 2))
  have miss : missedDistance G ≠ 0 := fun h =>
    (not_le_of_gt interior.1) ((GrammarWeights.directedDist_eq_zero_iff critical _ _).mp h)
  have fp : falseDistance G ≠ 0 := fun h =>
    (not_le_of_gt interior.2) ((GrammarWeights.directedDist_eq_zero_iff critical _ _).mp h)
  have a0 : asymWeight 0 = Real.exp (-startLoss) := by
    dsimp only [asymWeight]
    rw [loss_zero, ← missedDistance, div_mul_cancel₀ _ miss]
  have a1 : asymWeight 1 = Real.exp (-bridgeLoss) := by
    dsimp only [asymWeight]
    rw [loss_one, ← falseDistance, div_mul_cancel₀ _ fp]
  have smallBridge : asymWeight 1 ≤ 1 / 32 := by
    rw [a1, one_div, ← exp_neg_log_of_pos (by norm_num : (0 : ℝ) < 32)]
    exact Real.exp_le_exp.mpr (neg_le_neg enoughFalse)
  have smallStart : asymWeight 0 ≤ asymWeight 1 / 4 := by
    rw [a0, a1]
    have h := Real.exp_le_exp.mpr (neg_le_neg enoughMissed)
    rwa [neg_add, Real.exp_add, exp_neg_log_of_pos (by norm_num : (0 : ℝ) < 4), ← div_eq_mul_inv] at h
  refine ⟨mass_majority symWeight symPos 1 ?_, mass_majority asymWeight asymPos 2 ?_, ?_, hard_misses⟩
  · simp only [mean, Fin.sum_univ_three, symTwo]
    change 1 / 16 * symWeight 0 + 14 / 16 * symWeight 1 + 1 / 16 * 1 < 2 * (14 / 16 * symWeight 1)
    linarith [s0.2, s1.1]
  · simp only [mean, Fin.sum_univ_three, asymTwo]
    change 1 / 16 * asymWeight 0 + 14 / 16 * asymWeight 1 + 1 / 16 * 1 < 2 * (1 / 16 * 1)
    linarith only [smallStart, smallBridge]
  · obtain ⟨sp, sr, sq, soff⟩ := reweight_edges symWeight symPos
    obtain ⟨ap, ar, aq, aoff⟩ := reweight_edges asymWeight asymPos
    change (base.reweight symWeight symPos).hitBy {2} 3 0 < (base.reweight asymWeight asymPos).hitBy {2} 3 0
    rw [path_hitBy_three _ soff, path_hitBy_three _ aoff, sp, sr, sq, ap, ar, aq]
    rw [asymTwo, symTwo]
    have forward : min 1 (asymWeight 1 / asymWeight 0) = 1 :=
      min_eq_left ((le_div_iff₀ (asymPos 0)).mpr (by linarith only [smallStart, (asymPos 1).le]))
    have finish : min 1 (1 / asymWeight 1) = 1 :=
      min_eq_left ((le_div_iff₀ (asymPos 1)).mpr (by linarith only [smallBridge]))
    have back : min 1 (asymWeight 0 / asymWeight 1) ≤ 1 / 4 :=
      (min_le_right _ _).trans ((div_le_iff₀ (asymPos 1)).mpr (by linarith only [smallStart]))
    have qMin : min 1 (1 / symWeight 1) = 1 :=
      min_eq_left ((le_div_iff₀ (symPos 1)).mpr (by simpa using s1.2))
    have rMin : 1 / 2 ≤ min 1 (symWeight 0 / symWeight 1) :=
      le_min (by norm_num) ((le_div_iff₀ (symPos 1)).mpr (by linarith [s0.1, s1.2]))
    have pMin : 0 ≤ min 1 (symWeight 1 / symWeight 0) :=
      le_min zero_le_one (div_nonneg (symPos 1).le (symPos 0).le)
    rw [qMin, forward, finish]
    set p := min 1 (symWeight 1 / symWeight 0) with hp
    set r := min 1 (symWeight 0 / symWeight 1) with hr
    have pLe : p ≤ 1 := min_le_left _ _
    have rLe : r ≤ 1 := min_le_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr pLe) (sub_nonneg.mpr rLe),
      mul_nonneg (sub_nonneg.mpr pLe) (sub_nonneg.mpr pLe)]

end Hstar.Diffusion.AsymmetricWindow
