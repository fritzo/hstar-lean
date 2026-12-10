module

public import Hstar.TypeClosure
public import Hstar.ForMathlib.MarkovTilt
public import Hstar.Bool
public import Hstar.ForMathlib.MarkovHitting
import Hstar.ForMathlib.MarkovSearch

/-!
# Finite quotients by definable type closures

A finite input family projects onto the represented image of a closure in
the observational model. A three-state example uses the Boolean closure
to merge two inputs and strictly improves both variational gap and
stationary mean first-hit time.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Observation.Behavior

open Hstar.ReversibleChain
open Hstar.TypeConstruction (IsClosure)

variable {α : Type*} [Fintype α]

/-- The projection onto the represented image of a cast. -/
def closureImageMap (cast : Behavior) (read : α → Behavior) (x : α) :
    Set.range (fun y => app cast (read y)) := ⟨app cast (read x), x, rfl⟩

omit [Fintype α] in
theorem closureImageMap_surjective (cast : Behavior) (read : α → Behavior) :
    Function.Surjective (closureImageMap cast read) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

omit [Fintype α] in
theorem closureImage_fixed {cast : Behavior} (hc : IsClosure cast) (read : α → Behavior)
    (y : Set.range (fun x => app cast (read x))) : app cast y.val = y.val := by
  obtain ⟨x, eq⟩ := y.property
  rw [← eq]
  exact hc.idempotent _

/-- Project a finite chain by a definable cast, keeping its represented image. -/
noncomputable def closureQuotient (C : ReversibleChain α) (cast : Behavior) (read : α → Behavior)
    [Fintype (Set.range (fun x => app cast (read x)))] :
    ReversibleChain (Set.range (fun x => app cast (read x))) :=
  C.quotient (closureImageMap cast read) (closureImageMap_surjective cast read)

theorem closureQuotient_constants (C : ReversibleChain α) (cast : Behavior) (read : α → Behavior)
    [Fintype (Set.range (fun x => app cast (read x)))] :
    C.spectralGap ≤ (closureQuotient C cast read).spectralGap ∧
    C.logSobolevConst ≤ (closureQuotient C cast read).logSobolevConst :=
  ⟨C.spectralGap_le_quotient _ _, C.logSobolevConst_le_quotient _ _⟩

namespace BoolCastExample

noncomputable def retained : Bool → Behavior := fun b => if b then ⊥ else Top.top

def classOf (x : Fin 3) : Bool := decide (x = 2)

private theorem classOf_surjective : Function.Surjective classOf := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- The three raw inputs are finite expressions for join, TOP, and BOT. -/
def readTerm (x : Fin 3) : Term := if x = 0 then .j else if x = 1 then .top else .bottom

noncomputable def read (x : Fin 3) : Behavior := Algebra.denote (readTerm x)

private theorem retained_injective : Function.Injective retained := by
  intro x y h
  cases x <;> cases y <;> simp [retained, Ne.symm bot_ne_top] at h ⊢

private theorem cast_read (x : Fin 3) : app boolCast (read x) = retained (classOf x) := by
  fin_cases x <;> norm_num [read, readTerm, classOf, retained, boolCast_join, boolCast_bot, boolCast_top]

noncomputable def rawFlow (x y : Fin 3) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / 24 else
  if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 / 6 else 0

/-- Equal masses on join, TOP, and BOT, with two edges in a path. -/
noncomputable def raw : ReversibleChain (Fin 3) :=
  fillDiagonal (fun _ => 1 / 3) rawFlow (by intro; norm_num) (by norm_num [Fin.sum_univ_three])
    (by intro x y; unfold rawFlow; split_ifs <;> norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [rawFlow])
    (by intro x; fin_cases x <;> norm_num [rawFlow, Fin.sum_univ_three])

noncomputable def projected : ReversibleChain Bool := raw.quotient classOf (by exact classOf_surjective)

private theorem mass_projected (b : Bool) : projected.mass b = if b then 1 / 3 else 2 / 3 := by
  classical
  change sumFiber classOf (fun _ => (1 / 3 : ℝ)) b = _
  rw [sumFiber, Finset.sum_filter, Fin.sum_univ_three]
  cases b <;>
    norm_num [classOf]

private theorem flow_projected (x y : Bool) (h : x ≠ y) : projected.flow x y = 1 / 6 := by
  classical
  cases x <;> cases y <;> simp_all [projected, quotient, sumFiber, Finset.sum_filter, Fin.sum_univ_three,
    raw, fillDiagonal, rawFlow, classOf]

private theorem raw_gap_upper : raw.spectralGap ≤ ((3 / 16 : ℝ) : EReal) := by
  let f (x : Fin 3) : ℝ := if x = 0 then 1 else 0
  have var : raw.variance f = 2 / 9 := by
    norm_num [variance, mean, f, raw, fillDiagonal, Fin.sum_univ_three]
  have energy : raw.dirichlet f f = 1 / 24 := by
    norm_num [dirichlet, f, raw, fillDiagonal, rawFlow, Fin.sum_univ_three]
  let ratio (g : {g : Fin 3 → ℝ // 0 < raw.variance g}) : EReal :=
    ↑(raw.dirichlet g.val g.val / raw.variance g.val)
  have bound : raw.spectralGap ≤ ratio ⟨f, by rw [var]; norm_num⟩ :=
    iInf_le ratio ⟨f, by rw [var]; norm_num⟩
  simpa only [ratio, energy, var, show ((1 / 24 : ℝ) / (2 / 9)) = 3 / 16 by norm_num] using bound

private theorem projected_gap_lower : ((3 / 4 : ℝ) : EReal) ≤ projected.spectralGap := by
  apply projected.le_spectralGap_of_flow_lower_bound
  intro x y h
  rw [flow_projected x y h, mass_projected, mass_projected]
  cases x <;> cases y <;> simp_all <;> norm_num

noncomputable def rawHitting (x : Fin 3) : ℝ := if x = 2 then 0 else if x = 0 then 12 else 4
noncomputable def classHitting (b : Bool) : ℝ := if b then 0 else 4

private theorem rawHitting_solution : raw.IsHittingSolution (classOf ⁻¹' {true}) rawHitting := by
  classical
  constructor
  · intro x hx
    fin_cases x <;> norm_num [classOf, rawHitting] at hx
    norm_num [rawHitting]
  · intro x hx
    fin_cases x <;> norm_num [classOf] at hx
    all_goals norm_num [rawHitting, kernel, raw, fillDiagonal, rawFlow, Fin.sum_univ_three]

private theorem projectedHitting_solution : projected.IsHittingSolution {true} classHitting := by
  classical
  constructor
  · intro b hb
    cases b <;> simp_all [classHitting]
  · intro b hb
    cases b
    · have sum := projected.flow_sum false
      have diag : projected.flow false false = 1 / 2 := by
        simp [mass_projected, flow_projected false true (by decide)] at sum
        linarith
      norm_num [classHitting, kernel, mass_projected, diag]
    · simp at hb

/-- The two blocks are exactly the Boolean cast fibers in this example, and
both the gap and the stationary first-hit comparison are strict. -/
theorem strict_bool_quotient :
    (∀ x y, app boolCast (read x) = app boolCast (read y) ↔ classOf x = classOf y) ∧
      raw.spectralGap < projected.spectralGap ∧
      raw.IsHittingSolution (classOf ⁻¹' {true}) rawHitting ∧
      projected.IsHittingSolution {true} classHitting ∧ projected.mean classHitting < raw.mean rawHitting := by
  refine ⟨fun x y => ?_, ?_, rawHitting_solution, projectedHitting_solution, ?_⟩
  · rw [cast_read, cast_read]
    exact retained_injective.eq_iff
  · exact raw_gap_upper.trans_lt (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) projected_gap_lower)
  · norm_num [mean, mass_projected, rawHitting, classHitting, raw, fillDiagonal,
      Fin.sum_univ_three]

/-- Total variation from stationarity after one step from `x`. -/
noncomputable def oneStepDistance {σ : Type*} [Fintype σ] (C : ReversibleChain σ) (x : σ) : ℝ :=
  (∑ y, |C.kernel x y - C.mass y|) / 2

/-- The quotient has mixed to within one quarter in one step from either
start. The raw walk from the join term is still farther away. -/
theorem bool_quotient_oneStepDistance :
    (∀ b, oneStepDistance projected b ≤ 1 / 4) ∧ 1 / 4 < oneStepDistance raw 0 := by
  have crossFalse := flow_projected false true (by decide)
  have crossTrue := flow_projected true false (by decide)
  have falseRow := projected.flow_sum false
  have trueRow := projected.flow_sum true
  simp only [Fintype.sum_bool, crossFalse, crossTrue, mass_projected, Bool.false_eq_true, ite_false, ite_true] at falseRow trueRow
  have diagFalse : projected.flow false false = 1 / 2 := by linarith
  have diagTrue : projected.flow true true = 1 / 6 := by linarith
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> norm_num [oneStepDistance, Fintype.sum_bool, kernel, mass_projected, crossFalse, crossTrue,
      diagFalse, diagTrue, abs_of_nonpos, abs_of_nonneg]
  · norm_num [oneStepDistance, kernel, raw, rawFlow, fillDiagonal, Fin.sum_univ_three, abs_of_nonpos, abs_of_nonneg]

/-- Give the class of the endpoint nine times the weight of the other class. -/
noncomputable def bridgeWeight (b : Bool) : ℝ := if b then 9 else 1

private theorem bridgeWeight_pos (b : Bool) : 0 < bridgeWeight b := by
  cases b <;> norm_num [bridgeWeight]

private theorem sqrt_nine : Real.sqrt (9 : ℝ) = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_one_ninth : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt_nine]

/-- The square-root scores at the bridge state already sum to two. -/
theorem sqrtProposalScore_bridge_row :
    (∑ y, raw.sqrtProposalScore (bridgeWeight ∘ classOf) 1 y) = 2 := by
  norm_num [sqrtProposalScore, kernel, raw, fillDiagonal, rawFlow, Fin.sum_univ_three,
    bridgeWeight, classOf, sqrt_nine]

/-- Doubling Barker's acceptance rule can make the off-diagonal row mass
alone exceed one. -/
theorem twiceBarker_bridge_offDiagonal_row :
    (∑ y : Fin 3, if y = 1 then 0 else
      raw.kernel 1 y * (2 * barkerWeight (bridgeWeight (classOf 1)) (bridgeWeight (classOf y)) /
        bridgeWeight (classOf 1))) = 41 / 40 := by
  norm_num [barkerWeight, kernel, raw, fillDiagonal, rawFlow, Fin.sum_univ_three, bridgeWeight, classOf]

private theorem raw_sqrtMetropolisHastings_edges :
    (raw.sqrtMetropolisHastings (bridgeWeight ∘ classOf) (fun x => bridgeWeight_pos (classOf x))).flow 0 2 = 0 ∧
    (raw.sqrtMetropolisHastings (bridgeWeight ∘ classOf) (fun x => bridgeWeight_pos (classOf x))).flow 1 2 = 3 / 44 := by
  rw [raw.sqrtMetropolisHastings_flow_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
    raw.sqrtMetropolisHastings_flow_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]
  simp only [reweight, reweightOn_mass, Function.Embedding.refl_apply]
  norm_num [mean, kernel, sqrtProposal, sqrtProposalScore, raw, fillDiagonal, rawFlow, Fin.sum_univ_three,
    bridgeWeight, classOf, sqrt_nine, sqrt_one_ninth, min_def]

private theorem projected_sqrtMetropolisHastings_edge :
    (projected.sqrtMetropolisHastings bridgeWeight bridgeWeight_pos).flow false true = 1 / 11 := by
  have crossFalse := flow_projected false true (by decide)
  have crossTrue := flow_projected true false (by decide)
  have falseRow := projected.flow_sum false
  have trueRow := projected.flow_sum true
  simp only [Fintype.sum_bool, crossFalse, crossTrue, mass_projected, Bool.false_eq_true, ite_false, ite_true]
    at falseRow trueRow
  have diagFalse : projected.flow false false = 1 / 2 := by linarith
  have diagTrue : projected.flow true true = 1 / 6 := by linarith
  rw [projected.sqrtMetropolisHastings_flow_ne _ _ (by decide : false ≠ true)]
  simp only [reweight, reweightOn_mass, Function.Embedding.refl_apply]
  norm_num [mean, kernel, sqrtProposal, sqrtProposalScore, diagFalse, diagTrue, crossFalse, crossTrue,
    Fintype.sum_bool, mass_projected, bridgeWeight, sqrt_nine, sqrt_one_ninth, min_def]

/-- With Metropolis–Hastings correction to keep the likelihood-weighted
stationary law, the square-root proposal can fail to commute with quotienting. -/
theorem quotient_sqrtMetropolisHastings_ne :
    (raw.sqrtMetropolisHastings (bridgeWeight ∘ classOf) (by exact fun x => bridgeWeight_pos (classOf x))).quotient
        classOf (by exact classOf_surjective) ≠
      projected.sqrtMetropolisHastings bridgeWeight (by exact bridgeWeight_pos) := by
  intro eq
  have flowEq := congrArg (fun C : ReversibleChain Bool => C.flow false true) eq
  rw [projected_sqrtMetropolisHastings_edge] at flowEq
  have rawZero := raw_sqrtMetropolisHastings_edges.1
  have rawBridge := raw_sqrtMetropolisHastings_edges.2
  norm_num [quotient, sumFiber, Finset.sum_filter, Fin.sum_univ_three, classOf, rawZero, rawBridge] at flowEq

end BoolCastExample
end Hstar.Observation.Behavior
