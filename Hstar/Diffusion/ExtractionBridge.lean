module

public import Hstar.Diffusion.ExtractionTemperature
public import Hstar.ForMathlib.MarkovDecomposition
import Hstar.ForMathlib.MarkovSearch

/-!
# Lifting two-class extraction through rare bridge representatives

Each class has an ordinary representative and a bridge representative.
Within each class a refresh draws a new representative from its conditional
law. Cross-class moves are available at the bridge representatives.
-/

@[expose] public section

open scoped BigOperators
open Hstar.ReversibleChain

namespace Hstar.Diffusion

namespace ExtractionBridge

/-- Each class has total mass one half. Within each class the bridge
representative has conditional mass `ε`. -/
noncomputable def mass (ε : ℝ) (x : Bool × Bool) : ℝ := (if x.2 then ε else 1 - ε) / 2

/-- Symmetric flow of a refresh within a class, or a crossing between bridges. -/
noncomputable def edgeFlow (ε refresh attempt : ℝ) (x y : Bool × Bool) : ℝ :=
  if x.1 = y.1 then
    if x.2 = y.2 then 0 else refresh * ε * (1 - ε) / 2
  else if x.2 && y.2 then attempt * ε / 2 else 0

/-- Refresh with rate `refresh` and attempt a class change at the bridge
with rate `attempt`. The unused probability is holding. -/
noncomputable def chain (ε refresh attempt : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hrefresh : 0 ≤ refresh) (hattempt : 0 ≤ attempt) (hrow : refresh + attempt ≤ 1) :
    ReversibleChain (Bool × Bool) :=
  fillDiagonal (mass ε) (edgeFlow ε refresh attempt)
    (by rintro ⟨_, x⟩; cases x <;> simp [mass] <;> linarith)
    (by simp [mass, Fintype.sum_prod_type]; ring)
    (by
      intro x y
      unfold edgeFlow
      split_ifs <;> positivity)
    (by
      rintro ⟨a, x⟩ ⟨b, y⟩
      cases a <;> cases x <;> cases b <;> cases y <;> rfl)
    (by
      rintro ⟨a, x⟩
      have first := mul_le_mul_of_nonneg_right hrow hε.le
      have second := mul_le_mul_of_nonneg_right hrow (sub_nonneg.mpr hε₁.le)
      have ab := mul_nonneg (mul_nonneg hrefresh hε.le) (sub_nonneg.mpr hε₁.le)
      have ab' := mul_nonneg (mul_nonneg hrefresh hε.le) hε.le
      have ab'' := mul_nonneg (mul_nonneg hrefresh (sub_nonneg.mpr hε₁.le))
        (sub_nonneg.mpr hε₁.le)
      cases a <;> cases x <;> norm_num [mass, edgeFlow, Fintype.sum_prod_type, Fintype.sum_bool]
      all_goals nlinarith [mul_nonneg hattempt (sub_nonneg.mpr hε₁.le)])

theorem classOf_surjective : Function.Surjective (Prod.fst : Bool × Bool → Bool) :=
  fun b => ⟨(b, false), rfl⟩

section Parameters

variable {ε refresh attempt : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hrefresh : 0 ≤ refresh)
variable (hattempt : 0 ≤ attempt) (hrow : refresh + attempt ≤ 1)

local notation "C" => chain ε refresh attempt hε hε₁ hrefresh hattempt hrow
local notation "Q" => ReversibleChain.quotient C Prod.fst classOf_surjective

attribute [local instance 1100] fiberFintype

theorem quotient_mass (b : Bool) : (Q).mass b = 1 / 2 := by
  classical
  cases b <;>
    norm_num [quotient, sumFiber, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      chain, fillDiagonal, mass] <;> ring

theorem quotient_crossing_flow : (Q).flow false true = ε * attempt / 2 := by
  classical
  norm_num [quotient, sumFiber, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    chain, fillDiagonal, edgeFlow]
  ring

theorem quotient_gap : (Q).spectralGap = ((2 * ε * attempt : ℝ) : EReal) := by
  rw [(Q).spectralGap_bool, quotient_mass, quotient_mass, quotient_crossing_flow]
  congr 1
  ring

theorem exitProbability_eq (x : Bool × Bool) :
    (C).exitProbability Prod.fst x = if x.2 then attempt else 0 := by
  classical
  obtain ⟨a, x⟩ := x
  cases a <;> cases x <;> norm_num [exitProbability, crossingFlow, Fintype.sum_prod_type, Fintype.sum_bool,
    chain, fillDiagonal, edgeFlow, mass]
  all_goals field_simp [hε.ne']

theorem maxExitProbability_eq : (C).maxExitProbability Prod.fst = attempt := by
  apply le_antisymm
  · apply ciSup_le
    intro x
    rw [exitProbability_eq]
    split
    · exact le_rfl
    · exact hattempt
  · simpa [exitProbability_eq] using (C).exitProbability_le_max Prod.fst (false, true)

private def fiberLabel (b : Bool) (x : {x : Bool × Bool // x.1 = b}) : Bool := x.val.2

private theorem fiberLabel_bijective (b : Bool) : Function.Bijective (fiberLabel b) := by
  constructor
  · intro x y eq
    exact Subtype.ext (Prod.ext (x.property.trans y.property.symm) eq)
  · intro a
    exact ⟨⟨(b, a), rfl⟩, rfl⟩

private theorem sumFiber_of_injective {α β : Type*} [Fintype α] (q : α → β)
    (injective : Function.Injective q) (f : α → ℝ) (x : α) : sumFiber q f (q x) = f x := by
  classical
  unfold sumFiber
  apply Finset.sum_eq_single x
  · intro y hy ne
    exact (ne (injective (Finset.mem_filter.mp hy).2)).elim
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

theorem fiberChain_gap (b : Bool) : ((C).fiberChain Prod.fst classOf_surjective b).spectralGap = (refresh : EReal) := by
  let x (a : Bool) : {x : Bool × Bool // x.1 = b} := ⟨(b, a), rfl⟩
  let D := (C).fiberChain Prod.fst classOf_surjective b
  let R := D.quotient (fiberLabel b) (fiberLabel_bijective b).surjective
  have labelledMass (a : Bool) : R.mass a = if a then ε else 1 - ε := by
    change sumFiber (fiberLabel b) D.mass (fiberLabel b (x a)) = _
    rw [sumFiber_of_injective _ (fiberLabel_bijective b).injective]
    have value := (C).quotient_mass_mul_fiberChain_mass Prod.fst classOf_surjective b (x a)
    rw [quotient_mass] at value
    change 1 / 2 * D.mass (x a) = mass ε (b, a) at value
    unfold mass at value
    linarith
  have labelledFlow : R.flow false true = refresh * ε * (1 - ε) := by
    change sumFiber (fiberLabel b) (fun z => sumFiber (fiberLabel b) (D.flow z) (fiberLabel b (x true)))
      (fiberLabel b (x false)) = _
    rw [sumFiber_of_injective _ (fiberLabel_bijective b).injective,
      sumFiber_of_injective _ (fiberLabel_bijective b).injective]
    have ne : x false ≠ x true := fun eq => Bool.false_ne_true (congrArg (fiberLabel b) eq)
    have value := (C).quotient_mass_mul_fiberChain_flow_ne Prod.fst classOf_surjective b ne
    rw [quotient_mass] at value
    have edge : (C).flow (b, false) (b, true) = refresh * ε * (1 - ε) / 2 := by
      rw [chain, fillDiagonal_flow_ne _ _ _ _ _ _ _ (by simp)]
      simp [edgeFlow]
    change 1 / 2 * D.flow (x false) (x true) = (C).flow (b, false) (b, true) at value
    rw [edge] at value
    linarith
  change D.spectralGap = _
  rw [← D.spectralGap_quotient_eq_of_bijective _ (fiberLabel_bijective b)]
  change R.spectralGap = _
  rw [R.spectralGap_bool, labelledMass, labelledMass, labelledFlow]
  congr 1
  simp only [Bool.false_eq_true, ite_false, ite_true]
  field_simp [hε.ne', (sub_pos.mpr hε₁).ne']

theorem fiberGap_eq : (C).fiberGap Prod.fst classOf_surjective = (refresh : EReal) := by
  simp only [fiberGap, fiberChain_gap, iInf_const]

/-- The decomposition estimate with exact projection gap, restriction gap,
and maximum exit probability for the bridge model. -/
theorem gap_lower (hrefreshPos : 0 < refresh) (hattemptPos : 0 < attempt) :
    ((min (2 * ε * attempt / 3) (2 * ε * refresh / (3 + 2 * ε)) : ℝ) : EReal) ≤ (C).spectralGap := by
  have lower := (C).spectralGap_ge_decomposition_maxExit Prod.fst classOf_surjective
    (projection := 2 * ε * attempt) (restriction := refresh) (by positivity) hrefreshPos
    (by rw [quotient_gap]) (by rw [fiberGap_eq])
  rw [maxExitProbability_eq] at lower
  have factor : 2 * ε * attempt * refresh / (3 * attempt + 2 * ε * attempt) =
      2 * ε * refresh / (3 + 2 * ε) := by
    have pos : 0 < 3 + 2 * ε := by positivity
    rw [show 3 * attempt + 2 * ε * attempt = (3 + 2 * ε) * attempt by ring]
    field_simp [hattemptPos.ne', pos.ne']
  rwa [factor] at lower

/-- A test function supported on the ordinary representatives gives this
upper bound, regardless of the crossing rate at the bridges. -/
theorem gap_upper : (C).spectralGap ≤ ((ε * refresh : ℝ) : EReal) := by
  let f (x : Bool × Bool) : ℝ := if x.2 then 0 else if x.1 then 1 else -1
  have var : (C).variance f = 1 - ε := by
    norm_num [variance, mean, f, chain, fillDiagonal, mass, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  have energy : (C).dirichlet f f = ε * refresh * (1 - ε) := by
    norm_num [dirichlet, f, chain, fillDiagonal, edgeFlow, Fintype.sum_prod_type, Fintype.sum_bool]
    exact Or.inl (mul_comm refresh ε)
  let ratio (g : {g // 0 < (C).variance g}) : EReal := (((C).dirichlet g.val g.val / (C).variance g.val : ℝ) : EReal)
  apply (iInf_le ratio ⟨f, var.symm ▸ sub_pos.mpr hε₁⟩).trans_eq
  simp only [ratio, var, energy, mul_div_cancel_right₀ _ (sub_pos.mpr hε₁).ne']

/-- Even with positive within-class and crossing rates, the product of the
projection and restriction gaps can exceed the raw gap. -/
theorem gap_lt_gap_product (hrefreshPos : 0 < refresh) (fast : 1 / 2 < attempt) :
    (C).spectralGap < (Q).spectralGap * (C).fiberGap Prod.fst classOf_surjective := by
  rw [quotient_gap, fiberGap_eq, ← EReal.coe_mul]
  refine (gap_upper hε hε₁ hrefresh hattempt hrow).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  have scale := mul_pos (mul_pos hε hrefreshPos) (show 0 < 2 * attempt - 1 by linarith)
  nlinarith only [scale]

end Parameters

/-- A lift of the geometric two-class extraction model. The conditional
bridge mass is four-thirds of the extraction flip probability, and a
bridge crosses with probability three quarters. -/
theorem exists_geometric_lift (r refresh : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (sPos : 0 < refresh) (sBound : refresh ≤ 1 / 4) :
    ∃ D : ReversibleChain (Bool × Bool),
      D.quotient Prod.fst classOf_surjective = geometricQuotient r hr.le hr₁.le ∧
      ((min (2 * geometricExtraction r 1 / 3)
        (2 * ((4 / 3) * geometricExtraction r 1) * refresh / (3 + 2 * ((4 / 3) * geometricExtraction r 1))) : ℝ) :
        EReal) ≤ D.spectralGap := by
  let p := geometricExtraction r 1
  let ε := (4 / 3) * p
  have hp : 0 < p := by
    simp only [p, geometricExtraction, pow_one]
    exact mul_pos (sub_pos.mpr hr₁) hr
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε < 1 := by
    dsimp [ε, p, geometricExtraction]
    nlinarith [sq_nonneg (r - 1 / 2)]
  have hrow : refresh + 3 / 4 ≤ 1 := by linarith
  let D := chain ε refresh (3 / 4) hε hε₁ sPos.le (by norm_num) hrow
  refine ⟨D, ?_, ?_⟩
  · apply ext_of_flow_ne
    · funext b
      exact quotient_mass _ _ _ _ _ b
    · intro b c h
      have forward : (D.quotient Prod.fst classOf_surjective).flow false true =
          (geometricQuotient r hr.le hr₁.le).flow false true := by
        rw [show (D.quotient Prod.fst classOf_surjective).flow false true = ε * (3 / 4) / 2 from
          quotient_crossing_flow _ _ _ _ _]
        change ε * (3 / 4) / 2 = (1 / 2) * p
        dsimp [ε]
        ring
      cases b <;> cases c
      · exact (h rfl).elim
      · exact forward
      · rw [(D.quotient Prod.fst classOf_surjective).flow_symm true false,
          (geometricQuotient r hr.le hr₁.le).flow_symm true false]
        exact forward
      · exact (h rfl).elim
  · have lower : ((min (2 * ε * (3 / 4) / 3) (2 * ε * refresh / (3 + 2 * ε)) : ℝ) : EReal) ≤
        D.spectralGap :=
      gap_lower _ _ _ _ _ sPos (by norm_num)
    have factor : 2 * ε * (3 / 4) = 2 * p := by dsimp [ε]; ring
    rwa [factor] at lower

end ExtractionBridge
end Hstar.Diffusion
