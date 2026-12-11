module

public import Hstar.Diffusion.SharedContextConductance
import Hstar.Diffusion.BehavioralDepth

/-!
# Clock comparison on the countable contextual quotient

The selector witnesses embed ordered pairs of raw representatives into
distinct mutation edges. The per-leaf clock removes their size denominator.
For the per-term clock, the same comparison yields a truncated Poincaré
inequality with a remainder controlled by the grammar size tail.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Hstar.Diffusion

/-- At the term clock one leaf rings per unit time in total. At the leaf
clock each leaf rings at rate one. Either clock chooses one of the two
alternative labels uniformly when a leaf rings. -/
inductive MutationClock
  | perTerm
  | perLeaf

namespace GrammarWeights

variable (G : GrammarWeights)

/-- The rate of proposing a specified alternative label at a given leaf. -/
noncomputable def clockRate (clock : MutationClock) (t : Term) : ℝ :=
  match clock with
  | .perTerm => (t.leafChoices : ℝ)⁻¹
  | .perLeaf => 1 / 2

/-- Off-diagonal stationary conductance with the stated mutation clock. -/
noncomputable def clockFlow (clock : MutationClock) (t u : Term) : ℝ := by
  classical
  exact if t.SingleLeafEdit u then min (G.infiniteMass t) (G.infiniteMass u) * clockRate clock t else 0

theorem perTerm_clockFlow (t u : Term) : G.clockFlow .perTerm t u = G.infiniteLeafFlow t u := by
  classical
  simp [clockFlow, clockRate, infiniteLeafFlow, leafProposal, Term.mem_leafNeighbors, mul_ite]

theorem perLeaf_clockFlow (t u : Term) :
    G.clockFlow .perLeaf t u = (t.appCount + 1 : ℝ) * G.infiniteLeafFlow t u := by
  classical
  rw [← G.perTerm_clockFlow]
  by_cases h : t.SingleLeafEdit u
  · simp only [clockFlow, h, ite_true, clockRate, Term.leafChoices, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one]
    have pos : 0 < (t.appCount : ℝ) + 1 := by positivity
    field_simp [pos.ne']
  · simp [clockFlow, h]

/-- Below criticality the total stationary rate of all leaf-clock edits is
finite, by the grammar's first leaf moment. -/
theorem perLeaf_total_flow_lt_top (subcritical : 4 * G.app * G.leafWeight < 1) :
    (∑' p : Term × Term, ENNReal.ofReal (G.clockFlow .perLeaf p.1 p.2)) < ∞ := by
  let leaves (t : Term) : ℝ := t.appCount + 1
  have countPos (t : Term) : 0 ≤ leaves t := by unfold leaves; positivity
  have row (t : Term) :
      ∑' u, ENNReal.ofReal (G.clockFlow .perLeaf t u) ≤ ENNReal.ofReal (G.infiniteMass t * leaves t) := by
    simp only [perLeaf_clockFlow]
    change ∑' u, ENNReal.ofReal (leaves t * G.infiniteLeafFlow t u) ≤ _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun u => mul_nonneg (countPos t) (G.infiniteLeafFlow_nonneg (critical := subcritical.le) t u))
      ((G.infiniteLeafFlow_summable t).mul_left (leaves t)), tsum_mul_left, mul_comm (G.infiniteMass t)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (G.infiniteLeafFlow_row_le t) (countPos t))
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum row).trans_lt ?_
  have nonnegative (t : Term) : 0 ≤ G.infiniteMass t * leaves t :=
    mul_nonneg (div_nonneg (G.weight_pos t).le (G.totalWeight_pos subcritical.le).le) (countPos t)
  rw [← ENNReal.ofReal_tsum_of_nonneg nonnegative
    ((G.summable_infiniteMass_leafCount_iff subcritical.le).mpr subcritical)]
  exact ENNReal.ofReal_lt_top

/-- The squared difference on an ordered pair, evaluated on the contextual
behaviors of its endpoints. -/
noncomputable def contextualDifference (f : Observation.Behavior → ℝ) (t u : Term) : ENNReal :=
  ENNReal.ofReal ((f (Algebra.denote t) - f (Algebra.denote u)) ^ 2)

/-- Twice the quotient Dirichlet energy, pulled back to raw term pairs.
Nonnegative extended sums also allow an infinite energy. -/
noncomputable def contextualEnergy (clock : MutationClock) (f : Observation.Behavior → ℝ) : ENNReal :=
  ∑' p : Term × Term, ENNReal.ofReal (G.clockFlow clock p.1 p.2) * contextualDifference f p.1 p.2

/-- The stationary probability of an ordered pair of independent representatives. -/
noncomputable def redrawMass (p : Term × Term) : ENNReal :=
  ENNReal.ofReal (G.infiniteMass p.1 * G.infiniteMass p.2)

/-- Twice the stationary variance on contextual classes. Both energy and
variance use the same ordered-pair convention. -/
noncomputable def contextualVariance (f : Observation.Behavior → ℝ) : ENNReal :=
  ∑' p : Term × Term, G.redrawMass p * contextualDifference f p.1 p.2

/-- The production-weight factor contributed by the two fixed selectors,
times the grammar partition function. -/
noncomputable def redrawFactor : ℝ := G.selectorFlowFactor * G.totalWeight

theorem redrawFactor_pos (critical : 4 * G.app * G.leafWeight ≤ 1) : 0 < G.redrawFactor :=
  mul_pos G.selectorFlowFactor_pos (G.totalWeight_pos critical)

/-- The contextual labels of the two endpoints of an ordered pair. -/
def pairLabel (p : Term × Term) : Observation.Behavior × Observation.Behavior :=
  (Algebra.denote p.1, Algebra.denote p.2)

/-- The sum of stationary edge rates between two contextual classes. -/
noncomputable def contextualClockFlow (clock : MutationClock) (a b : Observation.Behavior) : ENNReal :=
  ∑' p : pairLabel ⁻¹' {(a, b)}, ENNReal.ofReal (G.clockFlow clock p.val.1 p.val.2)

/-- On a fiber with a lower bound on representative leaf counts, the
term-clock exit flow is at most the leaf-clock exit flow divided by that
bound. Applying this to a sequence of rare fibers also requires control
of the leaf-clock exit rate per unit stationary mass. -/
theorem perTerm_flow_le_of_minimumLeaves (a b : Observation.Behavior) {leaves : ℕ}
    (positive : 0 < leaves)
    (minimum : ∀ t : Term, Algebra.denote t = a → leaves ≤ t.appCount + 1)
    (critical : 4 * G.app * G.leafWeight ≤ 1) :
    G.contextualClockFlow .perTerm a b ≤
      ENNReal.ofReal ((leaves : ℝ)⁻¹) * G.contextualClockFlow .perLeaf a b := by
  rw [contextualClockFlow, contextualClockFlow, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  have left : Algebra.denote p.val.1 = a :=
    congrArg Prod.fst (show pairLabel p.val = (a, b) from p.property)
  have size : (leaves : ℝ) ≤ (p.val.1.appCount : ℝ) + 1 := by exact_mod_cast minimum _ left
  have positiveReal : 0 < (leaves : ℝ) := by exact_mod_cast positive
  rw [G.perTerm_clockFlow, G.perLeaf_clockFlow, ← ENNReal.ofReal_mul (inv_nonneg.mpr positiveReal.le), ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have factor : 1 ≤ (leaves : ℝ)⁻¹ * ((p.val.1.appCount : ℝ) + 1) := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ positiveReal).mpr (by simpa using size)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right factor
    (G.infiniteLeafFlow_nonneg (critical := critical) p.val.1 p.val.2)

/-- The pullback energy is exactly the energy of the pushed-forward rates. -/
theorem contextualEnergy_eq_quotient (clock : MutationClock) (f : Observation.Behavior → ℝ) :
    G.contextualEnergy clock f = ∑' p : Observation.Behavior × Observation.Behavior,
      G.contextualClockFlow clock p.1 p.2 * ENNReal.ofReal ((f p.1 - f p.2) ^ 2) := by
  rw [contextualEnergy, ← ENNReal.tsum_fiberwise _ pairLabel]
  apply tsum_congr
  intro p
  rcases p with ⟨a, b⟩
  rw [contextualClockFlow, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro q
  have h : pairLabel q.val = (a, b) := q.property
  change ENNReal.ofReal (G.clockFlow clock q.val.1 q.val.2) *
    ENNReal.ofReal ((f (pairLabel q.val).1 - f (pairLabel q.val).2) ^ 2) = _
  rw [h]

/-- Variational gap for the contextual quotient, using functions of finite,
positive stationary variance. -/
noncomputable def contextualGap (clock : MutationClock) : ENNReal :=
  ⨅ f : {f : Observation.Behavior → ℝ // G.contextualVariance f ≠ 0 ∧ G.contextualVariance f ≠ ∞},
    G.contextualEnergy clock f.val / G.contextualVariance f.val

private theorem redrawMass_sum (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' p, G.redrawMass p = 1 := by
  have massNonneg (t : Term) : 0 ≤ G.infiniteMass t :=
    div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le
  have prob : ∑' t, ENNReal.ofReal (G.infiniteMass t) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg massNonneg (G.summable_infiniteMass critical),
      G.infiniteMass_sum critical, ENNReal.ofReal_one]
  unfold redrawMass
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.ofReal_mul (massNonneg _), ENNReal.tsum_mul_left, prob, mul_one]
  exact prob

private def selectorPair (p : Term × Term) : Term × Term :=
  (wrap Term.firstSelector p.1 p.2, wrap Term.secondSelector p.1 p.2)

private theorem selectorPair_injective : Function.Injective selectorPair := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have eq := congrArg Prod.fst h
  simp only [selectorPair, wrap, Term.app.injEq] at eq
  exact Prod.ext eq.1.2 eq.2

private theorem clockFlow_selector (critical : 4 * G.app * G.leafWeight ≤ 1)
    (clock : MutationClock) (p : Term × Term) :
    G.clockFlow clock (selectorPair p).1 (selectorPair p).2 =
      (G.redrawFactor * clockRate clock (selectorPair p).1) * (G.infiniteMass p.1 * G.infiniteMass p.2) := by
  have edit : (selectorPair p).1.SingleLeafEdit (selectorPair p).2 :=
    (Term.selector_leafEdit.left p.1).left p.2
  have nonneg : 0 ≤ G.weight p.1 * G.weight p.2 :=
    mul_nonneg (G.weight_pos _).le (G.weight_pos _).le
  rw [clockFlow, ite_eq_left edit]
  simp only [selectorPair, infiniteMass, weight_wrap,
    min_div_div_right (G.totalWeight_pos critical).le, ← min_mul_of_nonneg _ _ nonneg,
    redrawFactor, selectorFlowFactor]
  field_simp [(G.totalWeight_pos critical).ne']

private theorem selector_sum_le (critical : 4 * G.app * G.leafWeight ≤ 1)
    (clock : MutationClock) (f : Observation.Behavior → ℝ) :
    (∑' p : Term × Term, ENNReal.ofReal (G.redrawFactor * clockRate clock (selectorPair p).1) *
      (G.redrawMass p * contextualDifference f p.1 p.2)) ≤ G.contextualEnergy clock f := by
  have rate_nonneg (t : Term) : 0 ≤ clockRate clock t := by cases clock <;> unfold clockRate <;> positivity
  have eq (p : Term × Term) :
      ENNReal.ofReal (G.clockFlow clock (selectorPair p).1 (selectorPair p).2) *
        contextualDifference f (selectorPair p).1 (selectorPair p).2 =
      ENNReal.ofReal (G.redrawFactor * clockRate clock (selectorPair p).1) *
        (G.redrawMass p * contextualDifference f p.1 p.2) := by
    rw [G.clockFlow_selector critical, ENNReal.ofReal_mul
      (mul_nonneg (G.redrawFactor_pos critical).le (rate_nonneg _)), mul_assoc]
    have left : Algebra.denote (wrap Term.firstSelector p.1 p.2) =
        (Algebra.denote p.1 : Observation.Behavior) :=
      Algebra.reduces_sound (Term.firstSelector_apply p.1 p.2)
    have right : Algebra.denote (wrap Term.secondSelector p.1 p.2) =
        (Algebra.denote p.2 : Observation.Behavior) :=
      Algebra.reduces_sound (Term.secondSelector_apply p.1 p.2)
    simp only [redrawMass, contextualDifference, selectorPair, left, right]
  simpa only [eq, contextualEnergy] using ENNReal.tsum_comp_le_tsum_of_injective selectorPair_injective
    (fun p => ENNReal.ofReal (G.clockFlow clock p.1 p.2) * contextualDifference f p.1 p.2)

/-- A positive Poincaré constant for the per-leaf clock throughout the
normalizable range, including the critical grammar. -/
theorem perLeaf_poincare (critical : 4 * G.app * G.leafWeight ≤ 1) (f : Observation.Behavior → ℝ) :
    ENNReal.ofReal (G.redrawFactor / 2) * G.contextualVariance f ≤ G.contextualEnergy .perLeaf f := by
  rw [contextualVariance, ← ENNReal.tsum_mul_left]
  simpa only [clockRate, div_eq_mul_inv, one_mul] using G.selector_sum_le critical .perLeaf f

theorem perLeaf_gap_lower (critical : 4 * G.app * G.leafWeight ≤ 1) :
    0 < ENNReal.ofReal (G.redrawFactor / 2) ∧ ENNReal.ofReal (G.redrawFactor / 2) ≤ G.contextualGap .perLeaf := by
  refine ⟨ENNReal.ofReal_pos.mpr (half_pos (G.redrawFactor_pos critical)), le_iInf fun f => ?_⟩
  exact (ENNReal.le_div_iff_mul_le (.inl f.property.1) (.inl f.property.2)).mpr
    (G.perLeaf_poincare critical f.val)

/-- The independent pair probability that the selector wrapper exceeds the
given application budget for its two arguments. -/
noncomputable def wrapperTail (budget : ℕ) : ENNReal :=
  ∑' p : Term × Term, if budget < p.1.appCount + p.2.appCount then G.redrawMass p else 0

/-- The remainder in the term-clock comparison tends to zero even at the
critical grammar. -/
theorem tendsto_wrapperTail (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Tendsto G.wrapperTail atTop (𝓝 0) := by
  classical
  have finite : (∑' p, G.redrawMass p) ≠ ∞ := by rw [G.redrawMass_sum critical]; exact ENNReal.one_ne_top
  have tail := ENNReal.tendsto_tsum_compl_atTop_zero finite
  apply tendsto_order.mpr
  refine ⟨fun x hx => hx.not_ge zero_le |>.elim, fun x hx => ?_⟩
  have event := (tendsto_order.mp tail).2 x hx
  obtain ⟨s, hs⟩ := eventually_atTop.mp event
  refine eventually_atTop.mpr ⟨s.sup (fun p => p.1.appCount + p.2.appCount), fun n hn => ?_⟩
  refine lt_of_le_of_lt ?_ (hs s le_rfl)
  have eq : G.wrapperTail n = ∑' p : {p : Term × Term | n < p.1.appCount + p.2.appCount}, G.redrawMass p := by
    rw [wrapperTail, tsum_subtype]
    apply tsum_congr
    intro p
    by_cases h : n < p.1.appCount + p.2.appCount <;> simp [Set.indicator, h]
  rw [eq]
  exact ENNReal.tsum_mono_subtype G.redrawMass (fun p hp hmem =>
    (not_lt_of_ge ((Finset.le_sup (f := fun p => p.1.appCount + p.2.appCount) hmem).trans hn)) hp)

/-- For a pair budget of twice the given size, the weak Poincaré
remainder has a geometric bound below the grammar threshold. -/
theorem wrapperTail_le_geometric (critical : 4 * G.app * G.leafWeight ≤ 1) (k : ℕ) :
    G.wrapperTail (2 * k) ≤ ENNReal.ofReal ((4 * G.leafWeight / G.totalWeight) *
      (4 * G.app * G.leafWeight) ^ (k + 1)) := by
  classical
  let mass (t : Term) := ENNReal.ofReal (G.infiniteMass t)
  let tailMass (t : Term) := if k < t.appCount then mass t else 0
  have nonneg (t : Term) : 0 ≤ G.infiniteMass t :=
    div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le
  have prob : ∑' t, mass t = 1 := by
    unfold mass
    rw [← ENNReal.ofReal_tsum_of_nonneg nonneg (G.summable_infiniteMass critical),
      G.infiniteMass_sum critical, ENNReal.ofReal_one]
  have separate (p : Term × Term) :
      (if 2 * k < p.1.appCount + p.2.appCount then G.redrawMass p else 0) ≤
        tailMass p.1 * mass p.2 + mass p.1 * tailMass p.2 := by
    split_ifs with h
    · have escape : k < p.1.appCount ∨ k < p.2.appCount := by omega
      rw [redrawMass, ENNReal.ofReal_mul (nonneg _)]
      change mass p.1 * mass p.2 ≤ _
      rcases escape with left | right
      · simp only [tailMass, left, ite_true]
        exact le_add_of_nonneg_right zero_le
      · simp only [tailMass, right, ite_true]
        exact le_add_of_nonneg_left zero_le
    · exact zero_le
  have left : (∑' p : Term × Term, tailMass p.1 * mass p.2) = ∑' t, tailMass t := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, prob, mul_one]
  have right : (∑' p : Term × Term, mass p.1 * tailMass p.2) = ∑' t, tailMass t := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, prob, one_mul]
  let P (t : Term) := k + 1 ≤ t.appCount
  have tailNonneg : 0 ≤ G.probeMass P := by
    unfold probeMass
    exact tsum_nonneg fun t => by split_ifs <;> simp only [nonneg t, le_refl]
  have massEq : ∑' t, tailMass t = ENNReal.ofReal (G.probeMass P) := by
    unfold probeMass
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun t => by split_ifs <;> simp only [nonneg t, le_refl]) (G.summable_probeMass critical P)]
    apply tsum_congr
    intro t
    by_cases h : k < t.appCount <;> simp [tailMass, mass, P, h]
  refine (ENNReal.tsum_le_tsum separate).trans ?_
  rw [ENNReal.tsum_add, left, right, massEq, ← ENNReal.ofReal_add tailNonneg tailNonneg]
  apply ENNReal.ofReal_le_ofReal
  have bound := G.probeMass_appCount_tail_le_geometric critical (k + 1)
  dsimp only [P]
  linarith only [bound, show (4 * G.leafWeight / G.totalWeight) *
      (4 * G.app * G.leafWeight) ^ (k + 1) = 2 * ((2 * G.leafWeight / G.totalWeight) *
        (4 * G.app * G.leafWeight) ^ (k + 1)) by ring]

/-- On pairs within the budget, the term clock has a positive comparison
constant. This bound is uniform over all contextual test functions. -/
theorem perTerm_truncated_poincare (critical : 4 * G.app * G.leafWeight ≤ 1)
    (budget : ℕ) (f : Observation.Behavior → ℝ) :
    ENNReal.ofReal (G.redrawFactor / (2 * ((budget : ℝ) + 6))) *
      (∑' p : Term × Term, if p.1.appCount + p.2.appCount ≤ budget then
        G.redrawMass p * contextualDifference f p.1 p.2 else 0) ≤ G.contextualEnergy .perTerm f := by
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans (G.selector_sum_le critical .perTerm f)
  split_ifs with h
  · apply mul_le_mul_of_nonneg_right
    swap
    · exact zero_le
    apply ENNReal.ofReal_le_ofReal
    rw [clockRate, selectorPair, wrapped_leafChoices]
    have count : (p.1.appCount : ℝ) + p.2.appCount ≤ budget := by exact_mod_cast h
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (G.redrawFactor_pos critical).le (by positivity)
    linarith
  · simp

/-- Weak Poincaré bound for the term clock. The remainder is the squared
oscillation bound times the independent pair probability outside the budget. -/
theorem perTerm_weak_poincare (critical : 4 * G.app * G.leafWeight ≤ 1)
    (budget : ℕ) {f : Observation.Behavior → ℝ} (oscillation : ENNReal)
    (bounded : ∀ t u : Term, contextualDifference f t u ≤ oscillation) :
    let coefficient := ENNReal.ofReal (G.redrawFactor / (2 * ((budget : ℝ) + 6)))
    coefficient * G.contextualVariance f ≤
      G.contextualEnergy .perTerm f + coefficient * (G.wrapperTail budget * oscillation) := by
  dsimp only
  have split :
      G.contextualVariance f =
        (∑' p : Term × Term, if p.1.appCount + p.2.appCount ≤ budget then
          G.redrawMass p * contextualDifference f p.1 p.2 else 0) +
        ∑' p : Term × Term, if budget < p.1.appCount + p.2.appCount then
          G.redrawMass p * contextualDifference f p.1 p.2 else 0 := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro p
    by_cases h : p.1.appCount + p.2.appCount ≤ budget <;> simp [h, not_lt_of_ge, Nat.lt_of_not_ge]
  rw [split, mul_add]
  refine add_le_add (G.perTerm_truncated_poincare critical budget f) (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [wrapperTail, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro p
  split_ifs
  · exact mul_le_mul_of_nonneg_left (bounded p.1 p.2) zero_le
  · simp

end GrammarWeights
end Hstar.Diffusion
