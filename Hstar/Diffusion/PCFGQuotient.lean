module

public import Hstar.Diffusion.PCFG
public import Hstar.Behavior

/-!
# Positive conductance between represented behaviors

Summing stationary flow between two semantic fibers gives a finite
conductance. The selector witnesses give a positive term in this sum
for every pair of represented behaviors.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

theorem infiniteLeafFlow_nonneg {critical : 4 * G.app * G.leafWeight ≤ 1} (t u : Term) :
    0 ≤ G.infiniteLeafFlow t u := by
  unfold infiniteLeafFlow
  exact mul_nonneg (le_min (div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le)
    (div_nonneg (G.weight_pos u).le (G.totalWeight_pos critical).le)) (leafProposal_nonneg id _ _)

theorem infiniteLeafFlow_pos {critical : 4 * G.app * G.leafWeight ≤ 1} {t u : Term}
    (edit : t.SingleLeafEdit u) : 0 < G.infiniteLeafFlow t u := by
  have mass (x : Term) : 0 < G.infiniteMass x := div_pos (G.weight_pos x) (G.totalWeight_pos critical)
  have choices : 0 < (t.leafChoices : ℝ) := by unfold Term.leafChoices; positivity
  unfold infiniteLeafFlow leafProposal
  change 0 < min (G.infiniteMass t) (G.infiniteMass u) *
    (if u ∈ t.leafNeighbors then (t.leafChoices : ℝ)⁻¹ else 0)
  rw [ite_eq_left (Term.mem_leafNeighbors.mpr edit)]
  exact mul_pos (lt_min (mass t) (mass u)) (inv_pos.mpr choices)

private theorem infiniteLeafFlow_zero (t : Term) {u : Term} (h : u ∉ t.leafNeighbors) :
    G.infiniteLeafFlow t u = 0 := by
  simp only [infiniteLeafFlow, leafProposal, id_eq, ite_eq_right h, mul_zero]

theorem infiniteLeafFlow_summable (t : Term) : Summable (G.infiniteLeafFlow t) :=
  summable_of_ne_finset_zero (s := t.leafNeighbors) fun _ h => G.infiniteLeafFlow_zero t h

theorem infiniteLeafFlow_row_le (t : Term) :
    ∑' u, G.infiniteLeafFlow t u ≤ G.infiniteMass t := by
  have choices : 0 < (t.leafChoices : ℝ) := by unfold Term.leafChoices; positivity
  rw [tsum_eq_sum (s := t.leafNeighbors) (fun _ h => G.infiniteLeafFlow_zero t h)]
  calc
    _ ≤ ∑ _ ∈ t.leafNeighbors, G.infiniteMass t * (t.leafChoices : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun u hu => ?_
      simp only [infiniteLeafFlow, leafProposal, id_eq, ite_eq_left hu]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr choices.le)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Term.card_leafNeighbors, mul_left_comm, mul_inv_cancel₀ choices.ne', mul_one]

variable {β : Type*} (q : Term → β) (a b : β)

/-- The normalized grammar mass pushed to arbitrary semantic labels. -/
noncomputable def infinitePrior (b : β) : ENNReal :=
  ∑' t : q ⁻¹' ({b} : Set β), ENNReal.ofReal (G.infiniteMass t.val)

theorem infinitePrior_sum (critical : 4 * G.app * G.leafWeight ≤ 1) : ∑' b, G.infinitePrior q b = 1 := by
  have nonneg (t : Term) : 0 ≤ G.infiniteMass t :=
    div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le
  unfold infinitePrior
  rw [ENNReal.tsum_fiberwise (fun t : Term => ENNReal.ofReal (G.infiniteMass t)) q, ← ENNReal.ofReal_tsum_of_nonneg
    nonneg (G.summable_infiniteMass critical),
    G.infiniteMass_sum critical, ENNReal.ofReal_one]

/-- Raw conductance retained only when the endpoints have the given labels. -/
noncomputable def fiberEdge (t u : Term) : ℝ := by
  classical
  exact if q t = a ∧ q u = b then G.infiniteLeafFlow t u else 0

theorem fiberEdge_nonneg {critical : 4 * G.app * G.leafWeight ≤ 1} (t u : Term) :
    0 ≤ G.fiberEdge q a b t u := by
  unfold fiberEdge
  split
  · exact G.infiniteLeafFlow_nonneg (critical := critical) t u
  · exact le_rfl

theorem fiberEdge_le {critical : 4 * G.app * G.leafWeight ≤ 1} (t u : Term) :
    G.fiberEdge q a b t u ≤ G.infiniteLeafFlow t u := by
  unfold fiberEdge
  split
  · exact le_rfl
  · exact G.infiniteLeafFlow_nonneg (critical := critical) t u

theorem summable_fiberEdge {critical : 4 * G.app * G.leafWeight ≤ 1} (t : Term) :
    Summable (G.fiberEdge q a b t) :=
  Summable.of_nonneg_of_le (G.fiberEdge_nonneg q a b (critical := critical) t)
    (G.fiberEdge_le q a b (critical := critical) t) (G.infiniteLeafFlow_summable t)

theorem summable_fiberEdge_rows {critical : 4 * G.app * G.leafWeight ≤ 1} :
    Summable (fun t => ∑' u, G.fiberEdge q a b t u) := by
  refine Summable.of_nonneg_of_le (fun t => tsum_nonneg (G.fiberEdge_nonneg q a b (critical := critical) t)) ?_
    (G.summable_infiniteMass critical)
  intro t
  exact ((G.summable_fiberEdge q a b (critical := critical) t).tsum_le_tsum
    (G.fiberEdge_le q a b (critical := critical) t) (G.infiniteLeafFlow_summable t)).trans
    (G.infiniteLeafFlow_row_le t)

/-- Conductance obtained by summing raw edge flow over both semantic fibers. -/
noncomputable def infiniteQuotientFlow : ℝ := ∑' t : Term, ∑' u : Term, G.fiberEdge q a b t u

theorem infiniteLeafFlow_le_infiniteQuotientFlow (critical : 4 * G.app * G.leafWeight ≤ 1)
    {t u : Term} (qt : q t = a) (qu : q u = b) :
    G.infiniteLeafFlow t u ≤ G.infiniteQuotientFlow q a b := by
  have row := (G.summable_fiberEdge q a b (critical := critical) t).sum_le_tsum {u}
    (fun x _ => G.fiberEdge_nonneg q a b (critical := critical) t x)
  have rows := (G.summable_fiberEdge_rows q a b (critical := critical)).sum_le_tsum {t}
    (fun x _ => tsum_nonneg (G.fiberEdge_nonneg q a b (critical := critical) x))
  simp only [Finset.sum_singleton] at row rows
  rw [fiberEdge, ite_eq_left ⟨qt, qu⟩] at row
  exact row.trans rows

theorem infiniteQuotientFlow_pos_of_witness (critical : 4 * G.app * G.leafWeight ≤ 1)
    {t u : Term} (qt : q t = a) (qu : q u = b) (edit : t.SingleLeafEdit u) :
    0 < G.infiniteQuotientFlow q a b :=
  (G.infiniteLeafFlow_pos (critical := critical) edit).trans_le
    (G.infiniteLeafFlow_le_infiniteQuotientFlow q a b critical qt qu)

/-- Every pair of term-represented contextual behaviors has positive
conductance on the countable grammar. -/
theorem infiniteContextualFlow_pos (critical : 4 * G.app * G.leafWeight ≤ 1) (x y : Term) :
    0 < G.infiniteQuotientFlow (Algebra.denote : Term → Observation.Behavior) (Algebra.denote x) (Algebra.denote y) := by
  apply G.infiniteQuotientFlow_pos_of_witness _ _ _ critical
    (Algebra.reduces_sound (Term.firstSelector_apply x y)) (Algebra.reduces_sound (Term.secondSelector_apply x y))
  exact (Term.selector_leafEdit.left x).left y

end Hstar.Diffusion.GrammarWeights
