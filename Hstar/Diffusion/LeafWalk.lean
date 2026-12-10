module

public import Hstar.Diffusion.LeafEdit
public import Hstar.ForMathlib.MarkovDecomposition
import Hstar.ForMathlib.MarkovSearch

/-!
# Applying the bridge to finite syntax walks

Including the bridge terms in the finite syntax space and assigning positive
probability to the witnessed mutation is sufficient for a positive quotient
transition. The size hypothesis concerns the two target representatives
together, rather than each target in isolation.
-/

@[expose] public section

namespace Hstar.ReversibleChain

variable {α β D : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

/-- For a finite partition, the two selector refactorings can be supplied
as local class equalities. -/
theorem quotient_kernel_pos_of_selector_refactorings (read : α → Term)
    (q : α → β) (hq : Function.Surjective q)
    (positive : ∀ u v, Term.SingleLeafEdit (read u) (read v) → 0 < C.kernel u v)
    (x y lhs rhs : α)
    (leftTerm : read lhs = .app (.app Term.firstSelector (read x)) (read y))
    (rightTerm : read rhs = .app (.app Term.secondSelector (read x)) (read y))
    (leftClass : q lhs = q x) (rightClass : q rhs = q y) :
    0 < (C.quotient q hq).kernel (q x) (q y) := by
  have edit : Term.SingleLeafEdit (read lhs) (read rhs) := by
    rw [leftTerm, rightTerm]
    exact (Term.selector_leafEdit.left (read x)).left (read y)
  simpa only [leftClass, rightClass] using
    C.quotient_kernel_pos_of_witness q hq lhs rhs (positive lhs rhs edit)

/-- If the finite labels give an exact classification within the raw state
space, covering the size budget makes the selector edit available. The
ambient classification of all terms can have infinitely many classes. -/
theorem quotient_kernel_pos_of_bounded_leafEdit (read : α → Term) (classOf : Term → D)
    (q : α → β) (hq : Function.Surjective q) (label : β → D)
    (injective : Function.Injective label) (agrees : ∀ x, label (q x) = classOf (read x))
    (budget : ℕ)
    (covers : ∀ t : Term, t.appCount ≤ budget → ∃ x, read x = t)
    (sound : ∀ {lhs rhs}, Step lhs rhs → classOf lhs = classOf rhs)
    (positive : ∀ x y, Term.SingleLeafEdit (read x) (read y) → 0 < C.kernel x y)
    (x y : α) (fits : (read x).appCount + (read y).appCount + 5 ≤ budget) :
    0 < (C.quotient q hq).kernel (q x) (q y) := by
  obtain ⟨lhs, rhs, edit, hl, hr, leftCount, rightCount⟩ :=
    Term.bounded_leafEdit_bridge classOf sound (read x) (read y)
  obtain ⟨u, hu⟩ := covers lhs (leftCount.symm ▸ fits)
  obtain ⟨v, hv⟩ := covers rhs (rightCount.symm ▸ fits)
  have canEdit : Term.SingleLeafEdit (read u) (read v) := by rwa [hu, hv]
  have leftClass : q u = q x := injective (by rw [agrees, agrees, hu, hl])
  have rightClass : q v = q y := injective (by rw [agrees, agrees, hv, hr])
  simpa only [leftClass, rightClass] using C.quotient_kernel_pos_of_witness q hq u v (positive u v canEdit)

attribute [local instance] fiberFintype

omit [Fintype β] in
/-- A leaf-edit walk has zero restricted gap in any fiber that contains
two different application counts. Positive holding probabilities are allowed. -/
theorem leafWalk_fiberGap_eq_zero (read : α → Term) (q : α → β) (hq : Function.Surjective q)
    (edits : ∀ u v, u ≠ v → 0 < C.kernel u v → Term.SingleLeafEdit (read u) (read v))
    (b : β) (x y : {x : α // q x = b}) (sizes : (read x).appCount ≠ (read y).appCount) :
    (C.fiberChain q hq b).spectralGap = 0 ∧ C.fiberGap q hq = 0 := by
  let R := C.fiberChain q hq b
  have restrict : R.spectralGap = 0 := by
    apply R.spectralGap_eq_zero_of_preserved (fun u => ((read u).appCount : ℝ)) (x := x) (y := y)
    · exact_mod_cast sizes
    intro u v diff
    by_contra hn
    have ne : u ≠ v := fun h => diff (congrArg (fun w : {w : α // q w = b} => ((read w).appCount : ℝ)) h)
    have step : 0 < R.kernel u v := div_pos ((R.flow_nonneg u v).lt_of_ne' hn) (R.mass_pos u)
    change 0 < (C.fiberChain q hq b).kernel u v at step
    rw [C.fiberChain_kernel_ne q hq b ne] at step
    have equal := Term.appCount_eq_of_singleLeafEdit (edits u v (fun eq => ne (Subtype.ext eq)) step)
    exact diff (by exact_mod_cast equal)
  refine ⟨restrict, le_antisymm ?_ ?_⟩
  · exact (iInf_le (fun b => (C.fiberChain q hq b).spectralGap) b).trans_eq restrict
  · refine le_iInf fun a => ?_
    have nonneg := (C.fiberChain q hq a).le_spectralGap_of_flow_lower_bound 0
      (fun u v _ => by simpa only [zero_mul] using (C.fiberChain q hq a).flow_nonneg u v)
    simpa only [EReal.coe_zero] using nonneg

end Hstar.ReversibleChain
