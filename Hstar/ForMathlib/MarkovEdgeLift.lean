module

public import Hstar.ForMathlib.MarkovQuotient
public import Mathlib.Data.Fintype.Prod
import Hstar.ForMathlib.MarkovTilt

/-!
# Realizing a finite chain by oriented edges

An oriented edge gets its stationary flow as mass. The raw chain
deterministically reverses the edge. Projecting to the source recovers
the original chain.
-/

@[expose] public section

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

abbrev PositiveEdge := {p : α × α // 0 < C.flow p.1 p.2}

noncomputable instance : Fintype C.PositiveEdge := by
  classical
  exact inferInstanceAs (Fintype {p : α × α // 0 < C.flow p.1 p.2})

def edgeSource (p : C.PositiveEdge) : α := p.val.1

def reverseEdge (p : C.PositiveEdge) : C.PositiveEdge :=
  ⟨p.val.swap, by simpa only [Prod.swap, C.flow_symm p.val.2 p.val.1] using p.property⟩

@[simp] theorem reverseEdge_reverseEdge (p : C.PositiveEdge) :
    C.reverseEdge (C.reverseEdge p) = p := Subtype.ext (Prod.swap_swap _)

private theorem sum_pos_flow_support (f : α × α → ℝ) (zero : ∀ p, C.flow p.1 p.2 = 0 → f p = 0) :
    (∑ p : C.PositiveEdge, f p.val) = ∑ p : α × α, f p := by
  classical
  let enabled (p : α × α) := 0 < C.flow p.1 p.2
  have absent : ∑ p ∈ Finset.univ.filter (fun p => ¬enabled p), f p = 0 := by
    exact Finset.sum_eq_zero fun p hp => zero p (le_antisymm
      (le_of_not_gt (Finset.mem_filter.mp hp).2) (C.flow_nonneg _ _))
  calc
    _ = ∑ p ∈ Finset.univ.filter enabled, f p := (Finset.sum_subtype _ (by simp [enabled]) _).symm
    _ = (∑ p ∈ Finset.univ.filter enabled, f p) + ∑ p ∈ Finset.univ.filter (fun p => ¬enabled p), f p := by
      rw [absent, add_zero]
    _ = _ := Finset.sum_filter_add_sum_filter_not _ _ _

theorem edgeSource_surjective : Function.Surjective C.edgeSource := by
  intro a
  have h := C.flow_sum a
  obtain ⟨b, hb⟩ : ∃ b, 0 < C.flow a b := by
    by_contra! no
    exact (C.mass_pos a).not_ge (h ▸ Finset.sum_nonpos fun b _ => no b)
  exact ⟨⟨(a, b), hb⟩, rfl⟩

/-- At a raw state representing an oriented edge, reverse the edge in one step. -/
@[no_expose] noncomputable def edgeLift : ReversibleChain C.PositiveEdge := by
  classical
  refine ⟨fun p => C.flow p.val.1 p.val.2, fun p q => if C.reverseEdge p = q then C.flow p.val.1 p.val.2 else 0,
    fun p => p.property, ?_, ?_, ?_, ?_⟩
  · rw [sum_pos_flow_support C (fun p => C.flow p.1 p.2) (fun _ h => h), Fintype.sum_prod_type]
    simp only [C.flow_sum, C.mass_sum]
  · intro p q
    split
    · exact p.property.le
    · rfl
  · intro p q
    by_cases h : C.reverseEdge p = q
    · subst q
      simp only [ite_true, C.reverseEdge_reverseEdge]
      exact C.flow_symm _ _
    · have reverse : C.reverseEdge q ≠ p := fun eq => h (by rw [← eq, C.reverseEdge_reverseEdge])
      simp only [h, reverse, ite_false]
  · intro p
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem edgeLift_flow (p q : C.PositiveEdge) :
    C.edgeLift.flow p q =
      open scoped Classical in if C.reverseEdge p = q then C.flow p.val.1 p.val.2 else 0 := by
  unfold edgeLift
  rfl

/-- The source quotient of the deterministic edge reversal is the given chain. -/
theorem quotient_edgeLift : C.edgeLift.quotient C.edgeSource C.edgeSource_surjective = C := by
  classical
  apply ext_of_flow_ne
  · funext a
    change sumFiber C.edgeSource C.edgeLift.mass a = C.mass a
    rw [sumFiber, Finset.sum_filter]
    change (∑ p : C.PositiveEdge, if p.val.1 = a then C.flow p.val.1 p.val.2 else 0) = C.mass a
    rw [sum_pos_flow_support C (fun p => if p.1 = a then C.flow p.1 p.2 else 0) (by intro p h; simp [h]),
      Fintype.sum_prod_type]
    calc
      _ = ∑ x : α, if x = a then ∑ y : α, C.flow x y else 0 := Finset.sum_congr rfl fun x _ => by
        split_ifs <;> simp
      _ = _ := by simp [C.flow_sum]
  · intro a b _
    change sumFiber C.edgeSource (fun p => sumFiber C.edgeSource (C.edgeLift.flow p) b) a = C.flow a b
    have inner (p : C.PositiveEdge) :
        sumFiber C.edgeSource (C.edgeLift.flow p) b = if p.val.2 = b then C.flow p.val.1 p.val.2 else 0 := by
      rw [sumFiber, Finset.sum_filter]
      rw [Finset.sum_eq_single (C.reverseEdge p)]
      · simp only [C.edgeLift_flow, ite_true, edgeSource, reverseEdge, Prod.swap]
      · intro q _ hq
        simp [C.edgeLift_flow, hq.symm]
      · simp
    rw [sumFiber, Finset.sum_filter]
    simp_rw [inner]
    change (∑ p : C.PositiveEdge, if p.val.1 = a then if p.val.2 = b then C.flow p.val.1 p.val.2 else 0 else 0) = _
    rw [sum_pos_flow_support C (fun p => if p.1 = a then if p.2 = b then C.flow p.1 p.2 else 0 else 0)
      (by intro p h; simp [h]), Fintype.sum_prod_type]
    simp

end Hstar.ReversibleChain
