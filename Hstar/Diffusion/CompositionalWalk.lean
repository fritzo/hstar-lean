module

public import Hstar.Diffusion.LeafEdit
public import Hstar.ForMathlib.MarkovProduct
import Hstar.ForMathlib.MarkovSearch
import Hstar.ForMathlib.MarkovComparison

/-!
# Leaf edits in a single Church tuple slot

A nested Church pair context places the same leaf edit into one slot. The
other fields are shared by the two raw witnesses. Flow estimates for these
edits allow comparison with a random-coordinate product chain.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Term

/-- A finite sequence of raw leaf edits preserves the number of applications. -/
theorem appCount_eq_of_leafEditPath {x y : Term} (path : Relation.ReflTransGen SingleLeafEdit x y) :
    x.appCount = y.appCount := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (appCount_eq_of_singleLeafEdit edge)

/-- A position in a nested tuple of Church pairs, with its sibling terms. -/
inductive TupleContext where
  | hole
  | left (inner : TupleContext) (rightField : Term)
  | right (leftField : Term) (inner : TupleContext)

namespace TupleContext

/-- Insert a term in the selected tuple field. -/
def fill : TupleContext → Term → Term
  | .hole, x => x
  | .left c y, x => .app (.app .pair (c.fill x)) y
  | .right y c, x => .app (.app .pair y) (c.fill x)

theorem singleLeafEdit (c : TupleContext) {x y : Term} (edit : SingleLeafEdit x y) :
    SingleLeafEdit (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact edit
  | left _ v ih => exact (ih.right .pair).left v
  | right v _ ih => exact ih.right (.app .pair v)

theorem reduces (c : TupleContext) {x y : Term} (h : Reduces x y) : Reduces (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact h
  | left _ v ih => exact (ih.app_right .pair).app_left v
  | right v _ ih => exact ih.app_right (.app .pair v)

/-- Any coordinate replacement can be effected by a single leaf mutation
between two representatives, retaining each sibling term verbatim. -/
theorem selector_bridge (c : TupleContext) (x y : Term) :
    ∃ lhs rhs, SingleLeafEdit lhs rhs ∧ Reduces lhs (c.fill x) ∧ Reduces rhs (c.fill y) :=
  ⟨c.fill (.app (.app firstSelector x) y), c.fill (.app (.app secondSelector x) y),
    c.singleLeafEdit ((selector_leafEdit.left x).left y),
    c.reduces (firstSelector_apply x y), c.reduces (secondSelector_apply x y)⟩

end TupleContext
end Hstar.Term

namespace Hstar.ReversibleChain

variable {σ α β : Type*} [Fintype σ] [Fintype α] [Fintype β]

/-- A witness for each coordinate edge suffices for Dirichlet comparison
with the product reference chain. These witnesses can be obtained by
placing a selector edit in a tuple field and certifying its two classes. -/
theorem quotient_compares_coordinateProduct (C : ReversibleChain σ) (A : ReversibleChain α)
    (B : ReversibleChain β) (q : σ → α × β) (hq : Function.Surjective q)
    {t γ : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (left : ∀ x y : α, x ≠ y → ∀ b, ∃ u v, q u = (x, b) ∧ q v = (y, b) ∧
      γ * (t * (A.flow x y * B.mass b)) ≤ C.flow u v)
    (right : ∀ x y : β, x ≠ y → ∀ a, ∃ u v, q u = (a, x) ∧ q v = (a, y) ∧
      γ * ((1 - t) * (A.mass a * B.flow x y)) ≤ C.flow u v) (f : α × β → ℝ) :
    γ * (A.coordinateProduct B t ht ht₁).dirichlet f f ≤ (C.quotient q hq).dirichlet f f := by
  classical
  have witness (a b : α × β) (u v : σ) (hu : q u = a) (hv : q v = b) :
      C.flow u v ≤ (C.quotient q hq).flow a b := by
    simpa only [Finset.sum_singleton] using C.sum_flow_le_quotient_flow q hq a b {(u, v)} (by
      intro e he
      obtain rfl := Finset.mem_singleton.mp he
      exact ⟨hu, hv⟩)
  apply dirichlet_compare_of_flow
  rintro ⟨a, b⟩ ⟨a', b'⟩ different
  by_cases ha : a = a'
  · subst a'
    have hb : b ≠ b' := fun h => different (Prod.ext rfl h)
    obtain ⟨u, v, hu, hv, rate⟩ := right b b' hb a
    simpa only [coordinateProduct, ite_eq_right hb, ite_true, mul_zero, zero_add] using
      rate.trans (witness _ _ u v hu hv)
  · by_cases hb : b = b'
    · subst b'
      obtain ⟨u, v, hu, hv, rate⟩ := left a a' ha b
      simpa only [coordinateProduct, ite_eq_right ha, ite_true, mul_zero, add_zero] using
        rate.trans (witness _ _ u v hu hv)
    · simp only [coordinateProduct, ite_eq_right ha, ite_eq_right hb, mul_zero, zero_add]
      exact (C.quotient q hq).flow_nonneg _ _

end Hstar.ReversibleChain
