module

public import Hstar.Diffusion.CompositionalWalk
public import Hstar.Diffusion.ProductSearchExample
public import Hstar.ForMathlib.MarkovEdgeLift
public import Hstar.Constants
import Hstar.DataConstructors

/-!
# Boolean products represented by Church tuples

An edge changing a single coordinate has two observationally correct
representatives that differ by one leaf edit.
-/

@[expose] public section

namespace Hstar.Diffusion

open Observation (Behavior)
open ReversibleChain

/-- Booleans represented by bottom and TOP, nested using Church pairs. -/
def boolTerm (b : Bool) : Term := if b then .top else .bottom

def boolTuple : (n : ℕ) → ProductState (fun _ => Bool) n → Term
  | 0 => boolTerm
  | n + 1 => fun p => .app (.app .pair (boolTerm p.1)) (boolTuple n p.2)

private theorem boolTerm_injective : Function.Injective (fun b => (Algebra.denote (boolTerm b) : Behavior)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolTerm, Behavior.denote_bottom, Behavior.denote_top, Ne.symm Behavior.bot_ne_top]

open scoped Hstar.Algebra in
private theorem denote_pair_injective {a b x y : Term}
    (h : (Algebra.denote (.app (.app .pair a) b) : Behavior) =
      Algebra.denote (.app (.app .pair x) y)) :
    (Algebra.denote a : Behavior) = Algebra.denote x ∧ (Algebra.denote b : Behavior) = Algebra.denote y := by
  have denote_app (f x : Term) : (Algebra.denote (.app f x) : Behavior) = Algebra.denote f ⬝ Algebra.denote x := rfl
  have first := congrArg (fun p : Behavior => p ⬝ Algebra.denote .k) h
  have second := congrArg (fun p : Behavior => p ⬝ Behavior.falseSelector) h
  simp only [denote_app, Algebra.pair_apply, Algebra.k_apply] at first
  simp only [denote_app, Algebra.pair_apply] at second
  change Behavior.app (Behavior.app Behavior.falseSelector (Algebra.denote a)) (Algebra.denote b) =
    Behavior.app (Behavior.app Behavior.falseSelector (Algebra.denote x)) (Algebra.denote y) at second
  simp only [Behavior.falseSelector_apply] at second
  exact ⟨first, second⟩

theorem denote_boolTuple_injective (n : ℕ) :
    Function.Injective (fun p => (Algebra.denote (boolTuple n p) : Behavior)) := by
  induction n with
  | zero => exact boolTerm_injective
  | succ n ih =>
    intro a b h
    obtain ⟨left, right⟩ := denote_pair_injective h
    exact Prod.ext (boolTerm_injective left) (ih right)

private theorem boolTuple_bridge (n : ℕ) (x y : ProductState (fun _ => Bool) n)
    (h : 0 < (uniformProduct (fun _ => fairBit) n).flow x y) (ne : x ≠ y) :
    ∃ l r, Term.SingleLeafEdit l r ∧ Reduces l (boolTuple n x) ∧ Reduces r (boolTuple n y) := by
  induction n with
  | zero => exact Term.TupleContext.hole.selector_bridge (boolTerm x) (boolTerm y)
  | succ n ih =>
    by_cases left : x.1 = y.1
    · have right : x.2 ≠ y.2 := fun same => ne (Prod.ext left same)
      rw [uniformProduct] at h
      simp only [coordinateProduct, ite_eq_right right, ite_true, left, mul_zero, zero_add] at h
      have positive : 0 < (uniformProduct (fun _ => fairBit) n).flow x.2 y.2 := by
        by_contra! nonpos
        have zero := le_antisymm nonpos ((uniformProduct (fun _ => fairBit) n).flow_nonneg _ _)
        rw [zero, mul_zero, mul_zero] at h
        exact (lt_irrefl 0) h
      obtain ⟨l, r, edit, hl, hr⟩ := ih x.2 y.2 positive right
      let c := Term.TupleContext.right (boolTerm x.1) .hole
      refine ⟨c.fill l, c.fill r, c.singleLeafEdit edit, c.reduces hl, ?_⟩
      simpa only [boolTuple, c, Term.TupleContext.fill, left] using c.reduces hr
    · have right : x.2 = y.2 := by
        by_contra different
        rw [uniformProduct] at h
        simp only [coordinateProduct, ite_eq_right left, ite_eq_right different, mul_zero, add_zero] at h
        exact (lt_irrefl 0) h
      let c := Term.TupleContext.left .hole (boolTuple n x.2)
      obtain ⟨l, r, edit, hl, hr⟩ := c.selector_bridge (boolTerm x.1) (boolTerm y.1)
      refine ⟨l, r, edit, hl, ?_⟩
      simpa only [boolTuple, c, Term.TupleContext.fill, right] using hr

end Hstar.Diffusion

namespace Hstar.ReversibleChain

open Observation (Behavior)

private theorem leafEdit_reverse {l r : Term} (h : Term.SingleLeafEdit l r) : Term.SingleLeafEdit r l := by
  induction h with
  | leaf h => exact .leaf ⟨h.2.1, h.1, h.2.2.symm⟩
  | left _ u ih => exact ih.left u
  | right u _ ih => exact ih.right u

/-- Choose compatible raw representatives of the two orientations of every
edge. This gives a syntax interpretation of the chain on oriented edges. -/
theorem exists_edgeLift_terms {α : Type*} [Fintype α] (C : ReversibleChain α) (code : α → Term)
    (witness : ∀ x y, 0 < C.flow x y → x ≠ y →
      ∃ l r, Term.SingleLeafEdit l r ∧ Reduces l (code x) ∧ Reduces r (code y)) :
    ∃ read : C.PositiveEdge → Term,
      (∀ e, Reduces (read e) (code (C.edgeSource e))) ∧
      ∀ e f, e ≠ f → 0 < C.edgeLift.flow e f → Term.SingleLeafEdit (read e) (read f) := by
  classical
  let rank := Fintype.equivFin α
  let direct (e : C.PositiveEdge) : Prop := rank e.val.1 < rank e.val.2
  have choose (e : C.PositiveEdge) (h : e.val.1 ≠ e.val.2) := witness _ _ e.property h
  choose left right edit reduceLeft reduceRight using choose
  have reverseNe (e : C.PositiveEdge) (h : e.val.1 ≠ e.val.2) :
      (C.reverseEdge e).val.1 ≠ (C.reverseEdge e).val.2 := h.symm
  let read (e : C.PositiveEdge) : Term :=
    if h : e.val.1 = e.val.2 then code e.val.1 else
      if direct e then left e h else right (C.reverseEdge e) (reverseNe e h)
  refine ⟨read, ?_, ?_⟩
  · intro e
    unfold read
    split_ifs with same direction
    · exact Relation.ReflTransGen.refl
    · exact reduceLeft e same
    · exact reduceRight (C.reverseEdge e) (reverseNe e same)
  · intro e f ne positive
    rw [C.edgeLift_flow] at positive
    have direction : C.reverseEdge e = f := by
      by_contra! h
      simp [h] at positive
    subst f
    have diff : e.val.1 ≠ e.val.2 := fun h => ne (Subtype.ext (Prod.ext h h.symm))
    have swapped (e : C.PositiveEdge) (h : e.val.1 ≠ e.val.2) : direct (C.reverseEdge e) ↔ ¬ direct e := by
      change rank e.val.2 < rank e.val.1 ↔ ¬ rank e.val.1 < rank e.val.2
      exact ⟨fun h => not_lt_of_gt h, fun le => lt_of_le_of_ne (le_of_not_gt le) (rank.injective.ne h.symm)⟩
    by_cases directE : direct e
    · have inverse := fun hr => (swapped e diff).mp hr directE
      simp only [read, dite_eq_right diff, dite_eq_right (reverseNe e diff), ite_eq_left directE, ite_eq_right inverse,
        C.reverseEdge_reverseEdge]
      exact edit e diff
    · have inverse := (swapped e diff).mpr directE
      simp only [read, dite_eq_right diff, dite_eq_right (reverseNe e diff), ite_eq_right directE, ite_eq_left inverse]
      exact leafEdit_reverse (edit (C.reverseEdge e) (reverseNe e diff))

end Hstar.ReversibleChain

namespace Hstar.Diffusion

open Observation (Behavior)
open ReversibleChain

/-- A raw one-leaf walk on oriented edge representatives realizes the fair
product on its contextual quotient. Its finite states are labelled raw
representatives, so repeated occurrences of a term may have distinct labels. -/
theorem exists_churchProduct_walk (n : ℕ) :
    let C := uniformProduct (fun _ => fairBit) n
    ∃ read : C.PositiveEdge → Term,
      (∀ e f, (Algebra.denote (read e) : Behavior) = Algebra.denote (read f) ↔ C.edgeSource e = C.edgeSource f) ∧
      (∀ e f, e ≠ f → 0 < C.edgeLift.flow e f → Term.SingleLeafEdit (read e) (read f)) ∧
      C.edgeLift.quotient C.edgeSource C.edgeSource_surjective = C := by
  intro C
  obtain ⟨read, reduces, leaf⟩ := C.exists_edgeLift_terms (boolTuple n) (boolTuple_bridge n)
  refine ⟨read, fun e f => ?_, leaf, C.quotient_edgeLift⟩
  rw [Algebra.reduces_sound (reduces e), Algebra.reduces_sound (reduces f)]
  exact (denote_boolTuple_injective n).eq_iff

end Hstar.Diffusion

namespace Hstar.Diffusion

open ReversibleChain

/-- From the direct tuple encoding, a raw leaf-edit path cannot change the
free bit while ending at the other direct encoding of the same test vector. -/
theorem no_leafEditPath_between_direct_tuples (n : ℕ) (tests : ProductState (fun _ => Bool) n) :
    ¬ Relation.ReflTransGen Term.SingleLeafEdit (boolTuple (n + 1) (false, tests))
      (boolTuple (n + 1) (true, tests)) := by
  intro path
  have eq := Term.appCount_eq_of_leafEditPath path
  change (.pair : Term).appCount + (boolTerm false).appCount + 1 + (boolTuple n tests).appCount + 1 =
    (.pair : Term).appCount + (boolTerm true).appCount + 1 + (boolTuple n tests).appCount + 1 at eq
  have different : (boolTerm false).appCount ≠ (boolTerm true).appCount := by decide
  apply different
  omega

private theorem fairBit_redraw : fairBit.redraw = fairBit := by
  apply ReversibleChain.ext
  · rfl
  · rfl

/-- Under all tests passing, the quotient of the Church tuple walk finds
success in linear mean time. Independently redrawing its stationary law
and rejecting failed tests takes exponential mean time. -/
theorem church_product_retention_times (n : ℕ) :
    let C := uniformProduct (fun _ => fairBit) (n + 1)
    (fixedSecond (C.edgeLift.quotient C.edgeSource C.edgeSource_surjective) (allPassing n)).hittingTime
        {true} false = 2 * (n + 2 : ℝ) ∧
      (fixedSecond C.redraw (allPassing n)).hittingTime {true} false = (2 : ℝ) ^ (n + 2) := by
  intro C
  rw [C.quotient_edgeLift]
  have rates := fair_test_retention_times n
  dsimp only at rates
  rw [fairBit_redraw] at rates
  exact rates.symm

/-- The retained chain keeps a spectral gap at least the selection
probability of the free coordinate. -/
theorem church_product_retention_gap (n : ℕ) :
    let C := uniformProduct (fun _ => fairBit) (n + 1)
    (((1 : ℝ) / (n + 2) : ℝ) : EReal) ≤
      (fixedSecond (C.edgeLift.quotient C.edgeSource C.edgeSource_surjective) (allPassing n)).spectralGap := by
  intro C
  rw [C.quotient_edgeLift]
  change _ ≤ (fixedSecond (fairBit.coordinateProduct (uniformProduct (fun _ => fairBit) n)
    _ (coordinateWeight_nonneg n) (coordinateWeight_le_one n)) _).spectralGap
  rw [← fairBit_redraw] at *
  apply le_spectralGap_of_flow_lower_bound
  intro x y diff
  rw [fixedSecond_redraw_coordinateProduct_flow_ne _ _ _ _ _ diff,
    fixedSecond_coordinateProduct_mass, fixedSecond_coordinateProduct_mass]
  simp only [redraw, mul_assoc, le_refl]

end Hstar.Diffusion
