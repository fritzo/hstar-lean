module

public import Hstar.Oracle.ChurchOperator
import Hstar.Oracle.ChurchRetract
import Hstar.Oracle.ChurchSpine

/-! # Faithfulness of the representation of natural operations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n}
namespace Native
open Folds
variable {f g : Folds.Product sig}
open scoped Algebra
open Computation (operations operational)
variable {k : Nat} [CombinatoryAlgebra A]
variable {z : Folds.Product (Folds.extend sig)}
local notation "V(" t ")" => (Algebra.denote t : A)
variable {w : Folds.Op sig}
open Computation (recover_eq)
open Development (spine)

theorem reject_input (d : Spine.rules ⊆ s) (h : readTree z ≠ readTree w) :
    ∃ x, Proves s (.nle (bare z ▹ x) (bare w ▹ x)) := by
  have a := Path.bohm 0 0 (typed z) (typed w)
    (by rwa [recover_eq,recover_eq,recovered,recovered]) .top .bottom
  simp only [Path.arguments,Path.probe,List.ofFn_succ,List.cons_append] at a
  exact ⟨Path.inputs (Folds.extend sig) 0,Spine.apart d _ a.1 a.2⟩

theorem reject_operator (d : Background.rules ⊆ s) (i : Natural z) (j : Natural w)
    (h : z ≠ w) : Proves s (.nle (operator z) (operator w)) := by
  have a : Spine.rules ⊆ s := fun _ m => d (List.mem_append_right _ m)
  have b : Work.Direct.equations ⊆ s := fun _ m => d (List.mem_append_left _ m)
  obtain ⟨x,l⟩ := reject_input a ((read_iff i j).not.mpr h)
  exact Spine.lift a (z := consts n ▹ x)
    (.nle l (.symm (recover_input b z x)) (.symm (recover_input b w x)))

theorem operator_order (i : Natural z) (j : Natural w) :
    DataTerms.value (operator z) ≤ DataTerms.value (operator w) ↔ z = w := by
  constructor
  · intro h
    exact Classical.byContradiction fun l =>
      (reject_operator (List.Subset.refl _) i j l).sound Background.certified h
  rintro rfl
  exact le_rfl

theorem operator_equal (k : Certified s) (i : Natural z) (j : Natural w) :
    Proves s (.eq (operator z) (operator w)) ↔ z = w := by
  refine ⟨fun h => (operator_order i j).mp (le_of_eq (h.sound k)),?_⟩
  rintro rfl
  exact .refl _

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
