module

public import Hstar.Oracle.ChurchFast
import Hstar.Oracle.ChurchOrder

/-! # Deciding program equality and both order signs on projected Church data -/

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
namespace Separation
local notation "lo" => o.const Term.bottom
local notation "hi" => o.const Term.top
local infixr:60 " ∘ₐ " => product o
variable {x y z t : A}
open Computation Work.Signed

variable (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w))

def same (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w)) : Bool :=
  decide (recover fuel depth i = recover fuel depth j)

theorem agrees (fuel depth : Nat) : same fuel depth i j = true ↔ extract i = extract j := by
  simp only [same,recover_eq,decide_eq_true_eq]

variable (d : Restriction.Base b s)
include d

theorem equal (h : extract i = extract j) :
    Proves s (.eq (Translation.closed v) (Translation.closed w)) := by
  have e := equality i d
  rw [h] at e
  exact .trans e (.symm (equality j d))

theorem below (h : extract i = extract j) :
    Proves s (.le (Translation.closed v) (Translation.closed w)) := by
  apply Observer.native_le d
  intro A _ o m
  rw [m.eq (equal i j d h)]
  exact (d.model m).idem _

theorem apart (h : extract i ≠ extract j) :
    Proves s (.nle (Translation.closed v) (Translation.closed w)) := by
  apply (Native.interprets d.collection.base d.bridges
    (p := .nle _ _) (by simp [Native.Supported])).mpr
  change Proves s (claim (NativeLaw.le (Translation.closed v) (Translation.closed w)).neg)
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  exact (m.nle ..).mpr fun t => h (necessary d m i j t)

theorem decide_native (fuel depth : Nat) :
    if same fuel depth i j then
      Proves s (.eq (Translation.closed v) (Translation.closed w)) ∧
      Proves s (.le (Translation.closed v) (Translation.closed w))
    else
      Proves s (.nle (Translation.closed v) (Translation.closed w)) ∧
      Proves s (.nle (Translation.closed w) (Translation.closed v)) := by
  simp only [agrees]
  split
  · rename_i h
    exact ⟨equal i j d h,below i j d h⟩
  · rename_i h
    exact ⟨apart i j d h,apart j i d (Ne.symm h)⟩

variable (k : Certified s)
include k

theorem order_iff :
    Proves s (.le (Translation.closed v) (Translation.closed w)) ↔ extract i = extract j :=
  ⟨fun l => necessary d (certified_interpretation k) i j
    ((Ordered.concrete_le ..).mpr (l.sound k)),below i j d⟩

theorem equality_iff :
    Proves s (.eq (Translation.closed v) (Translation.closed w)) ↔ extract i = extract j :=
  ⟨fun l => necessary d (certified_interpretation k) i j
    ((Ordered.concrete_le ..).mpr (le_of_eq (l.sound k))),equal i j d⟩

theorem negative_iff :
    Proves s (.nle (Translation.closed v) (Translation.closed w)) ↔ extract i ≠ extract j :=
  ⟨fun l h => l.sound k ((below i j d h).sound k),apart i j d⟩

end Separation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
