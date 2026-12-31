module

public import Hstar.Oracle.ChurchProbe
public import Hstar.Oracle.ChurchFast
public import Hstar.Oracle.SpineOrder

/-! # Replaying separation by pure application in four background rules -/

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
namespace Path
open Development
open Computation (terms)
local notation "L" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "P" => Term.pair
local notation "B" => Term.b
variable {u t : Church.Tree n} {x y a c : Term} {p : List Term}
open Computation (recover extract recover_eq)

theorem outputs (k : Separates x y p) (a c : Term) :
    Reduces (spine x (p ++ [a,c])) a ∧ Reduces (spine y (p ++ [a,c])) c := by
  have append (f : Term) : spine f (p ++ [a,c]) = spine f p ▹ a ▹ c := by
    rw [spine,List.foldl_append]; rfl
  rw [append,append]
  exact ⟨((k.1.app_left a).app_left c).trans (takeLeft ..),
    ((k.2.app_left a).app_left c).trans (takeRight ..)⟩

def arguments (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w)) (a c : Term) :=
  probe sig (recover fuel depth i) (recover fuel depth j) ++ [a,c]

variable (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w))

theorem bohm (h : recover fuel depth i ≠ recover fuel depth j) (a c : Term) :
    Reduces (spine (Translation.closed v) (arguments fuel depth i j a c)) a ∧
    Reduces (spine (Translation.closed w) (arguments fuel depth i j a c)) c := by
  simp only [arguments,recover_eq] at h ⊢
  exact outputs (separates i j h) _ _

theorem negative (k : Spine.rules ⊆ s) (h : recover fuel depth i ≠ recover fuel depth j) :
    Proves s (.nle (Translation.closed v) (Translation.closed w)) := by
  obtain ⟨l,r⟩ := bohm fuel depth i j h .top .bottom
  exact Spine.apart k _ l r

end Path
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
