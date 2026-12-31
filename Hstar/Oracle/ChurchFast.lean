module

public import Hstar.Oracle.ChurchExtract
public import Hstar.Oracle.SpineSK

/-! # Checked head evaluation with total fallback for typed Church data -/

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
namespace Computation
open Development
local notation "J" => Term.j
variable {t : Church.Tree n}

def fast (fuel depth n : Nat) (v : X) :=
  (Development.probe fuel depth (input n v)).bind (parse n)

theorem fast_correct {fuel depth : Nat} {y : Church.Tree n} (i : Represents v t)
    (j : fast fuel depth n v = some y) : y = t := by
  obtain ⟨u,l,p⟩ := Option.bind_eq_some_iff.mp j
  have h : Reduces (input n v) (printTree y) := by rw [print_parse p]; exact probe_sound l
  obtain ⟨_,a,b⟩ := confluence h (computes i)
  have z := ((inert y).normal a).trans ((inert t).normal b).symm
  exact Option.some.inj ((parse_print y).symm.trans ((congrArg (parse n) z).trans (parse_print t)))

def recover (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v)) : Church.Tree n :=
  match fast fuel depth n v with
  | some y => y
  | none => extract i

theorem recover_eq (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v)) :
    recover fuel depth i = extract i := by
  unfold recover
  split
  · rename_i _ h
    exact fast_correct (specification i).2 h
  · rfl

end Computation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
