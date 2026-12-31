module

public import Hstar.Oracle.ChurchEquality
public import Hstar.Oracle.ChurchTags

/-! # Executable extraction from a source typing derivation -/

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

def input (n : Nat) (v : X) := execute v J J (tag (n := n))

def attempt (n : Nat) (v : X) (k : Nat) := parse n (stage (input n v) k)

theorem computes (i : Represents v t) : Reduces (input n v) (printTree t) := by
  obtain ⟨w,j,k⟩ := raw i J J tag
  exact ((inert t).normal k).symm ▸ j

theorem reaches (i : Represents v t) : ∃ k, attempt n v k = some t := by
  obtain ⟨k,j⟩ := cofinal (computes i)
  exact ⟨k,by rw [attempt,← (inert t).normal j,parse_print]⟩

theorem correct {k : Nat} {y : Church.Tree n} (i : Represents v t)
    (j : attempt n v k = some y) : y = t := by
  have h : Reduces (input n v) (printTree y) := by rw [print_parse j]; exact path _ k
  obtain ⟨_,a,b⟩ := confluence h (computes i)
  have z := ((inert y).normal a).trans ((inert t).normal b).symm
  exact Option.some.inj ((parse_print y).symm.trans ((congrArg (parse n) z).trans (parse_print t)))

variable (i : Derives (typed [] (Church.typeOf sig) v))
include i

theorem terminates : ∃ k, (attempt n v k).isSome = true := by
  obtain ⟨_,⟨_,j⟩,_⟩ := canonical i
  obtain ⟨k,h⟩ := reaches j
  exact ⟨k,by rw [h]; rfl⟩

def steps (i : Derives (typed [] (Church.typeOf sig) v)) : Nat :=
  Nat.find (terminates i)

theorem stops : (attempt n v (steps i)).isSome = true :=
  Nat.find_spec (terminates i)

def extract (i : Derives (typed [] (Church.typeOf sig) v)) : Church.Tree n :=
  (attempt n v (steps i)).get (stops i)

theorem extracted (j : Represents v t) : extract i = t :=
  correct j (Option.some_get (stops i)).symm

theorem specification : Church.Fits sig 0 (extract i) ∧ Represents v (extract i) := by
  obtain ⟨_,⟨k,j⟩,_⟩ := canonical i
  rw [extracted i j]
  exact ⟨k,j⟩

theorem equality (d : Restriction.Base b s) :
    Proves s (.eq (Translation.closed v) (treeTerm (extract i))) :=
  eq_of_represents d (specification i).2

end Computation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
