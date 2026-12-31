module

public import Hstar.Oracle.ChurchSignature
public import Hstar.Oracle.ProgramBeta
public import Hstar.Oracle.RestrictionTransfer
import Hstar.Oracle.ProgramInduction

/-! # Tree labels that reflect order in every interpretation -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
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

def left (o : Ops A) := couple o (o.const Term.bottom) (o.const Term.top)

def right (o : Ops A) := couple o (o.const Term.top) (o.const Term.bottom)

def index (o : Ops A) : Nat → A
  | 0 => couple o (left o) (o.const Term.bottom)
  | k+1 => couple o (right o) (index o k)

def record (o : Ops A) : Church.Tree n → A
  | .symbol i => couple o (left o) (index o i.val)
  | .app f y => couple o (right o) (couple o (record o f) (record o y))

variable (d : Restriction.Base b s) (m : Interprets o s)
include d m

theorem fields (i : Below o (couple o x y) (couple o z t)) : Below o x z ∧ Below o y t := by
  have a := (d.model m).argument (o.const first) i
  have c := (d.model m).argument (o.const second) i
  rw [← m.post,← m.post,m.couple_first d.collection.base,m.couple_first d.collection.base] at a
  rw [← m.post,← m.post,m.couple_second d.collection.base,m.couple_second d.collection.base] at c
  exact ⟨a,c⟩

theorem lr (i : Below o (left o) (right o)) : False :=
  (d.collection.interpret m).distinct ((d.model m).bottom_eq (fields d m i).2).symm

theorem rl (i : Below o (right o) (left o)) : False :=
  (d.collection.interpret m).distinct ((d.model m).bottom_eq (fields d m i).1).symm

theorem index_le {k l : Nat} (i : Below o (index o k) (index o l)) : k = l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => rfl
    | succ => exact (lr d m (fields d m i).1).elim
  | succ k ih =>
    cases l with
    | zero => exact (rl d m (fields d m i).1).elim
    | succ => exact congrArg Nat.succ (ih (fields d m i).2)

theorem reflect {u v : Church.Tree n} (i : Below o (record o u) (record o v)) : u = v := by
  induction u generalizing v with
  | symbol k =>
    cases v with
    | symbol l => exact congrArg Church.Tree.symbol (Fin.ext (index_le d m (fields d m i).2))
    | app => exact (lr d m (fields d m i).1).elim
  | app f y ih jh =>
    cases v with
    | symbol => exact (rl d m (fields d m i).1).elim
    | app g z =>
      have k := fields d m (fields d m i).2
      exact congrArg₂ Church.Tree.app (ih k.1) (jh k.2)

end Separation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
