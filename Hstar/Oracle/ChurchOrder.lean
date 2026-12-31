module

public import Hstar.Oracle.ChurchAntichain
public import Hstar.Oracle.ChurchExtract
import Hstar.Oracle.ProgramInduction

/-! # Ordered interpretations can distinguish any two closed data trees -/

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

def node (o : Ops A) :=
  product o (o.post .b (o.post .pair (right o))) (o.const .pair)

def collect (o : Ops A) : Nat → A
  | 0 => o.const I
  | k+1 => product o (o.post .b (collect o k)) (node o)

def inputs (o : Ops A) (sig : Signature n) (i : Fin n) :=
  o.ap (collect o (sig i)) (record o (.symbol i))

variable (d : Restriction.Base b s) (m : Interprets o s)
include d m

theorem step (k : Nat) (f u : Church.Tree n) :
    collect o (k+1) •ₐ record o f •ₐ record o u = collect o k •ₐ record o (.app f u) := by
  have a := d.model m
  rw [collect,a.compose]
  change product o (collect o k) _ •ₐ _ = _
  rw [a.compose,node,a.compose,m.point]
  change collect o k •ₐ (product o (o.post .pair (right o)) _ •ₐ _) = _
  rw [a.compose]; rfl

theorem replay {k : Nat} {u : Church.Tree n} (i : Church.Fits sig k u) :
    eval o (inputs o sig) u = collect o k •ₐ record o u := by
  induction i with
  | symbol => rfl
  | app _ _ ih jh =>
    rw [eval,ih,jh,collect,m.point,m.identity,step d m]

theorem recorded {u : Church.Tree n} (i : Church.Fits sig 0 u) :
    run o (o.const (treeTerm u) •ₐ o.const I) (inputs o sig) = record o u := by
  rw [evaluate m d.collection.base,replay d m i,collect,m.point,m.identity]

theorem mono (k : Below o x y) (a : Fin n → A) : Below o (run o x a) (run o y a) := by
  induction n generalizing x y with
  | zero => exact k
  | succ n ih => exact ih ((d.model m).ap k (a 0)) (fun z => a z.succ)

open Computation

theorem necessary (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w))
    (h : Below o (o.const (Translation.closed v)) (o.const (Translation.closed w))) :
    extract i = extract j := by
  rw [m.eq (equality i d),m.eq (equality j d)] at h
  apply reflect d m
  rw [← recorded d m (specification i).1,← recorded d m (specification j).1]
  exact mono d m ((d.model m).ap h _) _

end Separation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
