module

public import Hstar.Oracle.ChurchInvariant
import Hstar.Oracle.CompletedOrder

/-! # Recovering a unique tree by running on a recording algebra -/

@[expose] public noncomputable section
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
variable {sig : Signature n} {i : Fin n}
namespace Recording
local infixl:80 " ⋅ " => app
local infixr:70 " ∘ₚ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "P" => embed (Algebra.denote Term.pair)
local notation "idP" => embed (Algebra.denote Term.identity)
open Cut (numeral num_inj)
open Cut.OpenModel (pair_eq)

def record : Church.Tree n → Completion
  | .symbol i => pair (numeral 0) (numeral i.val)
  | .app f x => pair (numeral 1) (pair (record f) (record x))

theorem injective : Function.Injective (record (n := n)) := by
  intro x
  induction x with
  | symbol i =>
    intro y h
    cases y with
    | symbol j =>
      rw [record,record,pair_eq] at h
      exact congrArg Church.Tree.symbol (Fin.ext (num_inj h.2))
    | app g y =>
      rw [record,record,pair_eq] at h
      exact (Nat.zero_ne_one (num_inj h.1)).elim
  | app f x ih jh =>
    intro y h
    cases y with
    | symbol i =>
      rw [record,record,pair_eq] at h
      exact (Nat.zero_ne_one (num_inj h.1).symm).elim
    | app g y =>
      rw [record,record,pair_eq,pair_eq] at h
      exact congrArg₂ Church.Tree.app (ih h.2.1) (jh h.2.2)

def node := B ⋅ (P ⋅ numeral 1) ∘ₚ P

def collect : Nat → Completion
  | 0 => idP
  | k+1 => B ⋅ (collect k) ∘ₚ node

def inputs (sig : Signature n) (i : Fin n) :=
  collect (sig i) ⋅ record (.symbol i)

theorem step (k : Nat) (f x : Church.Tree n) :
    collect (k+1) ⋅ record f ⋅ record x = collect k ⋅ record (.app f x) := by
  rw [collect,comp_apply]
  change (collect k ∘ₚ (node ⋅ record f)) ⋅ record x = _
  rw [comp_apply,node,comp_apply]
  change collect k ⋅ ((P ⋅ numeral 1 ∘ₚ P ⋅ record f) ⋅ record x) = _
  rw [comp_apply]; rfl

theorem replay {k : Nat} {t : Church.Tree n} (i : Church.Fits sig k t) :
    eval concrete (inputs sig) t = collect k ⋅ record t := by
  induction i with
  | symbol => rfl
  | app _ _ ih jh =>
    rw [eval,ih,jh,show collect 0 = idP from rfl]
    change app _ (app idP _) = _
    rw [identity_apply,step]

theorem exact {t : Church.Tree n} (i : Church.Fits sig 0 t) :
    eval concrete (inputs sig) t = record t := by
  rw [replay i,collect,identity_apply]

end Recording
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
