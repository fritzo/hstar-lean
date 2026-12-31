module

public import Hstar.Oracle.ChurchParametric
public import Hstar.Oracle.DevelopmentSK

/-! # Raw computation of Church data uses only S and K reduction -/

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
variable {sig : Signature n} {i : Fin n}

namespace Computation
open Development
open scoped Algebra

def operations (A : Type) [CombinatoryAlgebra A] : Ops A where
  const := Algebra.denote
  post t y := Algebra.denote t ⬝ y
  ap := Algebra.app

theorem operational (A : Type) [CombinatoryAlgebra A] : Actions (operations A) where
  identity := Algebra.identity_apply
  dot f g x := Algebra.b_apply _ _ _
  sub f g x := Algebra.s_apply _ _ _
  const f x := Algebra.k_apply _ _
  push_at f g x := by
    change Algebra.denote (push f g) ⬝ x = Algebra.denote Term.pair ⬝
      (Algebra.denote f ⬝ x) ⬝ (Algebra.denote g ⬝ x)
    simp only [push,pointwise,Term.comp,Algebra.denote,CombinatoryAlgebra.app_s,Algebra.b_apply]
  couple_first x y := by
    change Algebra.denote first ⬝ (Algebra.denote Term.pair ⬝ x ⬝ y) = x
    simp only [first,Algebra.denote,Algebra.c_apply,Algebra.identity_apply,Algebra.pair_apply,
      CombinatoryAlgebra.app_k]
  couple_second x y := by
    change Algebra.denote second ⬝ (Algebra.denote Term.pair ⬝ x ⬝ y) = y
    simp only [second,Algebra.denote,Algebra.c_apply,Algebra.identity_apply,Algebra.pair_apply,
      CombinatoryAlgebra.app_k]
  beta t x y := by
    change Algebra.denote (U ▹ t) ⬝ x ⬝ y =
      Algebra.denote t ⬝ (Algebra.denote Term.pair ⬝ y ⬝ x)
    simp only [Finite.unc,DataTerms.curry,Term.comp,Algebra.denote,Algebra.b_apply,Algebra.c_apply]

def terms : Ops Term where
  const := id
  post := Term.app
  ap := Term.app

def execute (v : X) (e r : Term) (a : Fin n → Term) :=
  run terms (term v ▹ e ▹ r) a

theorem put_run (f : Term) (a : Fin n → Term) :
    put (run terms f a) = run (operations Free) (put f) (fun i => put (a i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih _ (fun i => a i.succ)

theorem put_eval (a : Fin n → Term) (t : Church.Tree n) :
    put (eval terms a t) = eval (operations Free) (fun i => put (a i)) t := by
  induction t with
  | symbol => rfl
  | app f x i j => rw [eval,eval,← i,← j]; rfl

theorem raw {t : Church.Tree n} (i : Represents v t) (e r : Term) (a : Fin n → Term) :
    ∃ w, Reduces (execute v e r a) w ∧ Reduces (eval terms a t) w := by
  have h : put (execute v e r a) = put (eval terms a t) := by
    rw [execute,put_run,put_eval]
    have k := i (operational Free) (put e) (put r) (fun j => put (a j))
    change run _ ((Algebra.denote (term v) : Free) ⬝ put e ⬝ put r) _ = _ at k
    rw [Development.value] at k
    exact k
  exact Quotient.exact h

end Computation
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
