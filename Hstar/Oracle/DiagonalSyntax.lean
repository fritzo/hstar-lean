module

public import Hstar.Oracle.DiagonalDomain
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedOrder

/-! # One program equation defining an unconditionally certified carrier -/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "J" => embed (Algebra.denote Term.j)
local notation "S" => embed (Algebra.denote Term.s)

/-- Send x to the pair of the expanded bound and the selected consumer. -/
def left (e t : Term) :=
  Term.s ▹ (Term.pair ◆ (Term.j ▹ e) ◆ Term.box) ▹
    ((Term.c ▹ (selectorTerm ▹ e)) ◆ t)

/-- Send x to the pair of the original bound and the box of x. -/
def right (e : Term) := (Term.pair ▹ e) ◆ Term.box

theorem guard_iff (e t : Term) (x : Completion) :
    app (value (left e t)) x = app (value (right e)) x ↔ Domain (value e) (value t) x := by
  have b : value Term.box = box := by rw [Term.box,value_app]; rfl
  simp only [left,right,value_app,value_comp,comp_apply,b,show value .s = S from rfl,
    show value .j = J from rfl,subs_apply,j_apply]
  change pair (value e ⊔ app box x) (select (value e) (app (value t) x)) =
    pair (value e) (app box x) ↔ _
  rw [Cut.OpenModel.pair_eq,sup_eq_left]
  rfl

theorem guard_certified (e t : Term) :
    Certified (fun x => app (value (left e t)) x = app (value (right e)) x) (value t) := by
  simp only [guard_iff]
  exact domain_certified _ _

end Hstar.Observation.Completion.Diagonal
