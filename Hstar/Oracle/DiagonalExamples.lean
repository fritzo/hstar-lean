module

public import Hstar.Oracle.DiagonalSyntax
public import Hstar.Oracle.DiagonalPolynomial
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # The guarded equation on polynomial data and the need for coverage -/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation Generation.Layer DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)

theorem polynomial_guard {a : Shape} {f dec : Term} (h : a.Checks f dec) (x : Completion) :
    let e := enumTerm a.transformer f
    app (value (left e (program a dec))) x = app (value (right e)) x ↔ x ∈ a.data f := by
  have u : Enumerates (a.data f) (value (enumTerm a.transformer f)) := by
    rw [value_enum]
    exact enumerates a.presents a.regular.mono _
  dsimp only
  rw [guard_iff,domain_eq u (polynomial h)]
  rfl

/-- Read a point from one call to p and return the second component
of the result of calling p at that point. -/
def read := (Term.box ▹ (Term.k ▹ Term.identity)) ◆
  (Term.s ▹ Term.identity ▹ ((Term.box ▹ Term.k) ◆ (Term.box ▹ Term.bottom)))

def attach := Term.k ◆ Term.pair

private theorem read_at (p : Completion) :
    app (value read) p =
      app Cut.OpenModel.tl (app p (app Cut.OpenModel.hd (app p (embed (⊥ : Behavior))))) := by
  simp only [read,Term.box,value_comp,value_app,value_bot,comp_apply,
    show value .s = S from rfl,show value .identity = I from rfl,subs_apply,identity_apply]
  change app _ (app p (app _ (app (app box _) p))) = _
  rw [box_at]
  rfl

/-- Without the box bound, the remaining equation can accept every
completed value, even when both parameters are finite. -/
theorem unbounded (x : Completion) :
    select (value read) (app (value attach) x) = app box x := by
  apply ext_app
  intro f
  have at_point (y : Completion) :
      app (app (app (value attach) x) y) (app f y) = pair x (app f y) := by
    rw [attach,value_comp,comp_apply,show value .k = K from rfl,k_apply]
    rfl
  rw [select,tran_apply,guard_apply,read_at,subs_apply,at_point,Cut.OpenModel.tl_pair,
    subs_apply,at_point,Cut.OpenModel.hd_pair,box_at]

end Hstar.Observation.Completion.Diagonal
