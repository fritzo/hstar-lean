module

public import Hstar.Oracle.DiagonalRecursion
public import Hstar.Oracle.LayerArithmetic
public import Hstar.Oracle.LayerScanPower
import Hstar.Oracle.LayerScanDomain
import Hstar.Oracle.CompletedOrder

/-! # Finite comparison programs for polynomial datatypes

Only the shape and the decoder enter the comparison term. Either the
enumeration equation or the callback equation suffices for its correctness.
Empty and finite carriers are included.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal
open Generation Generation.Layer DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)

/-- Apply the two component comparisons to the same recursive argument. -/
def alternatives (a b : Term) :=
  Term.s ▹ (dispatch ◆ (Term.b ▹ onLeft) ◆ a) ▹
    ((Term.b ▹ (dispatch ▹ .bottom)) ◆ b)

def pairs (a b : Term) := Term.s ▹ (testPair ◆ a) ▹ b

theorem alternatives_at (a b : Term) (s : Completion) :
    app (value (alternatives a b)) s =
      DataPrograms.sumTest (app (value a) s) (app (value b) s) := by
  simp only [alternatives,value_app,value_comp,show value .s = S from rfl,subs_apply,
    comp_apply,show value dispatch = DataPrograms.dispatch from rfl,DataPrograms.dispatch_at,
    onLeft,value_bot]
  rfl

theorem pairs_at (a b : Term) (s : Completion) :
    app (value (pairs a b)) s =
      app (app DataPrograms.pairTest (app (value a) s)) (app (value b) s) := by
  rw [pairs,value_app,value_app,show value .s = S from rfl,subs_apply,value_comp,comp_apply]
  rfl

def tests : Shape → Term
  | .atom _ => Term.k ▹ (Term.k ▹ (Term.k ▹ .identity))
  | .slot => .identity
  | .either a b => alternatives (tests a) (tests b)
  | .both a b => pairs (tests a) (tests b)

theorem lifts (a : Shape) : Lifts a.layer (value (tests a)) := by
  induction a with
  | atom z =>
    intro X D s _
    rintro _ rfl
    simp only [tests,value_app,show value .k = K from rfl,k_apply]
    exact ⟨rfl,fun _ e ne => (ne e).elim⟩
  | slot =>
    intro X D s h
    rw [tests,show value .identity = I from rfl,identity_apply]
    exact h
  | either _ _ i j =>
    intro X D s h
    rw [tests,alternatives_at]
    exact (i h).sum (j h)
  | both _ _ i j =>
    intro X D s h
    rw [tests,pairs_at]
    exact (i h).product (j h)

def program (a : Shape) (dec : Term) :=
  Term.leastFixedPoint ▹ ((Term.b ▹ shift dec) ◆ shift dec ◆ tests a)

theorem value_program (a : Shape) (dec : Term) :
    value (program a dec) = compare (value (tests a)) (value dec) := by
  simp only [program,shift,value_app,value_comp]
  rfl

variable {a : Shape} {f dec : Term}

theorem polynomial (h : a.Checks f dec) :
    Certified (a.data f) (value (program a dec)) := by
  rw [value_program]
  exact (lifts a).certified a.regular.mono (generated a.regular.mono _)
    ((Shape.check_iff ..).mp h)

theorem callback {D : Set Completion} {u : Completion} (g : Generates a.layer u D)
    (d : a.Check u (value dec)) : Certified D (value (program a dec)) := by
  rw [value_program]
  exact (lifts a).certified a.regular.mono g ((a.traverses.decoded_iff g).mp d)

end Hstar.Observation.Completion.Diagonal
