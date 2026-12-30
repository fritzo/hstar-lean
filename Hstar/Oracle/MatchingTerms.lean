module

public import Hstar.Oracle.GuardedMatching
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedOrder

/-! # Finite syntax for the matching comparison and exclusion equation

Inputs are only the two enumerators and the edge programs, plus the
starting points for the exclusion test. The output contains neither
predicate projections nor the equality tests for the presentations.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Matching.Syntax
open DataTerms Generation Reflection
open Shallow.Basis (concrete)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def first := Term.c ▹ Term.identity ▹ Term.k
def second := Term.c ▹ Term.identity ▹ (Term.k ▹ Term.identity)
def push (f g : Term) := Term.s ▹ (Term.pair ◆ f) ▹ g
def swap := shift (push second first)

def both (a b : Term) := Term.s ▹ (dispatch ◆ a) ▹ (b ◆ swap)

def start (r : Term) :=
  (Term.s ▹ (Term.s ▹ (r ◆ first ◆ first) ▹ (second ◆ first))) ◆
    shift (push (first ◆ first) second)

def reply (e t : Term) := (Term.b ▹ e) ◆ (Term.s ▹ (Term.s ◆ t ◆ second)) ◆
  shift (second ◆ first) ◆ curry

def pairs (e d : Term) := e ◆ (Term.b ▹ d) ◆ curry
def side (e d : Term) := pairs (pairs e e) d
def challenges (e d : Term) :=
  Term.j ▹ (side e d ◆ shift .inl) ▹ (side d e ◆ shift .inr)

def lhs (e d r t : Term) := (selectorTerm ▹ challenges e d) ◆ both (start r) (start t)
def rhs (e d r t : Term) := (selectorTerm ▹ challenges e d) ◆
  (Term.b ▹ Term.div) ◆ both (reply d t) (reply e r)

def probe (f g : Term) := push (Term.s ▹ second ▹ (f ◆ first)) (Term.s ▹ second ▹ (g ◆ first))

def counter (a b f g : Term) := push
  (push ((Term.j ▹ a ▹ b) ◆ first) (probe f g))
  (push (b ◆ first) (Term.k ▹ (Term.pair ▹ Term.top ▹ Term.bottom)))

def exclude (e d r t x y : Term) :=
  counter (lhs e d r t) (rhs e d r t)
    (Term.c ▹ Term.identity ▹ (Term.pair ▹ x ▹ y)) Term.bottom

theorem value_push (f g : Term) :
    value (push f g) = concrete.push (value f) (value g) := by
  simp only [push,value_app,value_comp]
  rfl

theorem value_both (f g : Term) : value (both f g) = Matching.both (value f) (value g) := by
  simp only [both,swap,shift,first,second,value_app,value_comp,value_push]
  rfl

theorem value_start (r : Term) : value (start r) = Matching.start (value r) := by
  simp only [start,shift,first,second,value_app,value_comp,value_push]
  rfl

theorem value_reply (e t : Term) : value (reply e t) = Matching.reply (value e) (value t) := by
  simp only [reply,shift,curry,first,second,value_app,value_comp]
  rfl

theorem value_challenges (e d : Term) :
    value (challenges e d) =
      comp (DataPrograms.pairEnum (DataPrograms.pairEnum (value e) (value e)) (value d))
        (Orbit.shift Trees.leaf) ⊔
      comp (DataPrograms.pairEnum (DataPrograms.pairEnum (value d) (value d)) (value e))
        (Orbit.shift (embed (Algebra.denote .inr))) := by
  simp only [challenges,side,pairs,shift,curry,value_app,value_comp]
  change app (app (embed (Algebra.denote Term.j)) _) _ = _
  rw [j_apply]
  rfl

theorem value_counter (a b f g : Term) :
    value (counter a b f g) = counterexample (value a) (value b) (value f) (value g) := by
  have top : value .top = embed (Top.top : Behavior) := by rw [value,Behavior.denote_top]
  have j : value (Term.j ▹ a ▹ b) = value a ⊔ value b := by
    rw [value_app,value_app]
    exact j_apply _ _
  simp only [counter,probe,first,second,value_push,value_comp,j,value_app,value_bot,top]
  rfl

variable {α β : Type} {X : DataPrograms α} {Y : DataPrograms β} {e d : Term}
variable (he : value e = X.enum) (hd : value d = Y.enum)
include he hd

theorem value_lhs (r t : Term) :
    value (lhs e d r t) = Matching.lhs X Y (value r) (value t) := by
  rw [lhs,value_comp,value_app,value_challenges,he,hd,value_both,value_start,value_start]
  rfl

theorem value_rhs (r t : Term) :
    value (rhs e d r t) = Matching.rhs X Y (value r) (value t) := by
  rw [rhs,value_comp,value_app,value_challenges,value_comp,value_app,value_both,
    value_reply,value_reply,he,hd]
  rfl

variable {R : α → α → Prop} {T : β → β → Prop} {r t : Term}
variable (hr : Edge X R (value r)) (ht : Edge Y T (value t))
include hr ht

theorem comparison_at (p : Completion) :
    app (value (lhs e d r t)) p ≤ app (value (rhs e d r t)) p ↔
      IsBisim R T ((X.prod Y).space.support p) := by
  rw [value_lhs he hd,value_rhs he hd,check hr ht]

theorem exclude_at {x y : Term} {i : α} {j : β} (hx : value x = X.point i)
    (hy : value y = Y.point j) :
    NoRoot (value (exclude e d r t x y)) ↔ ¬ Similar R T i j := by
  simp only [exclude,value_counter,value_lhs he hd,value_rhs he hd,value_bot,value_app,hx,hy]
  exact (noRoot hr ht _ _).symm

end Hstar.Observation.Completion.Matching.Syntax
