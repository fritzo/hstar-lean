module

import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.MaskInterval
import Hstar.Oracle.MaskCenter

/-! # A finite term for the bottom of the Boolean center
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
namespace MaskStream
open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Samples.Deflation
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)

def missTerm := Term.j ▹ (Term.c ▹ Term.b) ▹ Term.b
def nextTerm := Term.b ◆ missTerm
def move := (Term.b ▹ shift nextTerm) ◆ shift putR
def zero := putL ▹ Term.identity
def floorTerm := Term.closure ▹ move ▹ Term.b ▹ zero ▹ (missTerm ▹ Term.bottom)

theorem miss_at (x : Completion) : app (value missTerm) x = miss x := by
  simp only [missTerm,value_app]
  change app (app (app J (app C B)) B) x = _
  rw [j_apply,sup_app]
  rfl

theorem next_at (i : ℕ) : app (value nextTerm) (gap i) = gap (i+1) := by
  rw [nextTerm,value_comp,comp_apply,miss_at]
  rfl

theorem shift_eq (t : Term) : value (shift t) = Orbit.shift (value t) := by
  simp only [shift,value_app]
  rfl

theorem move_at (f x y : Completion) :
    app (app (app (value move) f) x) y =
      app (app f (app (value putR) x)) (app (value nextTerm) y) := by
  rw [move,value_comp,comp_apply,value_app,shift_eq,shift_eq]
  change app (app (comp _ _) x) y = _
  rw [comp_apply,Orbit.shift_at,Orbit.shift_at]

theorem move_sup (s : ℕ → Completion) :
    app (value move) (⨆ i, s i) = ⨆ i, app (value move) (s i) := by
  apply ext_app
  intro x
  apply ext_app
  intro y
  simp only [move_at,iSup_app_left]

theorem moving (i n : ℕ) :
    app (app ((app (value move))^[n] B) (atom i)) (gap i) =
      comp (atom (i+n)) (gap (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',move_at,← atom_succ,next_at,ih,Nat.succ_add,Nat.add_succ]

theorem floor_exact : value floorTerm = floor := by
  rw [floorTerm,value_app,value_app,value_app,value_app,show value .closure = V from rfl,
    closure_sup _ _ move_sup,iSup_app_left,iSup_app_left,zero,value_app,value_app,value_bot,miss_at]
  apply iSup_congr
  intro n
  have u := moving 0 n
  rw [Nat.zero_add] at u
  exact u

theorem complement_exact (p q : Completion) :
    p ⊔ q = value allTerm ∧ comp p q = value floorTerm ↔
      ∃! s, p = region s ∧ q = region sᶜ := by
  rw [all_eq,floor_exact]
  exact center

end MaskStream

end Hstar.Observation.Completion
