module

public import Hstar.Oracle.MaskTests
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A common iterator on singletons for arbitrary steps
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
namespace MaskStream
open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

local notation "B" => embed (Algebra.denote Term.b)
def body := (Term.b ▹ (Term.s ▹ more)) ◆ shift (shift previous) ◆ Term.b
def start := Term.c ▹ readL
def fold := shift start ◆ Term.closure ◆ body
def add := fold ▹ next
def mul := (Term.c ▹ fold ▹ seed) ◆ add

theorem body_at (g r p : Completion) :
    app (app (app (value body) g) r) p =
      app (app (value more) p) (app g (app r (app (value previous) p))) := by
  rw [body,value_comp,comp_apply,value_app,value_app,value_comp,comp_apply,shift_eq,shift_eq]
  change app (app (comp (app S (value more))
    (app (Orbit.shift (Orbit.shift (value previous))) (app B g))) r) p = _
  rw [comp_apply,subs_apply,Orbit.shift_at]
  change app _ (app (comp g _) p) = _
  rw [comp_apply,Orbit.shift_at]

theorem fold_at (g b : Completion) :
    app (app (value fold) g) b = app (app V (app (value body) g)) (app (value start) b) := by
  rw [fold,value_comp,value_comp,comp_apply,shift_eq,Orbit.shift_at,comp_apply]
  rfl

theorem start_at (b x : Completion) :
    app (app (value start) b) x = app (app (value readL) x) b := by
  rw [start,value_app]
  exact tran_apply ..

theorem closure_open (a b : Completion) :
    app (app V a) b = b ⊔ app a (app (app V a) b) := by
  have u := sup_le (le_closure a b) (map_closure_le a b)
  exact le_antisymm (closure_le le_sup_left ((app_mono le_rfl u).trans le_sup_right)) u

theorem open_fold (g b p : Completion) :
    app (app (app (value fold) g) b) p = app (app (value readL) p) b ⊔
      app (app (value more) p)
        (app g (app (app (app (value fold) g) b) (app (value previous) p))) := by
  rw [fold_at]
  conv_lhs => rw [closure_open,sup_app,start_at,body_at]

theorem fold_zero (g b : Completion) :
    app (app (app (value fold) g) b) (number 0) = b := by
  rw [open_fold,head_first,identity_apply,more_zero,bot_apply,sup_eq_left.mpr (embed_bot_le _)]

theorem fold_next (g b : Completion) (n : ℕ) :
    app (app (app (value fold) g) b) (number (n+1)) =
      app g (app (app (app (value fold) g) b) (number n)) := by
  rw [open_fold,head_next,bot_apply,more_next,identity_apply,previous_at,
    sup_eq_right.mpr (embed_bot_le _)]

theorem fold_apply (g b : Completion) (n : ℕ) :
    app (app (app (value fold) g) b) (number n) = (app g)^[n] b := by
  induction n with
  | zero => exact fold_zero g b
  | succ n ih => rw [fold_next,ih,Function.iterate_succ_apply']

theorem add_at (m n : ℕ) :
    app (app (value add) (number m)) (number n) = number (m+n) := by
  rw [add,value_app]
  induction n with
  | zero => exact fold_zero _ _
  | succ n ih => rw [fold_next,ih,next_at_number,Nat.add_succ m n]

theorem mul_at (m n : ℕ) :
    app (app (value mul) (number m)) (number n) = number (m*n) := by
  rw [mul,value_comp,comp_apply,value_app,value_app,show value .c = C from rfl,tran_apply,seed_at]
  induction n with
  | zero => rw [fold_zero,Nat.mul_zero]
  | succ n ih => rw [fold_next,ih,add_at,Nat.mul_succ,Nat.add_comm]

end MaskStream

end Hstar.Observation.Completion
