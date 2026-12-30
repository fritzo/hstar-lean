module

import Hstar.Oracle.KernelOrder
public import Hstar.Oracle.CompactGuard
public import Hstar.Oracle.SequentTerms
public import Hstar.Oracle.FiniteSemantics
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Two ordinary equations in place of quantified step and goal
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Sequent Spelling

def Alphabet.guardTerm (a : Alphabet) := selectorTerm ▹ a.orbitTerm
def Alphabet.stepTerm (a : Alphabet) (f : Term) :=
  a.guardTerm ◆ (Term.b ▹ Term.div) ◆ f

def shortStep (a : Alphabet) (f : Term) :=
  Raw.eq (Term.join a.guardTerm (a.stepTerm f)) (a.stepTerm f)
def shortGoal (a : Alphabet) := Raw.eq a.orbitTerm Term.bottom

def family (f : Term) := Raw.zeros first (f ◆ second)

def longStep (a : Alphabet) (f : Term) :=
  Raw.every (Raw.data a) ((family f).imp (family .identity))
def longGoal (a : Alphabet) := Raw.every (Raw.data a) (family .identity)

theorem longStep_eq (a : Alphabet) (f : Term) :
    Raw.cell a (longStep a f) = Sequent.step (guardCell a) (code a f) := by
  rw [longStep,Raw.every_eq,Raw.data_eq]
  rfl

theorem longGoal_eq (a : Alphabet) :
    Raw.cell a (longGoal a) =
      bound (guardCell a) (Sequent.test (Sequent.basis (Program a)).i) := by
  rw [longGoal,Raw.every_eq,Raw.data_eq]
  rfl

theorem value_guard (a : Alphabet) :
    value a.guardTerm = guard (orbit (value a.z) (value a.s)) := by
  rw [Alphabet.guardTerm,value_app,value_orbit]
  rfl

theorem value_step (a : Alphabet) (f : Term) :
    value (a.stepTerm f) =
      kernelStep (guard (orbit (value a.z) (value a.s))) (value f) := by
  rw [Alphabet.stepTerm,value_comp,value_guard,value_comp,value_app,Merge.value_div]
  rfl

theorem join_at (x y : Term) (e : Completion) :
    app (value (Term.join x y)) e = app (value x) e ⊔ app (value y) e := by
  rw [Term.join,value_app,value_app,show value .j = embed (Algebra.denote Term.j) from rfl,
    j_apply,sup_app]

variable {a : Alphabet} (h : a.Valid)

theorem shortStep_at (f : Term) (p : Completion) :
    Sat h (Raw.cell a (shortStep a f)) p ↔
      Sat h (Sequent.step (guardCell a) (code a f)) p := by
  rw [shortStep,Raw.eq_eq,eq_at,run_code,run_code,join_at,sup_eq_right,value_guard,value_step,
    kernelStep_at (guard_exact (orbit_enumerates _ _) h.toSplits.selectable)]
  simp only [Sequent.step,bound_at,guard_at,arrow_at,test_at,run_i,identity_apply,run_code,Data]

theorem shortGoal_at (p : Completion) :
    Sat h (Raw.cell a (shortGoal a)) p ↔
      Sat h (bound (guardCell a) (Sequent.test (Sequent.basis (Program a)).i)) p := by
  rw [shortGoal,Raw.eq_eq,eq_at,run_code,run_code,value_orbit,value_bot,bot_apply,
    all_zeros (orbit_enumerates _ _)]
  simp only [bound_at,guard_at,test_at,run_i,identity_apply,Data]

theorem short_total (f : Term) :
    Implies h (Raw.cell a (shortStep a f)) (Raw.cell a (shortGoal a)) ↔
      Sequent.Total (Implies h) (guardCell a) (code a f) := by
  simp only [Implies,shortStep_at,shortGoal_at,Sequent.Total]

/-- A positive equality premise supplied by the ambient order. -/
def Below (a : Alphabet) (f g : Term) := code a (Term.join f g) = code a g

include h in
theorem Below.sound {f g : Term} (b : Below a f g) : value f ≤ value g := by
  have e := ((code_eq _ _ _).mp b).sound h
  rw [Term.join,value_app,value_app,show value .j = embed (Algebra.denote Term.j) from rfl,
    j_apply,sup_eq_right] at e
  exact e

theorem step_mono {f g : Term} (b : Below a f g) :
    Implies h (Raw.cell a (shortStep a f)) (Raw.cell a (shortStep a g)) := by
  simp only [Implies,shortStep_at,Sequent.step,bound_at,guard_at,arrow_at,test_at,
    run_i,identity_apply,run_code]
  intro p hp x hx e
  apply hp x hx
  exact le_antisymm ((app_mono (app_mono (b.sound h) le_rfl) le_rfl).trans e.le)
    (embed_bot_le _)

def zeroTest (f : Term) := Raw.eq f Term.bottom

theorem zero_mono {f g : Term} (b : Below a g (Term.div ◆ f)) :
    Implies h (Raw.cell a (zeroTest f)) (Raw.cell a (zeroTest g)) := by
  have l := b.sound h
  rw [value_comp,Merge.value_div,Kernel.consequence] at l
  simp only [Implies,zeroTest,Raw.eq_eq,eq_at,run_code,value_bot,bot_apply]
  exact l

end Hstar.Observation.Completion.Reflection.Finite
