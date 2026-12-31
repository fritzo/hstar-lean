module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TraceTest
import Hstar.Oracle.OrbitObservers

/-! # Naturality of the entire observer under a change of state -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "P" => embed (Algebra.denote Term.pair)
variable {d e f g x y z w a b r : Completion}

open DataTerms (value value_comp value_app)

/-- Curried form of the observer, transition first, then output, then state. -/
def machine : Term :=
  let p := Term.c ▹ Term.b
  (Term.b ▹ Term.leastFixedPoint) ◆ (p ▹ (Term.s ◆ (Term.b ▹ Term.pair))) ◆
    p ◆ (p ▹ Term.b) ◆ p ◆ Term.c

theorem machine_at (d f : Completion) : value machine •ₐ d •ₐ f = record d f := by
  simp only [machine,value_comp,value_app]
  change ((B •ₐ Y ○ (C •ₐ B •ₐ (S ○ (B •ₐ P))) ○ (C •ₐ B) ○
    (C •ₐ B •ₐ B) ○ (C •ₐ B) ○ C) •ₐ d) •ₐ f = _
  simp only [comp_apply,blue,pre]
  rfl

theorem test_machine (d x : Completion) : test d x = C •ₐ (value machine •ₐ d) •ₐ x := by
  apply ext_app
  intro f
  rw [test_at,tran_apply,machine_at]

def intertwines (d e r : Completion) :=
  (B •ₐ r) ○ d = (C •ₐ B •ₐ r) ○ e

theorem inter_iff :
    intertwines d e r ↔ ∀ a z, r •ₐ (d •ₐ a •ₐ z) = e •ₐ a •ₐ (r •ₐ z) := by
  have eq (a z : Completion) :
      ((B •ₐ r) ○ d) •ₐ a •ₐ z = r •ₐ (d •ₐ a •ₐ z) ∧
      ((C •ₐ B •ₐ r) ○ e) •ₐ a •ₐ z = e •ₐ a •ₐ (r •ₐ z) := by
    rw [comp_apply,blue,comp_apply,pre,comp_apply]
    exact ⟨rfl,rfl⟩
  constructor
  · intro h a z
    exact (eq a z).1.symm.trans ((congrArg (fun p => p •ₐ a •ₐ z) h).trans (eq a z).2)
  exact fun h => ext_app fun a => ext_app fun z =>
    (eq a z).1.trans ((h a z).trans (eq a z).2.symm)

/-- One conclusion for all output programs and all initial states. -/
theorem natural (h : intertwines d e r) :
    (value machine •ₐ d) ○ (C •ₐ B •ₐ r) = (C •ₐ B •ₐ r) ○ (value machine •ₐ e) := by
  apply ext_app
  intro f
  apply ext_app
  intro z
  rw [comp_apply,comp_apply,pre r (value machine •ₐ e •ₐ f),comp_apply,machine_at,machine_at]
  rw [← test_at,← test_at,← comp_apply,fusion (inter_iff.mp h)]

end Hstar.Observation.Completion.TraceTest
