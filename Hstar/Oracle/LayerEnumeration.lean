module

public import Hstar.Oracle.GuardedLayers
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A single finite fixed point enumerates an arbitrary presented layer
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer

open DataTerms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

def carrier (F : Family) (f : Completion) : Set Completion :=
  {x | ∀ D, app f '' F D ⊆ D → x ∈ D}

/-- A program acts on enumerators, including those of non-discrete sets. -/
def Presents (F : Family) (u : Completion) :=
  ∀ D : Set Completion, Enumerates (F D) (app u (boxes D))

def step (u f : Completion) := comp (Orbit.shift (Orbit.shift f)) u

def enumerate (u f : Completion) := app Y (step u f)

variable {F : Family} {D : Set Completion} {u f k : Completion}

theorem generated (r : Monotone F) (f : Completion) : Generates F f (carrier F f) where
  closed := by
    rintro _ ⟨x,hx,rfl⟩
    intro D h
    exact h ⟨x,r (show carrier F f ⊆ D from fun _ a => a D h) hx,rfl⟩
  least D h _ a := a D h

theorem map_enum {e : Completion} (he : Enumerates D e) (f : Completion) :
    Enumerates (app f '' D) (comp e (Orbit.shift f)) := by
  intro g
  rw [comp_apply,he]
  refine le_antisymm (iSup_le fun x => le_iSup_of_le ⟨_,x.val,x.property,rfl⟩ ?_) (iSup_le ?_)
  · exact (Orbit.shift_at ..).le
  intro y
  obtain ⟨x,hx,b⟩ := y.property
  rw [← b]
  exact le_iSup_of_le ⟨x,hx⟩ (Orbit.shift_at ..).ge

theorem step_eq (h : Presents F u) (f : Completion) (D : Set Completion) :
    app (step u f) (boxes D) = boxes (app f '' F D) := by
  rw [step,comp_apply,Orbit.shift,tran_apply]
  exact (map_enum (h D) f).eq_boxes

theorem enumerate_eq (h : Presents F u) (g : Generates F f D) :
    enumerate u f = boxes D := by
  have mono {A B : Set Completion} (l : A ⊆ B) : boxes A ≤ boxes B :=
    iSup_le fun i => le_iSup_of_le ⟨_,l i.property⟩ le_rfl
  apply le_antisymm
  · apply Y_le
    rw [step_eq h]
    exact mono g.closed
  let X : Set Completion := {x | app box x ≤ enumerate u f}
  have inc : boxes X ≤ enumerate u f := iSup_le fun i => i.property
  have fixed : app (step u f) (enumerate u f) = enumerate u f := by
    unfold enumerate
    approximate_completion
    rw [Behavior.leastFixedPoint_apply,← Behavior.fixed_unfold]
  have b := (app_mono (le_refl (step u f)) inc).trans_eq fixed
  rw [step_eq h] at b
  have post : app f '' F X ⊆ X := by
    intro x hx
    exact (le_iSup (fun y : {y // (app f '' F X) y} => app box y.val) ⟨x,hx⟩).trans b
  exact (mono (g.least X post)).trans inc

theorem enumerates (h : Presents F u) (r : Monotone F) (f : Completion) :
    Enumerates (carrier F f) (enumerate u f) := by
  rw [enumerate_eq h (generated r f)]
  exact boxes_enumerates _

def arguments (u f : Completion) := app u (enumerate u f)

theorem presents_arguments (h : Presents F u) (r : Monotone F) (f : Completion) :
    Enumerates (F (carrier F f)) (arguments u f) := by
  rw [arguments,enumerate_eq h (generated r f)]
  exact h _

theorem certified (h : Presents F u) (r : Regular F)
    (b : RoundTrip (arguments u f) f k) :
    Selectable (carrier F f) ∧ Guards (carrier F f) (guard (enumerate u f)) := by
  have p := b.selectable (generated r.mono f) r (presents_arguments h r.mono f)
  exact ⟨p,guard_exact (enumerates h r.mono f) p⟩

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def enumTerm (u f : Term) := Term.leastFixedPoint ▹ (shift (shift f) ◆ u)

def testTerm (u f : Term) := selectorTerm ▹ (u ▹ enumTerm u f)

theorem value_enum (u f : Term) : value (enumTerm u f) = enumerate (value u) (value f) := by
  simp only [enumTerm,shift,value_app,value_comp]
  rfl

theorem value_test (u f : Term) :
    value (testTerm u f) = guard (arguments (value u) (value f)) := by
  rw [testTerm,value_app,value_app,value_enum]
  rfl

end Hstar.Observation.Completion.Generation.Layer
