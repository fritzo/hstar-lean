module

public import Hstar.Oracle.CantorCheck
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.WitnessKey
public import Hstar.Oracle.WorkConservation
public import Hstar.Oracle.WorkCoverTransfer
import Hstar.Oracle.CantorHorn
import Hstar.Oracle.WitnessElimination

/-! # Stream search on the existing positive proof predicate, with one eliminable shortcut -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Discovery.Cantor
open Signed

def accepts := Witness.has judge expect

theorem read (f : Term) : (accepts f).True ↔ live (value f) := by
  rw [accepts,Witness.read,certified]

theorem witness (b flip : Bool) :
    Conservative (Cover.theory b flip) [Witness.row judge expect] :=
  Witness.conservative b flip _ _

def side (b : Bool) (f : Term) := f ◆ advance b

theorem split (f : Term) :
    (accepts f).True ↔ (accepts (side false f)).True ∧ (accepts (side true f)).True := by
  rw [read,read,read,side,side,value_comp,value_comp]
  exact halves _

def rules : Bundle :=
  [one fun f => ⟨[.nle (f ▹ .bottom) .bottom],accepts f⟩,
   one fun f => ⟨[accepts (side false f),accepts (side true f)],accepts f⟩,
   one fun f => ⟨[accepts f],accepts (side false f)⟩,
   one fun f => ⟨[accepts f],accepts (side true f)⟩,
   two fun f g => ⟨[accepts f,.le f g],accepts g⟩,
   one fun f => ⟨[accepts f],.nle f .bottom⟩]

theorem sound : Certified rules := by
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · intro σ h
    apply (read _).mpr
    apply (Discovery.Cantor.exact _).mp
    apply Derives.stop
    change ¬ value (σ 0 ▹ Term.bottom) ≤ value Term.bottom at h
    rwa [value_app,DataTerms.value_bot] at h
  · exact fun σ h => (split _).mpr h
  · exact fun σ h => ((split _).mp h).1
  · exact fun σ h => ((split _).mp h).2
  · intro σ h
    apply (read _).mpr
    intro s e
    apply (read _).mp h.1 s
    exact le_antisymm ((app_mono h.2 le_rfl).trans_eq e) (embed_bot_le _)
  intro σ h e
  change value (σ 0) ≤ value Term.bottom at e
  rw [DataTerms.value_bot] at e
  apply (read _).mp h (fun _ => true)
  rw [le_antisymm e (embed_bot_le _),bot_apply]

end Hstar.Observation.Completion.Reflection.Work.Cantor
