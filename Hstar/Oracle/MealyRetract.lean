module

public import Hstar.Oracle.MealyOnline
public import Hstar.Oracle.PresentedBits
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder

/-! # A finite projection and one equality for causality on typed Lean vector programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "S" => Term.s
local notation "L" => (Term.app Term.c Term.b)

open StreamOrder (bit bit_separated)
variable {F : Arrow Bool Bool} {t : Completion}

def forget := eval I ◆ S ◆ (L ▹ count)

def onlineProgram := K ◆ stream ◆ forget

theorem forget_at (r : Runs bit bit t F) :
    Implements (flatten F) (value forget •ₐ t) := by
  intro l
  rw [forget,value_comp,comp_apply,value_comp,comp_apply,value_app,value_app,
    eval_at,vc,vs,vb,vi,word,count_at,List.length_map]
  let v : Vector Bool l.length := ⟨l.toArray,List.size_toArray⟩
  have j : name bit v = encode (l.map bit) := by simp [name,v]
  rw [← j,r]
  rfl

theorem runs_online (r : Runs bit bit t F) :
    Runs bit bit (value onlineProgram •ₐ t) (restrict F) := by
  intro n v
  rw [onlineProgram,value_comp,comp_apply,vk,value_comp,comp_apply]
  change value stream •ₐ (value forget •ₐ t) •ₐ word v.toList = _
  rw [project_at (flatten_length F) (forget_at r),restrict,asArrow,name]
  simp [word]

def inspect := LeanVec.observe (e := bit) boolean

theorem causal_iff (r : Runs bit bit t F) :
    value inspect •ₐ (value onlineProgram •ₐ t) = value inspect •ₐ t ↔ Causal (flatten F) :=
  (reflect boolean bit_separated.injective (runs_online r) r).trans (restrict_iff F)

theorem twice (r : Runs bit bit t F) :
    value inspect •ₐ (value onlineProgram •ₐ (value onlineProgram •ₐ t)) =
      value inspect •ₐ (value onlineProgram •ₐ t) :=
  (reflect boolean bit_separated.injective (runs_online (runs_online r)) (runs_online r)).mpr
    (restrict_twice F)

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
