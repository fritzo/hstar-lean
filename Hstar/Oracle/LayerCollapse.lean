module

public import Hstar.Oracle.LayerCases
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Why enumeration alone cannot justify input induction
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "L" => embed (Algebra.denote Term.inl)

namespace Shape
open DataTerms
namespace Collapse

def unary := either (atom .identity) slot
def roll := DataTerms.cases .bottom .top

theorem base : app (value roll) (app L I) = BOT := by
  rw [roll,cases_value,show L = Trees.leaf from rfl,Trees.cases_leaf,value_bot,bot_apply]

theorem step (x : Completion) : app (value roll) (app R x) = TOP := by
  rw [roll,cases_value,DataPrograms.cases_right,Reflection.Merge.value_top,top_apply]

theorem contains : TOP ∈ unary.data roll := by
  have g := (generated unary.regular.mono (value roll)).closed
  have m : BOT ∈ unary.data roll := g ⟨_,Or.inl ⟨I,rfl,rfl⟩,base⟩
  exact g ⟨_,Or.inr ⟨_,m,rfl⟩,step BOT⟩

theorem dominates (x : Completion) (m : x ∈ unary.layer (unary.data roll)) :
    ∃ y ∈ unary.layer (unary.data roll), x ≤ y ∧
      app (comp I (value roll)) x ≤ app (comp (value unary.gather) (unary.map I)) y := by
  rw [comp_apply,identity_apply]
  rcases m with ⟨u,h,rfl⟩|⟨u,_,rfl⟩
  · have e : u = I := h
    subst u
    refine ⟨_,Or.inl ⟨I,rfl,rfl⟩,le_rfl,?_⟩
    change app _ (app L I) ≤ _
    rw [base]
    exact embed_bot_le _
  have z : app R TOP ∈ unary.layer (unary.data roll) := Or.inr ⟨_,contains,rfl⟩
  refine ⟨_,z,app_mono le_rfl (le_embed_top _),?_⟩
  rw [step,comp_apply,map_id z,unary,gather,cases_value,DataPrograms.cases_right,gather]
  exact (identity_apply _).ge

/-- The guard hides a failed step, even with no divergence test. -/
theorem counterexample :
    app (unary.input roll) (comp I (value roll)) ≤
      app (unary.input roll) (comp (value unary.gather) (unary.map I)) ∧
    app (unary.scan roll) I ≠ BOT := by
  constructor
  · rw [input,value_test]
    have e := presents_arguments unary.presents unary.regular.mono (value roll)
    apply le_of_app_le
    intro t
    rw [guard_apply,guard_apply,e,e]
    apply iSup_le
    intro x
    obtain ⟨y,m,l,r⟩ := dominates _ x.property
    apply le_iSup_of_le ⟨y,m⟩
    rw [subs_apply,subs_apply]
    exact app_mono (app_mono le_rfl l) r
  intro z
  have e := (scan_iff ..).mp z _ contains
  rw [identity_apply] at e
  exact Behavior.bot_ne_top (embedding.injective e.symm)

end Collapse
end Shape

end Hstar.Observation.Completion.Generation.Layer
