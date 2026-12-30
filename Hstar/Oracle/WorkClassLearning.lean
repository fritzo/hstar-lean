module

public import Hstar.Oracle.WorkConservation
public import Hstar.Oracle.ClassOps
public import Hstar.Oracle.WorkClassTheory
import Hstar.Oracle.WorkExactImage

/-! # Learning certified class assertions is conservative on all program claims
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership Hstar.Membership.Classes

/-- A finite list of discoveries, entered as unconditional proof facts. -/
def reports (ps : List Sentence) : Bundle :=
  ps.map fun p => assume (target (Founded.assertion relational p))

theorem learning {s : Bundle} {b : Bool} (d : Founded.theory b relational ⊆ s)
    {ps : List Sentence} (h : Certified (reports ps)) :
    Signed.Conservative s (reports ps) := by
  apply Signed.iff_local.mpr
  intro c m σ l a e
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  cases e with
  | forward =>
    have t : (target (Founded.assertion relational p)).True :=
      h _ (List.mem_map_of_mem (f := fun q => assume (target (Founded.assertion relational q))) i)
        σ trivial
    exact Signed.lift (fun _ k => List.mem_append_left _ (d k)) (reify b p t)
  | reverse _ _ v => cases v

theorem learning_iff (b : Bool) (ps : List Sentence) :
    Signed.Conservative (Founded.theory b relational) (reports ps) ↔ Certified (reports ps) := by
  refine ⟨fun h => ?_,learning (List.Subset.refl _)⟩
  intro c m σ
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  intro _
  change (target (Founded.assertion relational p)).True
  apply Proves.sound (setModel b)
  apply (h _ (List.Subset.refl _) _).mp
  exact .fire (List.mem_append_right _ m) σ (fun _ k => nomatch k)

end Hstar.Observation.Completion.Reflection.Work.Graph
