module

public import Hstar.Oracle.LayerChildren
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder

/-! # Testing the constructor cases on the input side
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)

open DataTerms
local notation "DIV" => embed Behavior.div

namespace Shape

def input (a : Shape) (f : Term) := value (testTerm a.transformer f)

variable {a : Shape} {f : Term} {p : Completion}

theorem input_exact (s : Selectable (a.data f)) :
    Guards (a.layer (a.data f)) (a.input f) := by
  rw [input,value_test]
  apply guard_exact (presents_arguments a.presents a.regular.mono _)
  exact selectable_iff_exposed.mpr
    ((a.regular.mono (selectable_iff_exposed.mp s)).trans (a.regular.lift _))

/-- No decoding or injectivity is needed if the results are selectable. -/
theorem input_induction (s : Selectable (a.data f)) :
    app (a.input f) (comp p (value f)) ≤
      app (a.input f) (comp DIV (comp (value a.gather) (a.map p))) ↔
        app (a.scan f) p = BOT := by
  rw [input_exact s,scan_iff]
  have g := generated a.regular.mono (value f)
  simp only [comp_apply,Kernel.implies]
  constructor
  · intro h y n
    let X := {z ∈ a.data f | app p z = BOT}
    suffices app (value f) '' a.layer X ⊆ X from (g.least _ this n).2
    rintro _ ⟨x,m,rfl⟩
    have v := a.regular.mono (show X ⊆ a.data f from fun _ u => u.1) m
    exact ⟨g.closed ⟨_,v,rfl⟩,h x v ((gather_iff v).mpr m)⟩
  exact fun h x m _ => h _ (g.closed ⟨_,m,rfl⟩)

theorem input_order (s : Selectable (a.data f)) :
    app (a.input f) (comp p (value f)) ≤
      app (a.input f) (comp (value a.gather) (a.map p)) ↔
        app (a.scan f) p = BOT := by
  rw [input_exact s]
  constructor
  · intro h
    rw [← input_induction s,input_exact s]
    intro x m
    rw [comp_apply DIV,Kernel.implies]
    exact fun e => le_antisymm ((h _ m).trans_eq e) (embed_bot_le _)
  rw [scan_iff]
  intro h x m
  rw [comp_apply,h _ ((generated a.regular.mono _).closed ⟨_,m,rfl⟩)]
  exact embed_bot_le _

end Shape

end Hstar.Observation.Completion.Generation.Layer
