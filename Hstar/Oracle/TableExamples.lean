module

public import Hstar.Oracle.TableLaws

/-! # Twelve separating examples on three Boolean coordinates
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
open Law

abbrev Cube := Bool × Bool × Bool

def Example (missing : List Law) :=
  ∃ p : Cube → Cube, Monotone p ∧ ∀ l, Holds p l ↔ l ∉ missing

namespace Example

theorem slowReduce : Example [extensive,idem,joinCompatible,meetCompatible,preservesJoin] := by
  refine ⟨fun (x,y,z) => (x && y && z,x && y && z,y && z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem intersection : Example [extensive,joinCompatible,preservesJoin] := by
  refine ⟨fun (x,y,z) => (x && y,x && y,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem choose : Example [extensive,joinCompatible,preservesJoin,preservesMeet] := by
  refine ⟨fun (x,y,z) => (x && z,y && z,(x || y) && z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem zero : Example [extensive,total] := by
  refine ⟨fun (_,_,_) => (false,false,false),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall,forall_const] <;> decide +kernel

theorem implication : Example [reductive,meetCompatible,preservesMeet] := by
  refine ⟨fun (x,y,z) => (x,x || y,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem one : Example [reductive,strict] := by
  refine ⟨fun (_,_,_) => (true,true,true),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall,forall_const] <;> decide +kernel

theorem joint : Example [reductive,meetCompatible,preservesJoin,preservesMeet] := by
  refine ⟨fun (x,y,z) => (x,y,(x && y) || z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem slowGrow : Example [reductive,idem,joinCompatible,meetCompatible,preservesMeet] := by
  refine ⟨fun (x,y,z) => (x,y || z,x || z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem firstMeet : Example [extensive,reductive,preservesJoin] := by
  refine ⟨fun (_,y,z) => (y && z,y,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem copy : Example [extensive,reductive] := by
  refine ⟨fun (_,y,z) => (y,y,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem firstJoin : Example [extensive,reductive,preservesMeet] := by
  refine ⟨fun (_,y,z) => (y || z,y,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

theorem swap : Example [extensive,reductive,idem,joinCompatible,meetCompatible] := by
  refine ⟨fun (x,y,z) => (y,x,z),?_,?_⟩
  · unfold Monotone
    simp only [Prod.forall]
    decide +kernel
  intro l
  cases l <;> simp only [Holds,Prod.forall] <;> decide +kernel

end Example

end Hstar.Observation.Completion.TableLaws
