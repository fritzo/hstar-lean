module

public import Hstar.Oracle.CompactSelection
public import Hstar.Oracle.RefinementTransfer

/-! # Replacing an existing foundation premise by one membership judgment

Signed proofs and conservative additions survive the change in either
direction. This is a restatement of an existence assumption. The type
grammar alone does not supply comprehension or a universe.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
namespace Ty

def assertion (p : Form 0) := (sentence p).judge .identity

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem recover (p : Form 0) : Proves (s ++ [assume (assertion p)]) (Key.query p) := by
  have i : s ⊆ s ++ [assume (assertion p)] := fun _ k => List.mem_append_left _ k
  have a := List.Subset.trans d i
  exact (Key.derive_iff a p).mpr ((transfer a (List.Subset.trans j i) p .identity).mp
    (.fire (List.mem_append_right _ (.head _)) (fun _ => .k) (fun _ h => nomatch h)))

theorem restate (p : Form 0) : Proves (s ++ [assume (Key.query p)]) (assertion p) := by
  have i : s ⊆ s ++ [assume (Key.query p)] := fun _ k => List.mem_append_left _ k
  have a := List.Subset.trans d i
  exact (transfer a (List.Subset.trans j i) p .identity).mpr ((Key.derive_iff a p).mp
    (.fire (List.mem_append_right _ (.head _)) (fun _ => .k) (fun _ h => nomatch h)))

theorem same (p : Form 0) (a : Claim) :
    Proves (s ++ [assume (assertion p)]) a ↔ Proves (s ++ [assume (Key.query p)]) a :=
  ⟨Signed.exchange (restate d j p),Signed.exchange (recover d j p)⟩

theorem shortcuts (p : Form 0) (w : Bundle) :
    Conservative (s ++ [assume (assertion p)]) w ↔
      Conservative (s ++ [assume (Key.query p)]) w :=
  ⟨fun h => Signed.replace h (restate d j p),fun h => Signed.replace h (recover d j p)⟩

end Ty

namespace Indexed.Selection
open Hstar.Membership Hstar.Membership.Classes

def typed (b : Bool) := Presents.background b ++ [assume (Ty.assertion withStages)]

private theorem base (b : Bool) : core b ⊆ Presents.background b := by
  intro c h
  simp only [Presents.background,List.mem_append]
  tauto

private theorem wires (b : Bool) : wiring ⊆ Presents.background b := by
  intro c h
  simp only [Presents.background,List.mem_append]
  tauto

theorem typed_sound (b : Bool) : Certified (typed b) := by
  have k := staged.sound b
  have h : Presents.background b ⊆ Presents.full b withStages :=
    fun _ i => List.mem_append_left _ i
  exact (k.sub h).append (certified_cons (fun _ _ => (Ty.restate (base b) (wires b) _).sound k)
    Work.nil)

theorem typed_zfc (b : Bool) (r : Sentence) :
    let goal := Proves (typed b) (Ty.assertion (conclusion r))
    (ZFC.Derivation r → goal) ∧ (goal → holds (belongs Domain.mem.{0}) r) := by
  have h : Presents.background b ⊆ typed b := fun _ i => List.mem_append_left _ i
  have e : Proves (typed b) (Ty.assertion (conclusion r)) ↔
      Proves (Presents.full b withStages) (claim (conclusion r)) :=
    (Ty.transfer (List.Subset.trans (base b) h) (List.Subset.trans (wires b) h) _ _).trans
      (Ty.same (base b) (wires b) withStages _)
  exact ⟨fun i => e.mpr ((staged.full_zfc b r).1 i),
    fun i => (staged.full_zfc b r).2 (e.mp i)⟩

theorem typed_conservative (b : Bool) :
    Conservative (typed b) (Detector.shortcuts ++ Support.signs) :=
  (Ty.shortcuts (base b) (wires b) withStages _).mpr (staged.conservative b)

end Indexed.Selection
end Hstar.Observation.Completion.Reflection.FirstOrder
