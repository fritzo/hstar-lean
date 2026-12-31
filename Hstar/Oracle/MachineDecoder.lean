module

public import Hstar.Oracle.MachineRead
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.DetectorElimination
public import Hstar.Oracle.ObserverCompiler

/-! # Three unconditional equations for reading back action programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open TraceTest (machine)
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool} {d e r f g x y : A}
local infixr:60 " ○ " => product o
local infixl:70 " ▹ " => Term.app
local notation "C" => Term.c
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)

open Work.Signed
local notation "I" => Term.identity

theorem retract (m : Interprets o s) (a : core b ⊆ s) (h : Observed o) :
    o.const peek ○ o.const machine = o.const I := by
  apply h.ext
  intro t
  rw [h.compose,m.point,m.point,m.point,m.identity]
  apply h.ext
  intro u
  apply h.ext
  intro z
  rw [peek_at m a h,edge m a h,m.point,m.identity]

def readback : Bundle := [
  ground ⟨[],.eq (peek ◆ machine) I⟩,
  two fun d r => ⟨[],.eq (peek ▹ ((machine ▹ d) ◆ (L ▹ r))) ((B ▹ r) ◆ d)⟩,
  two fun e r => ⟨[],.eq (peek ▹ ((L ▹ r) ◆ (machine ▹ e))) ((L ▹ r) ◆ e)⟩]

theorem erase_readback (u : Detector.Supports b s) : Conservative s readback := by
  apply Detector.compile u
  · intro c k σ
    simp only [readback,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;> simp [ground,two,Native.Fragment,Native.Supported]
  intro A _ o m h _ c k σ
  simp only [readback,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,ground,two,List.forall_iff_forall_mem,List.not_mem_nil,
      false_implies,implies_true,Detector.eq,m.comp,m.invoke L,m.invoke B,m.invoke machine,
      m.invoke peek] <;> intro _
  · exact retract m u.core h
  · exact recover_left m u.core h ..
  exact recover_right m u.core h ..

theorem decoder_valid : Certified readback :=
  (erase_readback (Detector.supports false)).certified (Detector.sound _)

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
