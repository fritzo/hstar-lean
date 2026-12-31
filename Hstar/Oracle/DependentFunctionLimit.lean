module

public import Hstar.Oracle.DependentTruth
import Hstar.Oracle.TestBand

/-! # Raw program equality fails typed function extensionality

The one-point family is enough. Identity and constant identity preserve it
and agree on its only input, provably. No sound extension proves their
unrestricted equality. Even a well-formed raw family can see the difference.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr
namespace UnitExample
local notation "K" => Term.k

def one := any.proof
def left := K ▹ I
def right := K ▹ (K ▹ I)
def call (f : Term) := pointwise (f ◆ second) first

variable (d : core b ⊆ s) (j : wiring ⊆ s)

theorem unit_iff (m : Interprets o s) (d : core b ⊆ s) (e x : A) :
    one.Fiber o e x ↔ x = o.const I := by
  rw [one,proof_at m d,and_iff_left (universal m d _)]

theorem call_left (m : Interprets o s) (e x : A) : o.ap (o.post left e) x = x := by
  rw [left,m.const,← m.post,m.identity]

theorem call_right (m : Interprets o s) (e x : A) :
    o.ap (o.post right e) x = o.const I := by
  rw [right,m.const,← m.post,m.const]

include d j

theorem functions : Section s any (one.pi one) left ∧ Section s any (one.pi one) right := by
  constructor
  · apply (section_iff d j).mpr
    intro A _ o m e _
    apply (pi_at m d ..).mpr
    intro x k
    rw [unit_iff m d,call_left m]
    exact (unit_iff m d ..).mp k
  apply (section_iff d j).mpr
  intro A _ o m e _
  apply (pi_at m d ..).mpr
  intro x _
  rw [unit_iff m d,call_right m]

theorem agree : EqIn s (any.extend one) (call left) (call right) := by
  apply (eqIn_iff d j).mpr
  intro A _ o m w h
  obtain ⟨e,x,_,i,rfl⟩ := (extend_iff m d ..).mp h
  rw [call,call,m.sub,m.sub,m.dot,m.dot,m.couple_first d,m.couple_second d,
    call_left m,call_right m]
  exact (unit_iff m d ..).mp i

theorem distinct (k : Certified s) : ¬ EqIn s any left right := by
  intro h
  have m := certified_interpretation k
  let z := embed (⊥ : Behavior)
  have e := (eqIn_iff d j).mp h m z (universal m d z)
  have i := call_left m z z
  rw [e,call_right m] at i
  exact Dependent.bot_ne_id i.symm

/-- Replacing the two functions in an unrestricted family changes its fiber. -/
theorem distinguish (k : Certified s) :
    Section s any ((equal (first ◆ second) (K ▹ I)).inst left) left ∧
      ¬ Section s any ((equal (first ◆ second) (K ▹ I)).inst right) left := by
  constructor
  · apply (section_iff d j).mpr
    intro A _ o m e _
    rw [inst_at m d,Fiber,equal_iff m d,m.dot,m.couple_second d,m.couple_first d,left,m.const,m.const]
  intro h
  apply distinct d j k
  apply (eqIn_iff d j).mpr
  intro A _ o m e i
  have l := (section_iff d j).mp h m e i
  rw [inst_at m d,Fiber,equal_iff m d,m.dot,m.couple_second d,m.couple_first d,m.const] at l
  rw [left,m.const,l]

end UnitExample
end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
