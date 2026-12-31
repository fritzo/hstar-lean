module

public import Hstar.Oracle.RestrictionTransfer
import Hstar.Oracle.DetectorElimination
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.RestrictionOperations

/-! # Conservative native program rules from the four restriction equations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local notation "lo" => o.const BOT
local notation "hi" => o.const Term.top
variable {p : A}
open Work.Signed
local notation "S" => Term.s
local notation "B" => Term.b
local notation "J" => Term.j

def shortcuts : Bundle := [
  ground ⟨[],.eq (U ▹ BOT) I⟩,
  one fun f => ⟨[],.eq (U ▹ (U ▹ f)) (U ▹ f)⟩,
  one fun f => ⟨[],.eq (U ▹ (K ▹ f)) (J ▹ (D ◆ f))⟩,
  two fun f g => ⟨[.le f (U ▹ g)],.le (U ▹ f) (U ▹ g)⟩,
  two fun f g => ⟨[],.eq (U ▹ ((U ▹ f) ◆ (U ▹ g))) (U ▹ (f.join g))⟩,
  two fun f g => ⟨[],.le ((B ▹ g) ◆ (U ▹ f)) ((U ▹ f) ◆ (B ▹ g))⟩,
  two fun f g => ⟨[],.eq ((U ▹ f) ◆ (S ▹ g)) ((S ▹ ((U ▹ f) ▹ g)) ◆ (U ▹ f))⟩,
  two fun f x => ⟨[.le ((E ▹ x) ◆ f) (E ▹ x)],.eq ((E ▹ x) ◆ (U ▹ f)) (E ▹ x)⟩]

theorem Base.eliminate (k : Base b s) : Conservative s shortcuts := by
  apply k.compile
  · intro c i σ
    simp only [shortcuts,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ground,one,two,Native.Fragment,Native.Supported]
  intro A _ o a e d c i σ
  have m := a.read
  simp only [shortcuts,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,ground,one,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq,false_implies,implies_true,
      Detector.eq,m.le,m.invoke U,m.invoke K,m.invoke J,m.invoke E,m.invoke S,m.invoke B,
      m.join,m.comp]
  · exact fun _ => d.at_bot a
  · exact fun _ => d.idempotent _
  · exact fun _ => d.const a _
  · exact d.order.mpr
  · exact fun _ => d.intersection ..
  · exact fun _ => d.push ..
  · rw [m.ap,m.invoke U]
    exact fun _ => d.substitution a e ..
  exact fun h => d.reflects a ((d.at_criterion a).mpr h)

theorem conservative (b : Bool) : Conservative (theory b) shortcuts := (supports b).eliminate

theorem shortcuts_ok : Certified shortcuts := (conservative false).certified (sound _)

end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
