module

public import Hstar.Oracle.SectionProgram
import Hstar.Oracle.FamilyObserver
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.SectionOrder

/-! # Exact criterion for constructing products along a program family -/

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
local notation "S" => Term.s
local notation "L" => (Term.c ▹ Term.b)
namespace Sections
local notation "B" => Term.b

/-- The dual parameter is shared by the entire family. -/
def along (o : Ops A) (h p : A) :=
  let a := product o (o.const B)
    (product o (o.const .j) (product o (o.post B p) (field o (o.const BOT))))
  let c := product o (o.post B (o.const L))
    (product o (o.post L (field o (o.const I)))
      (product o (o.const B) (product o (o.const U) h)))
  product o (o.post B (o.const U)) (product o (o.post S a) c)

def Uniform (o : Ops A) (h : A) := ∃ k, ∀ x, Builds o (o.ap h x) (o.ap k x)

def ConstantGuard (o : Ops A) (h : A) :=
  ∀ x, o.ap (o.post U (o.ap h x)) (o.const BOT) =
    o.ap (o.post U (o.ap h (o.const BOT))) (o.const BOT)

variable (d : Base b s) (m : Interprets o s)
include d m

theorem along_at (h p x : A) :
    along o h p •ₐ x = assemble o (h •ₐ x) p := by
  have a := d.model m
  simp only [along,a.compose,m.point,Family.Observer.pre m d.collection.base]
  rfl

theorem uniform_iff : Uniform o h ↔ ConstantGuard o h := by
  constructor
  · rintro ⟨k,v⟩ x
    exact ((order d m (v lo) (v x)).mp
      ((d.model m).argument k ((d.model m).bottom x))).2.symm
  intro i
  obtain ⟨p,j⟩ := (d.collection.interpret m).principal (u (h •ₐ lo) •ₐ lo)
  refine ⟨along o h p,fun x => ?_⟩
  rw [along_at d m]
  exact builds d m (by rw [i x]; exact j)

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
