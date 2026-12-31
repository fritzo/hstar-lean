module

public import Hstar.Oracle.SectionRestriction
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # A single program computing all dependent products over a given domain -/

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

/-- The column operator as a function of the family. -/
def field (o : Ops A) (k : A) :=
  product o (o.const S) (o.ap (o.post S
    (product o (o.const S) (o.post B (o.const U)))) (o.post K (o.post K k)))

def assemble (o : Ops A) (r p : A) :=
  let a := product o (o.const B)
    (product o (o.const .j) (product o (o.post B p) (field o (o.const BOT))))
  let c := product o (o.const L) (product o (o.post B (o.post U r)) (field o (o.const I)))
  product o (o.const U) (o.ap (o.post S a) c)

def fieldKey (a : Term) := S ◆ pointwise (S ◆ (B ▹ U)) (K ▹ (K ▹ a))

def assembleKey (r p : Term) :=
  let a := B ◆ Term.j ◆ (B ▹ p) ◆ fieldKey BOT
  let c := L ◆ (B ▹ (U ▹ r)) ◆ fieldKey I
  U ◆ pointwise a c

def Builds (o : Ops A) (r w : A) :=
  ∀ t, o.post U (o.ap w t) = o.ap w t ∧ ∀ f, At o (o.ap w t) f ↔ Canonical o r t f

variable (d : Base b s) (m : Interprets o s)
include d m

theorem field_at (t k : A) : field o k •ₐ t = column o t k := by
  have a := d.model m
  have h := d.collection.base
  rw [field,a.compose,m.subs h,m.konst h,a.compose,m.point,m.point]
  rfl

theorem assemble_at (r p t : A) : assemble o r p •ₐ t = u (check o r p t) := by
  have a := d.model m
  simp only [assemble,a.compose,m.subs d.collection.base,m.point,field_at d m]
  rfl

omit d in
theorem field_key (a : Term) : o.const (fieldKey a) = field o (o.const a) := by
  simp only [fieldKey,pointwise,m.comp,m.ap,m.point]
  rfl

omit d in
theorem assemble_key (r p : Term) :
    o.const (assembleKey r p) = assemble o (o.const r) (o.const p) := by
  simp only [assembleKey,assemble,pointwise,m.comp,m.ap,m.point,field_key m]

theorem builds (i : Collection.Name o (u r •ₐ lo) p) : Builds o r (assemble o r p) := by
  intro t
  have a := d.model m
  rw [assemble_at d m]
  exact ⟨a.idempotent _,fun _ => a.at_iff.trans (check_at d m i)⟩

theorem exists_builder (r : A) : ∃ w, Builds o r w := by
  obtain ⟨p,i⟩ := (d.collection.interpret m).principal (u r •ₐ lo)
  exact ⟨_,builds d m i⟩

theorem unique (i : Builds o r f) (j : Builds o r g) : f = g := by
  have a := d.model m
  apply a.ext; intro t
  exact (i t).1.symm.trans ((a.equal fun z => ((i t).2 z).trans ((j t).2 z).symm).trans (j t).1)

theorem intro_iff (i : Builds o r g) :
    At o (g •ₐ t) (u r •ₐ f) ↔ SectionAt o r t f :=
  ((i t).2 _).trans (canonical d m)

end Sections
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
