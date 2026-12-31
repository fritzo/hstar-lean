module

public import Hstar.Oracle.FamilyPolyCode
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.FamilyLowering

/-! # Reducing typed equality to equality of canonical representatives -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
namespace Observer
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "L" => (Term.c ▹ Term.b)
local notation "E" => (Term.c ▹ Term.identity)
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
variable {r t v w : Term} {g a c : Ty} {x y z : A}


namespace Normal

theorem unique (d : Restriction.Base b s) (m : Interprets o s)
    {r f : A} (h : Describes o r) (i : Endo o f) :
    ∃! g, Restriction.At o r g ∧ EqualOn o g f := by
  have k := Normal.exact d m (f := o.post normal f) (h := f)
  refine ⟨o.post normal f,⟨(h.2 _).mpr ⟨canonical d m i,idempotent d m _⟩,
    k.mp (idempotent d m _)⟩,?_⟩
  rintro g ⟨a,p⟩
  exact ((h.2 _).mp a).2.symm.trans ((Normal.exact d m).mpr p)

theorem lower (d : Restriction.Base b s) (k : Typed s Ty.any poly (K ▹ t)) :
    Related s Ty.any poly (K ▹ t) (K ▹ v) ↔ Proves s (.eq (normal ▹ t) (normal ▹ v)) := by
  have a := d.collection.base
  have j := d.collection.wires
  rw [related_iff a j,Presentation.pointwise_iff a j]
  constructor
  · intro l A _ o m x
    have p := l m (o.const I) (o.const I) (Ty.universal m a _)
    rw [m.const,m.const,poly_at d m] at p
    have e := (Normal.exact d m (f := o.const t) (h := o.const v)).mpr
      (fun r c y i => (p r c y i).1)
    rw [m.post,m.post,m.ap,m.ap,m.point normal,m.point normal,e]
  intro l A _ o m x y _
  rw [m.const,m.const,poly_at d m]
  have e : o.post normal (o.const t) = o.post normal (o.const v) := by
    apply (d.model m).ext
    intro z
    have i := l m z
    rwa [m.post,m.post,m.ap,m.ap,m.point normal,m.point normal] at i
  exact fun r c z i => ⟨(Normal.exact d m).mp e r c z i,(endo_iff d t).mp k m r c z i⟩

theorem identity_replay (d : Restriction.Base b s) :
    Proves s (.eq (normal ▹ maximum) (normal ▹ (K ▹ I))) :=
  (lower d (maximum_typed d)).mp (maximum_id d)

end Normal
end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
