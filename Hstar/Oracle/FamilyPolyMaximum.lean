module

public import Hstar.Oracle.FamilyPolyOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # A polymorphic free theorem exporting an ordinary program inequality -/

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

open Work.Signed

def maximum := (E ▹ I) ◆ U

variable (d : Restriction.Base b s)
include d

theorem maximum_at (m : Interprets o s) (x : A) :
    o.post maximum x = u x •ₐ o.const I := by
  rw [maximum,m.dot,m.post,m.ap,m.point,m.eval_at d.collection.base]

theorem maximum_id :
    Related s Ty.any poly (K ▹ maximum) (K ▹ (K ▹ I)) := by
  apply (related_iff d.collection.base d.collection.wires).mpr
  intro A _ o m x y _
  rw [m.const,m.const,poly_at d m]
  intro r c z i
  rw [m.point,maximum_at d m,(d.model m).apply i,m.point (K ▹ I),m.const,m.point,m.identity]
  exact ⟨rfl,i⟩

theorem maximum_typed : Typed s Ty.any poly (K ▹ maximum) := by
  apply (endo_iff d _).mpr
  intro A _ o m r _ x i
  rw [m.point,maximum_at d m,(d.model m).apply i,m.point,m.identity]
  exact i

theorem bound (m : Interprets o s) (i : Endo o x) : Below o x (o.const maximum) := by
  have h := d.model m
  apply h.lift; intro r
  rw [m.point,maximum_at d m,h.law]
  intro y j
  rw [m.point,m.identity]
  exact decrease d m i j

theorem native_le (f t : Term)
    (k : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      Below o (o.const f) (o.const t)) : Proves s (.le f t) := by
  apply (Native.interprets d.collection.base d.bridges
    (p := .le f t) (by simp [Native.Supported])).mpr
  change Proves s (claim (NativeLaw.le f t))
  apply by_models d.collection.base d.collection.wires
  intro A _ o m
  exact (m.le ..).mpr (k m)

theorem export_bound (i : Typed s Ty.any poly (K ▹ t)) : Proves s (.le t maximum) :=
  native_le d _ _ fun m => bound d m ((endo_iff d _).mp i m)

theorem maximum_iff (f : Term) : Proves s (.le f maximum) ↔
    ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ r x, Restriction.At o r x → Below o (o.ap (o.post f r) x) x := by
  constructor
  · intro j A _ o m r x i
    have k := (Native.interprets d.collection.base d.bridges
      (p := .le f maximum) (by simp [Native.Supported])).mp j
    have w := (d.model m).ap ((m.le ..).mp (m.proof (p := NativeLaw.le f maximum) k)) r
    rw [m.point,m.point,maximum_at d m,(d.model m).law] at w
    have z := w x i
    rwa [m.point,m.identity] at z
  intro h
  apply native_le d
  intro A _ o m
  apply (d.model m).lift
  intro r
  rw [m.point,m.point,maximum_at d m,(d.model m).law]
  intro x i
  rw [m.point,m.identity]
  exact h m r x i

end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
