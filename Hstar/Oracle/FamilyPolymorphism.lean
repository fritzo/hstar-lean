module

public import Hstar.Oracle.FamilyObserver
public import Hstar.Oracle.FamilyProduct
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramInduction

/-! # A universe containing its own code and a polymorphic identity -/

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


variable (d : Restriction.Base b s)
include d

theorem idempotent (m : Interprets o s) (x : A) :
    o.const universeKey •ₐ x = x ∘ₐ o.const U := by
  rw [universeKey,preType,m.ap,m.point,pre m d.collection.base]

theorem small (m : Interprets o s) : u (o.const universeKey) = o.const universeKey := by
  have h := d.model m
  apply h.ext; intro f
  apply h.antisymm _ (h.ap (h.up _) _)
  apply h.lift; intro y
  rw [idempotent d m,h.compose,m.point]
  have i : Restriction.At o (o.const universeKey) (u y) := by
    rw [universeKey,preType,m.ap,m.point,pre_iff d m,m.point,h.idempotent]
    exact h.idem _
  have e := h.argument (u (o.const universeKey) •ₐ f) (h.up y)
  rw [h.apply i] at e
  exact e

theorem itself (g : Ty) : Typed s g codes (K ▹ universeKey) := by
  apply (related_iff d.collection.base d.collection.wires).mpr
  intro A _ o m x y _
  rw [has_codes d m,m.const,m.const]
  exact ⟨rfl,small d m⟩

theorem classify (g : Ty) (t : Term) : Typed s g codes (K ▹ (U ▹ t)) := by
  apply (related_iff d.collection.base d.collection.wires).mpr
  intro A _ o m x y _
  rw [has_codes d m,m.const,m.const,m.ap,m.point]
  exact ⟨rfl,(d.model m).idempotent _⟩

/-- Closed type of a function returning an element of every observer type. -/
def choice := pi codes (el first)

def poly := pi codes (pi (el first) (el (first ◆ second)))

theorem poly_well (l : Context s g) : Well s g poly := by
  have k := d.collection.base
  have w : Well s g codes := universe_well d l
  have p : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → ∀ x y,
      Rel o (extend g codes) x y → o.post first x = o.post first y := by
    intro A _ o m x y i
    exact ((has_codes d m ..).mp ((extend_iff m k ..).mp i).2).1
  have e : Well s (extend g codes) (el first) := well d (Well.context k w) p
  apply Well.pi k w
  apply Well.pi k e
  apply well d (Well.context k e)
  intro A _ o m x y i
  rw [m.dot,m.dot]
  exact p m _ _ ((extend_iff m k ..).mp i).1

theorem poly_id (g : Ty) : Typed s g poly (K ▹ (K ▹ I)) := by
  have k := d.collection.base
  apply (related_iff k d.collection.wires).mpr
  intro A _ o m e f _
  rw [poly,m.const,m.const,pi_at m k]
  intro x y i
  obtain ⟨rfl,_⟩ := (has_codes d m ..).mp i
  rw [m.point,m.const,pi_at m k]
  intro l r j
  rw [m.point,m.identity,m.point,m.identity,el_iff d m,m.dot,m.couple_second k]
  exact (el_iff d m ..).mp j

theorem no_choice (cert : Certified s) (t : Term) : ¬ Typed s Ty.any choice t := by
  intro i
  have k := d.collection.base
  have m := certified_interpretation cert
  have h := d.model m
  have a := d.collection.interpret m
  have empty : concrete.post U (concrete.const TOP) = concrete.const TOP :=
    h.antisymm (a.greatest _) (h.up _)
  let e := concrete.const I
  have j := (related_iff k d.collection.wires).mp i m e e (Ty.universal m k _)
  rw [choice,pi_at m k] at j
  have l := (el_iff d m ..).mp (j _ _ ((has_codes d m ..).mpr ⟨rfl,empty⟩))
  rw [m.couple_first k] at l
  have p := l.2 (concrete.const BOT)
  rw [a.obs.top_app,a.obs.top_app,a.obs.bot_app] at p
  exact a.distinct (h.bottom_eq p).symm

end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
