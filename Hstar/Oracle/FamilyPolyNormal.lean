module

public import Hstar.Oracle.FamilyPolyMaximum
import Hstar.Oracle.FamilyObserverPi
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Canonical forms of polymorphic endomorphisms -/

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

local notation "S" => Term.s

def normal := (S ▹ U) ◆ (L ▹ U)
def tighten := (S ▹ U) ◆ (S ▹ (Term.b ◆ maximum)) ◆ (L ▹ U)

def EqualOn (o : Ops A) (f g : A) := ∀ r, o.post U r = r →
  ∀ x, Restriction.At o r x → o.ap (o.ap f r) x = o.ap (o.ap g r) x

namespace Normal
variable (d : Restriction.Base b s) (m : Interprets o s) {f h r : A}
include d m

theorem acts (f r : A) :
    o.post normal f •ₐ r = u r •ₐ (f •ₐ u r) := by
  have k := d.collection.base
  have a := d.model m
  rw [normal,m.dot,m.post (S ▹ U),m.ap S,m.point,m.subs k,m.point,m.post (L ▹ U),
    m.ap L,m.point,pre m k,a.compose,m.point]

theorem tight (f r : A) : o.post tighten f •ₐ r =
    u r •ₐ ((u r •ₐ o.const I) ∘ₐ (f •ₐ u r)) := by
  have k := d.collection.base
  have a := d.model m
  rw [tighten,m.dot,m.dot,m.post (S ▹ U),m.ap S,m.point,m.subs k,
    m.post (S ▹ (_ ◆ _)),m.ap S,m.point S,m.subs k,m.point U,
    m.post (L ▹ U),m.ap L,m.point L,pre m k,a.compose,m.point U,
    m.point (_ ◆ maximum),m.dot,maximum_at d m]
  rfl

theorem value (c : u r = r) (k : Restriction.At o r x) (f : A) :
    o.post normal f •ₐ r •ₐ x = f •ₐ r •ₐ x := by
  rw [acts d m,(d.model m).apply k,c]

theorem idempotent (f : A) : o.post normal (o.post normal f) = o.post normal f := by
  have a := d.model m
  apply a.ext; intro r
  rw [acts d m,acts d m,acts d m,a.idempotent,a.stable]

theorem canonical (k : Endo o f) : Endo o (o.post normal f) := by
  intro r l x i
  rw [value d m l i]
  exact k _ l _ i

theorem exact : o.post normal f = o.post normal h ↔ EqualOn o f h := by
  constructor
  · intro e r c x i
    rw [← value d m c i f,← value d m c i h,e]
  intro e
  have a := d.model m
  apply a.ext; intro r
  rw [acts d m,acts d m,same a]
  exact fun x i => e (u r) (a.idempotent _) x (a.at_iff.mpr i)

theorem agree (k : Endo o f) : o.post tighten f = o.post normal f := by
  have a := d.model m
  apply a.ext; intro r
  rw [tight d m,acts d m,same a]
  intro x i
  have l := k (u r) (a.idempotent _) _ (a.at_iff.mpr i)
  rw [a.compose,a.apply (a.at_iff.mp l),m.point,m.identity]

theorem increasing (f : A) : Below o f (o.post normal f) := by
  have a := d.model m
  apply a.lift; intro r
  rw [acts d m]
  exact a.trans (a.argument _ (a.up _)) (a.rise ..)

theorem identity_at (k : Restriction.At o r x) :
    u r •ₐ o.const I •ₐ x = x := by
  rw [(d.model m).apply k,m.point,m.identity]

theorem characterize : Endo o f ∧ o.post normal f = f ↔
    Below o f (o.const maximum) ∧ Below o (o.post tighten f) f := by
  have a := d.model m
  have j := d.collection.interpret m
  constructor
  · rintro ⟨i,l⟩
    exact ⟨bound d m i,by rw [agree d m i,l]; exact a.idem _⟩
  rintro ⟨i,l⟩
  have k : Endo o f := by
    intro r c x b
    have t := a.ap (a.ap i r) x
    rw [m.point,maximum_at d m,identity_at d m b] at t
    have z := a.argument (u r •ₐ o.const BOT) t
    rw [a.apply b,j.obs.bot_app] at z
    have w := a.ap (a.ap l r) x
    rw [tight d m,a.apply b,a.compose,c] at w
    have v := Restriction.Four.active j (Restriction.Four.recover m d.equations) (a.bottom_eq z)
    rw [c] at v
    have e := a.ap (a.rise r (o.const I)) (f •ₐ r •ₐ x)
    rw [c,m.point,m.identity] at e
    rwa [a.antisymm w e] at v
  rw [agree d m k] at l
  exact ⟨k,a.antisymm l (increasing d m _)⟩

end Normal
end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
