module

public import Hstar.Oracle.RestrictionTransfer
import Hstar.Oracle.FamilyObserver
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction

/-! # Internal formation of bounded pre-fixed point domains -/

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
local notation "L" => (Term.c ▹ Term.b)

/-- The guarded inverse-image operator before closing under restriction. -/
def cap (o : Ops A) (p h : A) := product o (o.post .j p) (o.post L h)

def capTerm (p h : Term) := (Term.j ▹ p) ◆ (L ▹ h)

namespace Base
variable (d : Base b s) (m : Interprets o s)
include d m

theorem cap_at (p h g x : A) : cap o p h •ₐ g •ₐ x = p •ₐ x ⊔ₐ g •ₐ (h •ₐ x) := by
  have a := d.model m
  rw [cap,a.compose,Family.Observer.pre m d.collection.base]
  exact (a.distribute ..).trans (congrArg (Indexed.combine o _) (a.compose ..))

theorem has_cap : At o (cap o p h) x ↔ p •ₐ x = lo ∧ Below o (h •ₐ x) x := by
  have a := d.model m
  have j := d.collection.interpret m
  constructor
  · intro i
    have l := i lo
    have r := i idA
    rw [d.cap_at m,j.obs.bot_app,j.obs.bot_app,j.obs.join_bot] at l
    rw [d.cap_at m,m.point,m.identity,m.point,m.identity] at r
    exact ⟨a.bottom_eq l,a.trans (a.right ..) r⟩
  rintro ⟨i,k⟩ g
  rw [d.cap_at m,i,j.obs.bot_join]
  exact a.argument _ k

omit d in
theorem cap_term (p h : Term) : o.const (capTerm p h) = cap o (o.const p) (o.const h) := by
  rw [capTerm,m.comp,m.ap,m.ap L,m.point,m.point]; rfl

theorem exists_cap (v h : A) : ∃ r, u r = r ∧
    ∀ x, At o r x ↔ Below o x v ∧ Below o (h •ₐ x) x := by
  have a := d.model m
  obtain ⟨p,k⟩ := (d.collection.interpret m).principal v
  refine ⟨u (cap o p h),a.idempotent _,fun x => ?_⟩
  rw [a.at_iff,d.has_cap m,(k x).1]

end Base
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
