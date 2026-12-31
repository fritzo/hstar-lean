module

public import Hstar.Oracle.FamilyLowering
public import Hstar.Oracle.FamilyObserver
public import Hstar.Oracle.FamilyProduct
import Hstar.Oracle.ProgramInduction

/-! # Compiling a dependent product test by restricting both observations -/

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

open Presentation

def body (t : Term) :=
  let x := pointwise (first ◆ first ◆ second) first
  let y := pointwise (second ◆ first ◆ second) first
  Finite.unc ▹ (t ◆ push (push x y) (push first (second ◆ second)))

def compare (r t : Term) := pointwise (U ◆ r ◆ second) (body t)

theorem same (h : Restriction.Model o) (r f g : A) :
    u r •ₐ f = u r •ₐ g ↔ ∀ x, Restriction.At o r x → f •ₐ x = g •ₐ x := by
  constructor
  · intro i x k
    have l := congrArg (fun z => o.ap z x) i
    rwa [h.apply k,h.apply k] at l
  intro k
  apply h.antisymm
  · apply (h.law ..).mpr
    intro x i
    rw [h.apply i,k x i]
    exact h.idem _
  apply (h.law ..).mpr
  intro x i
  rw [h.apply i,k x i]
  exact h.idem _

variable (d : Restriction.Base b s)
include d

theorem body_at (m : Interprets o s) (e f h x : A) :
    o.post (body t) (row o e f h) •ₐ x =
    o.post t (row o (couple o x e) (f •ₐ x) (h •ₐ x)) := by
  have k := d.collection.base
  simp only [body,row,m.beta k,m.dot,m.sub,m.push_at,m.couple_first k,m.couple_second k]

theorem pi_test (k : Tests s c t v) (r : Term) :
    Tests s (pi (el r) c) (compare r t) (compare r v) := by
  intro A _ o m e f h
  have i := d.collection.base
  have e' : o.post second (row o e f h) = e := m.couple_second i ..
  simp only [pi_at m i,el_iff d m,compare,m.sub,m.dot,e',same (d.model m),body_at d m,
    k m _ _ _,and_imp]
  exact ⟨fun l x => l x x rfl,by rintro l x _ rfl; exact l x⟩

end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
