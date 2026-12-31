module

public import Hstar.Oracle.FamilyContext
public import Hstar.Oracle.RestrictionTransfer
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.RestrictionOperations

/-! # Observer codes as an internal family of discrete types -/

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


open Delta (code red)
open Audit (open_base shared compose act)

/-- Precomposition acts on arbitrary elements, even in the syntactic model. -/
theorem pre (m : Interprets o s) (d : core b ⊆ s) (x y : A) :
    o.post L x •ₐ y = y ∘ₐ x := by
  obtain ⟨p,i,j⟩ := m.pair y x
  have e : code (pointwise (L ◆ second) first) = code (pointwise (Term.b ◆ first) second) := by
    apply red.beta
    apply open_base.ext
    intro z
    simp only [shared,compose,act,Algebra.c_apply]
  have h := m.convert d e p
  rwa [m.sub,m.dot,m.sub,m.dot,i,j] at h

def preType (r : Term) : Term := L ▹ r
def universeKey := preType U

def test (r : Term) (right : Bool) :=
  let x := first ◆ first
  let y := second ◆ first
  let e := E ◆ x
  let a := pointwise (Term.b ◆ e) (r ◆ second)
  let h := pointwise (Term.j ◆ a) e
  if right then push y e else push x h

def el (r : Term) := Ty.equal (test r false) (test r true)
def codes := el (K ▹ universeKey)

variable (d : Restriction.Base b s)
include d

theorem pre_iff (m : Interprets o s) (r x : A) :
    Restriction.At o (o.post L r) x ↔ Below o (r •ₐ x) x := by
  have h := d.model m
  simp only [Restriction.At,pre m d.collection.base,h.compose]
  constructor
  · intro i
    have j := i (o.const I)
    rwa [m.point,m.identity,m.point,m.identity] at j
  exact fun k g => h.argument _ k

theorem el_iff (m : Interprets o s) (r : Term) (e x y : A) :
    At o (el r) e x y ↔ x = y ∧ Restriction.At o (o.post r e) x := by
  have k := d.collection.base
  have h := d.model m
  have i := d.collection.interpret m
  rw [h.at_criterion i]
  simp only [el,At,Ty.Fiber,Ty.equal_iff m k,test,Bool.false_eq_true,ite_false,ite_true,
    m.push_at,m.dot,m.couple_first k,m.couple_second k,m.sub,Ty.same_pair m k]
  rfl

theorem has_codes (m : Interprets o s) (e x y : A) :
    At o codes e x y ↔ x = y ∧ u x = x := by
  have h := d.model m
  rw [codes,el_iff d m,m.const,universeKey,preType,m.ap,m.point,pre_iff d m,m.point]
  exact and_congr_right fun _ => ⟨fun i => h.antisymm i (h.up _),
    fun i => by rw [i]; exact h.idem _⟩

theorem well (l : Context s g)
    (k : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ x y, Rel o g x y → o.post r x = o.post r y) : Well s g (el r) := by
  intro A _ o m
  refine ⟨l m,?_,?_⟩
  · intro e _
    constructor
    · intro x y i
      obtain ⟨rfl,j⟩ := (el_iff d m ..).mp i
      exact (el_iff d m ..).mpr ⟨rfl,j⟩
    intro x y z i j
    obtain ⟨rfl,p⟩ := (el_iff d m ..).mp i
    exact (el_iff d m ..).mpr ⟨((el_iff d m ..).mp j).1,p⟩
  intro e f x y i j
  rw [el_iff d m,← k m e f i]
  exact (el_iff d m ..).mp j

theorem universe_well (l : Context s g) : Well s g codes :=
  well d l fun m _ _ _ => (m.const ..).trans (m.const ..).symm

theorem decode (l : Context s g) (k : Typed s g codes r) : Well s g (el r) := by
  apply well d l
  intro A _ o m x y i
  exact ((has_codes d m ..).mp
    ((related_iff d.collection.base d.collection.wires).mp k m x y i)).1

end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
