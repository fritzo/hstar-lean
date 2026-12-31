module

public import Hstar.Oracle.FamilyBridge
public import Hstar.Oracle.FamilyObserverPi
import Hstar.Oracle.FamilyPolymorphism

/-! # A type grammar with dependent inputs and no external generation assumptions -/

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

inductive TypeExpr where
  | el (code : Term)
  | pi (code : Term) (fiber : TypeExpr)
  | sigma (base fiber : TypeExpr)
  | id (a : TypeExpr) (f h : Term)
  | reindex (a : TypeExpr) (v : Term)

namespace TypeExpr

def denote : TypeExpr → Ty
  | .el r => Observer.el r
  | .pi r c => Family.pi (Observer.el r) c.denote
  | .sigma a c => Family.sigma a.denote c.denote
  | .id a f h => prop (Family.eq a.denote f h)
  | .reindex a v => Family.reindex a.denote v

def side (right : Bool) : TypeExpr → Term
  | .el r => Observer.test r right
  | .pi r a => Observer.compare r (side right a)
  | .sigma a c => sum (side right a) (side right c)
  | .id a f h => side right a ◆ push (push f h) I ◆ second
  | .reindex a v => side right a ◆ push first (v ◆ second)

def equation (a : TypeExpr) (f h : Term) :=
  Claim.eq (run canonical f h (side false a)) (run canonical f h (side true a))

def bridge (x : TypeExpr) := Work.both (goal Ty.any x.denote) x.equation

variable (d : Restriction.Base b s)
include d

theorem correct (x : TypeExpr) : Tests s x.denote (side false x) (side true x) := by
  have k := d.collection.base
  induction x with
  | el r => exact Presentation.test k _ _
  | pi r _ i => exact pi_test d i r
  | sigma _ _ i j => exact Tests.sigma k i j
  | id _ f h i => exact Tests.identity k i f h
  | reindex _ v i => exact Tests.reindex k i v

theorem native (x : TypeExpr) (f h : Term) :
    Related s Ty.any x.denote f h ↔ Proves s (x.equation f h) :=
  Presentation.lower d.collection.base d.collection.wires (contexts d.collection.base) (correct d x) f h

theorem conservative (x : TypeExpr) : Signed.Conservative s x.bridge := by
  apply link
  exact fun _ i => native (d.extend i) x

def identity := pi (K ▹ universeKey) (.pi first (.el (first ◆ second)))

theorem replay : Proves s (identity.equation (K ▹ (K ▹ I)) (K ▹ (K ▹ I))) :=
  (native d identity ..).mp (poly_id d _)

end TypeExpr
end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
