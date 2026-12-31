module

public import Hstar.Oracle.FamilyCodes
import Hstar.Oracle.ObserverCompiler

/-! # A compositional fragment compiling to one native equation

The grammar tracks which side of the generation / comparison divide
a subexpression inhabits. It makes no assumption that an arbitrary
relation is a well-formed type.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}

inductive Scheme where
  | equal (t u : Term)
  | pi (p : Inputs) (body : Scheme)
  | sigma (base body : Scheme)
  | identity (a : Scheme) (f h : Term)
  | reindex (a : Scheme) (v : Term)

namespace Scheme

def denote : Scheme → Ty
  | .equal t u => Ty.equal t u
  | .pi p c => Family.pi p.fiber c.denote
  | .sigma a c => Family.sigma a.denote c.denote
  | .identity a f h => prop (Family.eq a.denote f h)
  | .reindex a v => Family.reindex a.denote v

def side (r : Bool) : Scheme → Term
  | .equal t u => if r then u else t
  | .pi p c => function p (side r c)
  | .sigma a c => sum (side r a) (side r c)
  | .identity a f h => side r a ◆ push (push f h) I ◆ second
  | .reindex a v => side r a ◆ push first (v ◆ second)

def Ready (s : Bundle) : Scheme → Prop
  | .equal .. => True
  | .pi p c => Gated s p.gate ∧ Ready s c
  | .sigma a c => Ready s a ∧ Ready s c
  | .identity a .. | .reindex a .. => Ready s a

variable {x : Scheme}

theorem Ready.lift {w : Bundle} (i : s ⊆ w) (k : Ready s x) : Ready w x := by
  induction x with
  | equal => trivial
  | pi p c h => exact ⟨fun m => k.1 (m.shrink i),h k.2⟩
  | sigma a c h l => exact ⟨h k.1,l k.2⟩
  | identity _ _ _ h | reindex _ _ h => exact h k

variable (d : core b ⊆ s) (e : fact extensional ∈ s)
include d e

theorem correct (r : Ready s x) : Tests s x.denote (side false x) (side true x) := by
  induction x with
  | equal t u => exact test d t u
  | pi p c h => exact Tests.pi d e (generates d p r.1) (h r.2)
  | sigma a c h l => exact Tests.sigma d (h r.1) (l r.2)
  | identity a f h i => exact Tests.identity d (i r) f h
  | reindex a v h => exact Tests.reindex d (h r) v

theorem native (j : wiring ⊆ s) (r : Ready s x) (p : Inputs) (k : Gated s p.gate)
    (f h : Term) : Related s p.context x.denote f h ↔
      Proves s (.eq (run p f h (side false x)) (run p f h (side true x))) :=
  lower d j (names d p k) (correct d e r) f h

end Scheme
end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
