module

public import Hstar.Oracle.FeedbackSimulation

/-! # Replacing exchange clauses by finite derivations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

variable {a : Alphabet} {l m : Log} {r s t : Feedback.Rules}

/-- Every single exchange can be implemented in every reachable state.
The implementation may itself trigger further exchanges. -/
structure Implements (a : Alphabet) (r s : Feedback.Rules) : Prop where
  read : ∀ {l b}, Reach a s l → r.inward b → l.Same a b.left b.right →
    ∃ m, Reach a s m ∧ m.Entails a b.source b.result
  write : ∀ {l b}, Reach a s l → r.outward b → l.Entails a b.source b.result →
    ∃ m, Reach a s m ∧ m.Same a b.left b.right

def EqualAt (a : Alphabet) (r : Feedback.Rules) (x y : Term) :=
  ∃ l, Reach a r l ∧ l.Same a x y

def Provable (a : Alphabet) (r : Feedback.Rules) (x : Term) :=
  ∃ l, Reach a r l ∧ l.Has a x

namespace Implements

theorem inclusion (i : ∀ {b}, r.inward b → s.inward b)
    (o : ∀ {b}, r.outward b → s.outward b) : Implements a r s where
  read p u v := ⟨_,p.learn (i u) v,Log.rememberFact _ _ List.mem_cons_self⟩
  write p u v := ⟨_,p.merge (o u) v,Log.rememberEq _ _ List.mem_cons_self⟩

variable (sim : Implements a r s)
include sim

theorem replay (p : Reach a r l) : ∃ m, Reach a s m ∧ Simulates a l m := by
  induction p with
  | start => exact ⟨_,.start,.refl ..⟩
  | learn _ u v i =>
    obtain ⟨_,q,g⟩ := i
    obtain ⟨_,p,e⟩ := sim.read q u (Respects.same g.eq v)
    obtain ⟨_,d,b,c⟩ := q.combine p
    exact ⟨_,d,(g.trans b).factStep (c.entails e)⟩
  | merge _ u v i =>
    obtain ⟨_,q,g⟩ := i
    obtain ⟨_,p,e⟩ := sim.write q u (g.entails v)
    obtain ⟨_,d,b,c⟩ := q.combine p
    exact ⟨_,d,(g.trans b).eqStep (Respects.same c.eq e)⟩

theorem equal {x y : Term} (d : EqualAt a r x y) : EqualAt a s x y := by
  obtain ⟨_,p,e⟩ := d
  obtain ⟨_,q,g⟩ := sim.replay p
  exact ⟨_,q,Respects.same g.eq e⟩

theorem proof {x : Term} (d : Provable a r x) : Provable a s x := by
  obtain ⟨_,p,e⟩ := d
  obtain ⟨_,q,g⟩ := sim.replay p
  exact ⟨_,q,g.has e⟩

theorem equivalent (v : Implements a s r) :
    EqualAt a r = EqualAt a s ∧ Provable a r = Provable a s :=
  ⟨by funext _ _; exact propext ⟨sim.equal,v.equal⟩,
   by funext _; exact propext ⟨sim.proof,v.proof⟩⟩

end Implements

end Feedback

end Hstar.Observation.Completion.Reflection
