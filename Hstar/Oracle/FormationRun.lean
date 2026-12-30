module

public import Hstar.Oracle.FeedbackReplay
public import Hstar.Oracle.FeedbackZero
public import Hstar.Oracle.FormationInitial
public import Hstar.Oracle.FormationSmall
import Hstar.Oracle.FormationReduce

/-! # Interchangeability of formation facts and equations throughout a history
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

namespace Formation

/-- Begin with the three ordinary equations and just the induction fact.
Each step records a new equation. -/
inductive Run (a : Alphabet) (r : Feedback.Rules) : Log → Prop where
  | start : Run a r (initial a)
  | merge {l b} : Run a r l → r.outward b → Has l a (push b.source.key b.result.key) →
      Run a r (l.addEq b.left b.right)

variable {a : Alphabet} {r : Feedback.Rules} {l : Log}

theorem Run.plain (p : Run a r l) : l.judgments = [] := by
  induction p with
  | start => rfl
  | merge _ _ _ ih => exact ih

theorem Run.ready (p : Run a r l) : Ready a l := by
  induction p with
  | start => exact Formation.ready _
  | merge _ _ _ ih => exact fun i => Respects.same (Simulates.addEq ..).eq (ih i)

theorem Run.standard (p : Run a r l) (b : Reach a r (initial a)) : Reach a r l := by
  induction p with
  | start => exact b
  | merge _ u v ih => exact ih.merge u (includeSmall v)

theorem Run.same_proofs (p : Run a r l) (e : Evaluates empty a) (x : Term) :
    Has l a x ↔ l.Has a x :=
  proof_iff (fun v => Respects.same (Simulates.nil ..).eq (e v)) p.ready p.plain _

/-- A step can be replayed in any state that already proves its premises. -/
theorem replay (e : Evaluates empty a) (o : Ordered empty a)
    (i : ∀ {b}, r.inward b → Basic a b) (p : Reach a r l) :
    ∃ m, Run a r m ∧ Simulates a l m := by
  induction p with
  | start => exact ⟨_,.start,.nil ..⟩
  | learn _ u v ih =>
    obtain ⟨m,p,d⟩ := ih
    have e' : Evaluates m a := fun w => Respects.same (Simulates.nil ..).eq (e w)
    have o' : Ordered m a := fun w => Respects.same (Simulates.nil ..).eq (o w)
    exact ⟨_,p,d.factStep (inward e' o' (i u) (Respects.same d.eq v))⟩
  | merge _ u v ih =>
    obtain ⟨m,p,d⟩ := ih
    exact ⟨_,p.merge u ((p.same_proofs e _).mpr (d.entails v)),
      (d.trans (.addEq ..)).eqStep (Log.rememberEq _ _ List.mem_cons_self)⟩

def Equates (a : Alphabet) (r : Feedback.Rules) (x y : Term) :=
  ∃ l, Run a r l ∧ l.Same a x y

def Proves (a : Alphabet) (r : Feedback.Rules) (x : Term) :=
  ∃ l, Run a r l ∧ Has l a x

theorem exact (e : Evaluates empty a) (o : Ordered empty a) :
    Equates a (both a) = EqualAt a (both a) ∧ Proves a (both a) = Provable a (both a) := by
  have t := reached a (r := both a) id
  constructor
  · funext x y
    apply propext
    constructor
    · rintro ⟨_,p,v⟩
      exact ⟨_,p.standard t,v⟩
    rintro ⟨_,p,v⟩
    obtain ⟨_,d,u⟩ := replay e o id p
    exact ⟨_,d,Respects.same u.eq v⟩
  funext x
  apply propext
  constructor
  · rintro ⟨_,p,v⟩
    exact ⟨_,p.standard t,includeSmall v⟩
  rintro ⟨_,p,v⟩
  obtain ⟨_,d,u⟩ := replay e o id p
  exact ⟨_,d,(d.same_proofs e _).mpr (u.has v)⟩

end Formation
end Feedback

end Hstar.Observation.Completion.Reflection
