module

public import Hstar.Oracle.FeedbackValidity

/-! # Positive exchange between proofs and ordinary equations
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

namespace Exchange

def Native (b : Exchange) := value b.left = value b.right
def Logical (b : Exchange) := Valid b.source b.result

def exactEq (x y : Term) : Exchange := ⟨x,y,Raw.unit,Raw.eq x y⟩

def onData (a : Alphabet) (x y : Term) : Exchange :=
  ⟨restrict a ▹ x,restrict a ▹ y,data a,Raw.eq x y⟩

def zeros (x y : Term) : Exchange :=
  ⟨y.join (Term.div ◆ x), Term.div ◆ x,zero x,zero y⟩

end Exchange

/-- A choice of Horn clauses for each direction. No clause requires
testing the absence of a fact or finding a fresh program. -/
structure Rules where
  inward : Exchange → Prop
  outward : Exchange → Prop

structure Safe (r : Rules) : Prop where
  inward : ∀ {b}, r.inward b → b.Native → b.Logical
  outward : ∀ {b}, r.outward b → b.Logical → b.Native

/-- Any subset of the six clauses works. -/
inductive Basic (a : Alphabet) : Exchange → Prop where
  | exactEq (x y : Term) : Basic a (.exactEq x y)
  | onData (x y : Term) : Basic a (.onData a x y)
  | zeros (x y : Term) : Basic a (.zeros x y)

def both (a : Alphabet) : Rules := ⟨Basic a,Basic a⟩

variable {a : Alphabet} {r : Rules} {l : Log}

theorem Basic.correct (h : a.OrbitValid) {b : Exchange} (m : Basic a b) :
    b.Logical ↔ b.Native := by
  cases m with
  | exactEq x y => exact equation h x y
  | onData x y => exact guarded h x y
  | zeros x y => exact kernel h x y

theorem safe_of (h : a.OrbitValid) (i : ∀ {b}, r.inward b → Basic a b)
    (o : ∀ {b}, r.outward b → Basic a b) : Safe r :=
  ⟨fun m => ((i m).correct h).mpr,fun m => ((o m).correct h).mp⟩

theorem safe_both (h : a.OrbitValid) : Safe (both a) := safe_of h id id

/-- The premise of each step is checked in the current quotient. -/
inductive Reach (a : Alphabet) (r : Rules) : Log → Prop where
  | start : Reach a r empty
  | learn {l b} : Reach a r l → r.inward b → l.Same a b.left b.right →
      Reach a r (l.addFact b.source b.result)
  | merge {l b} : Reach a r l → r.outward b → l.Entails a b.source b.result →
      Reach a r (l.addEq b.left b.right)

namespace Reach

variable (h : a.OrbitValid) (s : Safe r) (d : Reach a r l)
include h s d

theorem correct : Correct l := by
  induction d with
  | start => exact correct_empty
  | learn _ m u c => exact c.addFact (s.inward m (c.equal h u))
  | merge _ m u c => exact c.addEq (s.outward m (c.entails h u))

theorem equation {x y : Term} (u : l.Same a x y) : value x = value y :=
  (d.correct h s).equal h u

theorem entails {p q : Raw} (u : l.Entails a p q) : Valid p q :=
  (d.correct h s).entails h u

theorem consistent : ¬ l.Entails a Raw.unit Raw.absurd :=
  fun u => Finite.fail_at (tags_valid h) _ ((d.entails h s u) (value .bottom) (truth_at h _))

end Reach
end Feedback

end Hstar.Observation.Completion.Reflection
