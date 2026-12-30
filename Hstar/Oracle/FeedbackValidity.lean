module

public import Hstar.Oracle.FeedbackBook
public import Hstar.Oracle.GuardedExchange

/-! # Soundness of inference after an arbitrary finite set of sound merges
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

/-- Entailment is evaluated independently of any choice of quotient. -/
def Valid (p q : Raw) := ∀ e : Completion,
  Holds p.rank (app (value p.body) e) → Holds q.rank (app (value q.body) e)

variable {a : Alphabet} {l : Log}

theorem valid_iff (h : a.OrbitValid) (p q : Raw) : Valid p q ↔ consequence h p q := Iff.rfl

structure Correct (l : Log) : Prop where
  same : ∀ {x y}, (x, y) ∈ l.equations → value x = value y
  valid : ∀ {p q}, (p, q) ∈ l.judgments → Valid p q

theorem correct_empty : Correct empty := by
  constructor <;> simp [empty]

namespace Correct

theorem addEq (c : Correct l) {x y : Term} (e : value x = value y) :
    Correct (l.addEq x y) where
  same := by
    intro u v d
    rcases List.mem_cons.mp d with h | h
    · cases h
      exact e
    exact c.same h
  valid := c.valid

theorem addFact (c : Correct l) {p q : Raw} (v : Valid p q) :
    Correct (l.addFact p q) where
  same := c.same
  valid := by
    intro u w d
    rcases List.mem_cons.mp d with h | h
    · cases h
      exact v
    exact c.valid h

variable (c : Correct l) (h : a.OrbitValid)
include h c

theorem extendsValid : (l.extend a).OrbitValid where
  toOrbitSplit := h.toOrbitSplit
  sound := fun e => Or.elim e h.sound c.same

theorem models : Models (l.book a) (Finite.Implies (tags_valid (c.extendsValid h))) where
  toLogic := Finite.model _
  collect := LocalData.comprehension (c.extendsValid h)
  valid := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [l.base]
      exact (LocalData.models (c.extendsValid h)).valid i
    | right i =>
      have eq : (l.book a).facts (Fin.natAdd 4 i) = l.facts a i :=
        Fin.append_right (theory (l.extend a)).facts (l.facts a) i
      rw [eq]
      exact c.valid (List.get_mem l.judgments i)

theorem equal {x y : Term} (d : l.Same a x y) : value x = value y :=
  congrArg (Finite.run (tags_valid (c.extendsValid h))) d

theorem entails {p q : Raw} (d : l.Entails a p q) : Valid p q :=
  Board.Unary.sound (tags_valid (c.extendsValid h)) (c.models h) ((l.entails_iff ..).mp d)

end Correct
end Feedback

end Hstar.Observation.Completion.Reflection
