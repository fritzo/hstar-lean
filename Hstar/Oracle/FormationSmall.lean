module

import Hstar.Oracle.FeedbackStrength
public import Hstar.Oracle.FeedbackBook

/-! # A unary calculus with just the induction fact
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

variable {a : Alphabet} {l : Log}

theorem replaceFacts {m n : ℕ} {s : Theory a m} {t : Theory a n} (e : s.guard = t.guard)
    (d : ∀ i, Consequence t (s.facts i).1 (s.facts i).2) :
    Closed s (Proved t) where
  __ := proved_closed t
  collect u := (proved_closed t).collect (e ▸ u)
  given i := d i

def small (l : Log) (a : Alphabet) : Theory (tags (l.extend a)) 1 where
  guard := (l.book a).guard
  facts _ := (theory (l.extend a)).facts 3

/-- The only initial proof is the last of the four facts. -/
def Has (l : Log) (a : Alphabet) (x : Term) :=
  Proved (small l a) (LocalData.term (l.extend a) x)

theorem includeSmall {x : Term} (p : Has l a x) : l.Has a x := by
  have d : Closed (small l a) (Proved (l.book a)) :=
    replaceFacts rfl fun _ => l.existing a 3
  exact d.contains p

variable (l : Log) (a : Alphabet)

def derives (p q : Cell (Syntax (l.extend a))) := Consequence (small l a) p q

theorem logic : Logic (derives l a) :=
  rebase_logic (Board.Unary.logic (small l a))
    (LocalData.term (l.extend a) a.z) (LocalData.term (l.extend a) a.s) (LocalData.term (l.extend a) a.fold)

end Formation
end Feedback

end Hstar.Observation.Completion.Reflection
