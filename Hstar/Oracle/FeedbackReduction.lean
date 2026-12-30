module

public import Hstar.Oracle.FeedbackReplay
public import Hstar.Oracle.FeedbackZero

/-! # Erasing all imports from a proof with feedback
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

variable {a : Alphabet} {l : Log} {r : Feedback.Rules}

def exports (r : Feedback.Rules) : Feedback.Rules := ⟨fun _ => False,r.outward⟩

theorem remove (i : ∀ {b}, r.inward b → Basic a b)
    (e : Evaluates empty a) (o : Ordered empty a) :
    Implements a r (exports r) where
  read {l b} p u v := by
    have h := Simulates.nil a l
    have e' : Evaluates l a := fun w => Respects.same h.eq (e w)
    have o' : Ordered l a := fun w => Respects.same h.eq (o w)
    exact ⟨_,p,inward e' o' (i u) v⟩
  write p u v := ⟨_,p.merge u v,Log.rememberEq _ _ List.mem_cons_self⟩

theorem only_exports (e : Evaluates empty a) (o : Ordered empty a) :
    EqualAt a (both a) = EqualAt a (exports (both a)) ∧
    Provable a (both a) = Provable a (exports (both a)) :=
  (remove (r := both a) id e o).equivalent (.inclusion (fun v => False.elim v) id)

/-- Make explicit which equations are needed by the reduction. -/
def enriched (a : Alphabet) : Alphabet :=
  { a with extra := fun x y => a.extra x y ∨ Evaluation x y ∨ OrderLaw x y }

theorem enrichValid (h : a.OrbitValid) : (enriched a).OrbitValid where
  toOrbitSplit := h.toOrbitSplit
  sound := by
    rintro _ _ (w | w | w)
    · exact h.sound w
    · exact w.sound
    · exact w.sound

theorem evalEnriched (a : Alphabet) : Evaluates empty (enriched a) :=
  fun v => LocalData.convert _ (.extra (.inl (.inr (.inl v))))

theorem orderEnriched (a : Alphabet) : Ordered empty (enriched a) :=
  fun v => LocalData.convert _ (.extra (.inl (.inr (.inr v))))

theorem erase (a : Alphabet) :
    let f := enriched a
    EqualAt f (both f) = EqualAt f (exports (both f)) ∧
    Provable f (both f) = Provable f (exports (both f)) :=
  only_exports (evalEnriched a) (orderEnriched a)

end Feedback

end Hstar.Observation.Completion.Reflection
