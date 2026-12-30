module

public import Hstar.Oracle.FeedbackSection
import Hstar.Oracle.FeedbackContexts
import Hstar.Oracle.FeedbackStrength

/-! # Using evaluations to enter a common domain test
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

variable {a : Alphabet} {l : Log} {x y : Term}

theorem Log.cutRaw {p q u : Raw} (e : l.Entails a p q) (v : l.Entails a q u) :
    l.Entails a p u := by
  rw [l.entails_iff] at e v ⊢
  exact (l.rules a).trans e v

theorem Log.truth (l : Log) (a : Alphabet) (p : Raw) : l.Entails a p Raw.unit := by
  rw [l.entails_iff,Raw.unit,parse_eq_eq]
  exact (l.rules a).identity _ _

namespace Support

variable (d : Support a l)
include d

theorem evaluate (r u : Term) : l.Entails a (on r) (Raw.eq (r ▹ u) u) := by
  let b := l.extend a
  let t := LocalData.term b
  let e := Cell.eq (t (Term.c ▹ r)) (t boxTerm)
  let c := (l.rules a).toLogic
  have g := c.congruence (c.refl e) (t (boxTerm ▹ u))
  have i : (basis (Syntax b)).dot (t (boxTerm ▹ u)) (t (Term.c ▹ r)) =
      t (r ▹ u) := d.ev (.exchange u r)
  have k : (basis (Syntax b)).dot (t (boxTerm ▹ u)) (t boxTerm) = t u := d.ev (.cancel u)
  rw [i,k] at g
  rw [l.entails_iff,on,parse_eq_eq,parse_eq_eq]
  exact g

theorem maskZero (p : Term) : l.Entails a (on (hide p)) (zero p) := by
  let b := l.extend a
  let t := LocalData.term b
  let c := (l.rules a).toLogic
  have g := d.evaluate (hide p) Term.bottom
  rw [l.entails_iff,parse_eq_eq] at g
  have e : t (hide p ▹ Term.bottom) = t (Term.div ◆ p) := d.ord (.least _)
  change l.proves a (parse b (on (hide p))) (Cell.eq (t (hide p ▹ Term.bottom)) (t .bottom)) at g
  rw [e] at g
  have u := c.down (natural d.ord) (z := t p) (x := t (Term.div ◆ p)) (d.sectionEq (.over p)) g
  have k : plus b (t p) (t Term.bottom) = t p := d.ord (.least _)
  rw [k] at u
  rw [l.entails_iff,zero,parse_eq_eq]
  exact u

theorem prepare {b : Exchange} (m : Basic a b)
    (p : l.Entails a b.source b.result) :
    ∃ r x y, Scope a r ∧ l.Entails a (on r) (Raw.eq x y) ∧
      ∀ {n : Log}, Simulates a l n → n.Same a (r ▹ x) (r ▹ y) → n.Same a b.left b.right := by
  cases m with
  | exactEq x y =>
    refine ⟨_,x,y,.full,?_,?_⟩
    · exact Log.cutRaw (l.truth a _) p
    intro n s e
    have k (u : Term) : n.Same a (Term.identity ▹ u) u :=
      (Respects.same s.eq (d.ev (.exchange u Term.identity))).symm.trans
        (Respects.same s.eq (d.ev (.cancel u)))
    exact (k x).symm.trans (e.trans (k y))
  | onData x y =>
    refine ⟨_,x,y,.generated,?_,?_⟩
    · change l.Entails a (data a) (Raw.eq x y) at p
      rw [l.entails_iff,on,parse_eq_eq]
      rw [l.entails_iff] at p
      change l.proves a (Cell.eq (LocalData.term (l.extend a) (Term.c ▹ sectionTerm a))
        (LocalData.term (l.extend a) boxTerm)) (parse (l.extend a) (Raw.eq x y))
      have e := d.sectionEq .read
      unfold Log.Same at e
      rw [e]
      exact p
    intro n s e
    exact (Respects.same s.eq (d.sectionEq (.absorb x))).symm.trans
      ((Log.post e (restrict a)).trans (Respects.same s.eq (d.sectionEq (.absorb y))))
  | zeros x y =>
    refine ⟨_,y,.bottom,.zeroes x,?_,?_⟩
    · exact Log.cutRaw (d.maskZero x) p
    intro n s e
    exact (Respects.same s.eq (d.sectionEq (.commute y (Term.div ◆ x)))).trans
      (e.trans (Respects.same s.eq (d.ord (.least (Term.div ◆ x)))))

end Support
end Feedback

end Hstar.Observation.Completion.Reflection
