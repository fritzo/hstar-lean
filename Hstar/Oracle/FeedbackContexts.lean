module

public import Hstar.Oracle.FeedbackExport
public import Hstar.Oracle.PowerArithmeticModel
import Hstar.Oracle.FeedbackStrength

/-! # Feedback from a universal identity and redundancy of an import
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

/-- An unconditional equality already gives the imported entailment by
reflexivity in the current quotient. -/
theorem Log.unconditional (e : l.Same a x y) : l.Entails a Raw.unit (Raw.eq x y) := by
  rw [l.entails_iff,parse_eq_eq]
  unfold Same at e
  rw [e]
  exact (l.rules a).identity _ _

/-- Reuse of a recorded equation inside an arbitrary application. -/
theorem Log.post (e : l.Same a x y) (p : Term) : l.Same a (p ▹ x) (p ▹ y) :=
  congrArg (Finite.ap (LocalData.term (l.extend a) p)) e

theorem Log.pre (e : l.Same a x y) (p : Term) : l.Same a (x ▹ p) (y ▹ p) :=
  congrArg (fun t => Finite.ap t (LocalData.term (l.extend a) p)) e

/-- After export, the reflected equation can be used as an argument,
then applied, then read back as a proof. -/
theorem through_context (a : Alphabet) {u v : UnaryTerm}
    (h : Power.Deriv .full (.all .num (.eq u v))) (p q : Term) :
    ∃ m, Reach a (both a) m ∧
      m.Entails a Raw.unit (Raw.eq (p ▹ observed a u ▹ q) (p ▹ observed a v ▹ q)) := by
  obtain ⟨m,d,e⟩ := export_both (a := a) .start h
  exact ⟨m,d,Log.unconditional (Log.pre (Log.post e p) q)⟩

def plusZero (a : Alphabet) := Finite.bin (add a) .identity (seed a)

theorem add_zero (a : Alphabet) :
    ∃ m, Reach a (both a) m ∧
      m.Same a (restrict a ▹ plusZero a) (restrict a ▹ Term.identity) :=
  by
    have e := export_both (a := a) .start (.generalize (.addZ (.var .here)))
    simp only [observed,spell] at e
    exact e

theorem power_add_zero (z : Term) :
    let a := hierarchy z
    value (restrict a ▹ plusZero a) = value (restrict a ▹ Term.identity) := by
  obtain ⟨m,d,e⟩ := add_zero (hierarchy z)
  exact d.equation (admissible z) (safe_both (admissible z)) e

end Feedback

end Hstar.Observation.Completion.Reflection
