module

import Hstar.Oracle.GuardedTranslation
public import Hstar.Oracle.FeedbackRules
import Hstar.Oracle.FeedbackStrength

/-! # Export a proved universally quantified identity to program congruence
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
open Shallow
abbrev UnaryTerm := Power.Term [.num] .num

section
variable {U : Type} [Frame U] {r : Cell U → Cell U → Prop} {d : Cell U}
local notation "B" => basis U

theorem specialize (c : Logic r) (x y : UnaryTerm)
    (h : r (trivialQ U) (bound d (Cell.eq (transNum B x) (transNum B y)))) :
    r d (Cell.eq (prog B x) (prog B y)) := by
  have t : r d (d.pull (B).i) := by rw [pull_id]; exact c.refl _
  have j := c.specializeBound (c.trans (c.truth d) h) t
  rw [Cell.eq_pull,← prog_dot_hd,← prog_dot_hd,Basis.plug,(B).assoc,(B).assoc,
    (B).hd_push,(B).right,(B).right] at j
  exact j

end

def spell (a : Alphabet) : UnaryTerm → Term
  | .var .here => Term.identity
  | .zero => seed a
  | .succ x => a.s ◆ spell a x
  | .add x y => Finite.bin (add a) (spell a x) (spell a y)
  | .mul x y => Finite.bin (mul a) (spell a x) (spell a y)

variable {l : Log} {a : Alphabet} {r : Rules} {x y : UnaryTerm}

theorem spell_eq (l : Log) (a : Alphabet) : (x : UnaryTerm) →
    LocalData.term (l.extend a) (spell a x) = prog (basis (Syntax (l.extend a))) x
  | .var .here => by rw [spell,prog]; rfl
  | .zero => by rw [spell,prog]; rfl
  | .succ x => by rw [spell,prog]; exact congrArg (basis (Syntax (l.extend a)) |>.dot
      (LocalData.term (l.extend a) a.s)) (spell_eq l a x)
  | .add x y => by rw [spell,prog,LocalData.bin_eq,spell_eq l a x,spell_eq l a y]; rfl
  | .mul x y => by rw [spell,prog,LocalData.bin_eq,spell_eq l a x,spell_eq l a y]; rfl

theorem Log.guardedEq (l : Log) (a : Alphabet)
    (h : Power.Deriv .full (.all .num (.eq x y))) :
    l.Entails a (data a) (Raw.eq (spell a x) (spell a y)) := by
  rw [l.entails_iff,parse_eq_eq,spell_eq,spell_eq]
  have u := (l.rules a).full h
  rw [Language.translate,Language.translate] at u
  exact specialize (l.rules a).toLogic x y u

def observed (a : Alphabet) (x : UnaryTerm) := restrict a ▹ spell a x

theorem export_eq (d : Reach a r l) (h : Power.Deriv .full (.all .num (.eq x y)))
    (o : r.outward (.onData a (spell a x) (spell a y))) :
    Reach a r (l.addEq (observed a x) (observed a y)) :=
  d.merge o (l.guardedEq a h)

theorem export_both (d : Reach a (both a) l) (h : Power.Deriv .full (.all .num (.eq x y))) :
    ∃ m, Reach a (both a) m ∧ m.Same a (observed a x) (observed a y) :=
  ⟨_,export_eq d h (Basic.onData _ _),Log.rememberEq _ _ (List.mem_cons_self ..)⟩

end Feedback

end Hstar.Observation.Completion.Reflection
