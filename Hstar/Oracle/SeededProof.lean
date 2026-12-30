module

public import Hstar.Oracle.SeededUnary
public import Hstar.Oracle.FormationSmall
import Hstar.Oracle.SeededSound

/-! # Replacement of the quantified induction fact

Every proof using the old induction fact can be replayed in the unary
calculus with closure and contextual comparison. Every result of that
calculus decodes to a valid entailment.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded
open Sequent LocalData Board Board.Unary
open Reflection.Finite (Alphabet Program)
variable {a : Alphabet} {l : Feedback.Log}
local notation "U" => Program (tags a)

theorem Rules.seeded {holds : U → Prop} (m : Rules a holds) (u : Supports a) :
    Guarded.Seeded (fun p q : Cell (Syntax a) => holds (key p q)) (domain a) :=
  Guarded.Induction.seeded
    (rebase_logic m.toClosed.logic (term a a.z) (term a a.s) (term a a.fold))
    (laws u) m.compare (m.given 0)

theorem Rules.replaceInduction {holds : Program (tags (l.extend a)) → Prop}
    (m : Rules (l.extend a) holds) (u : Supports (l.extend a)) :
    Board.Unary.Closed (Feedback.Formation.small l a) holds where
  __ := m.toClosed
  given _ := m.seeded u

theorem replay (u : Supports (l.extend a)) {x : Term}
    (d : Feedback.Formation.Has l a x) :
    Proof (l.extend a) (term (l.extend a) x) :=
  ((rules _).replaceInduction u).contains d

variable (h : a.OrbitValid)
local notation "sem" => Finite.Implies (tags_valid h)

theorem models : Models (theory a) sem where
  toLogic := Finite.model (tags_valid h)
  collect := LocalData.comprehension h
  valid _ := closure h

theorem semantics : Rules a (Decodes sem) where
  __ := (models h).closed (tags_valid h)
  forward {p w f g} c d := by
    have b : p.Good := (inputs (tags_valid h) c).1
    obtain ⟨p,rfl⟩ := Entry.read b
    rw [send_pull] at c
    obtain rfl := productRead (tags_valid h) c
    apply decoded
    exact compare h p f g (d.get (tags_valid h))

theorem Proof.decode {x : U} (u : Proof a x) : Decodes sem x :=
  (semantics h).contains u

theorem Proof.sound {p q : Cell (Syntax a)} (u : Proof a (key p q)) :
    LocalData.Entails h p q := (u.decode h).get (tags_valid h)

end Hstar.Observation.Completion.Reflection.Seeded
