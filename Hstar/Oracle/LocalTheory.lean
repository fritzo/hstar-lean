module

public import Hstar.Oracle.LocalModel
public import Hstar.Oracle.UnarySound
import Hstar.Oracle.GuardedTranslation

/-! # The four ground clauses for arithmetic on generated inputs
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow Generation DataTerms Reflection.Finite Sequent
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)

open Board.Unary

namespace Facts
variable {V : Type} [Frame V]
local notation "B" => Sequent.basis V

def list (d : Cell V) (m : Guarded.Machine V) : Fin 4 → Cell V × Cell V
  | 0 => (trivialQ V,d.pull (B).zeroT)
  | 1 => (d,d.pull (B).inr)
  | 2 => (d,Cell.eq ((B).dot m.decoder (B).inr) m.right)
  | 3 =>
    let q := Sequent.test (B).i
    ((q.pull (start V)).meet (bound d (arrow q (q.pull (advance V)))),bound d q)

theorem valid {d : Cell V} {m : Guarded.Machine V} {r : Cell V → Cell V → Prop}
    (c : Guarded.Rules r d m) (i : Fin 4) : r (list d m i).1 (list d m i).2 := by
  match i with
  | 0 => exact c.seed
  | 1 => exact c.next
  | 2 => exact c.reads
  | 3 => exact c.seeded

end Facts

variable (a : Alphabet)
local notation "U" => Syntax a
local notation "D" => domain a

def theory : Theory (tags a) 4 where
  guard := guardQ a
  facts := @Facts.list (Syntax a) (frame a) (domain a) (machine a)

def Proves (p q : Cell U) := Consequence (theory a) p q

theorem rules : Guarded.Rules (Proves a) D (machine a) where
  toLogic := rebase_logic (Board.Unary.logic (theory a))
    (term a a.z) (term a a.s) (term a a.fold)
  seed := Proved.given (t := theory a) 0
  next := Proved.given (t := theory a) 1
  reads := Proved.given (t := theory a) 2
  seeded := Proved.given (t := theory a) 3
  collect := rebase_collection (Board.Unary.collection (theory a))
    (term a a.z) (term a a.s) (term a a.fold)

open Power (Ctx Pred)

theorem full {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Proves a (context D Γ) (conclusion a p) :=
  (rules a).full d

variable {a} (h : a.OrbitValid)

theorem models : Models (theory a) (Finite.Implies (tags_valid h)) where
  toLogic := Finite.model (tags_valid h)
  collect := LocalData.comprehension h
  valid := Facts.valid (LocalData.model h)

theorem sound {p q : Cell U} (d : Proves a p q) : Entails h p q :=
  Board.Unary.sound (tags_valid h) (models h) d

include h in
theorem consistent : ¬ Proves a (trivialQ U) (absurdQ U) :=
  fun d => fail_at (tags_valid h) BOT (sound h d BOT (unit_at (tags_valid h) _))


end Hstar.Observation.Completion.Reflection.LocalData
