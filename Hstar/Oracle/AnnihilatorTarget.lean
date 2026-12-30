module

public import Hstar.Oracle.AnnihilatorPrinciple
import Hstar.Oracle.AnnihilatorTruth

/-! # Unranked finite targets with membership as a zero test
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator.Literal
open Spell (atom neg imp every env)
open Reflection.Finite (Alphabet)
open LocalData (Syntax term)
open Power (Ctx Pred)
open Formal (first second push)
open Spelling (slot)
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app

variable (a : Alphabet) {Γ : Ctx}

local notation "s" => Spelling.term a

def formula : {Γ : Ctx} → Pred Γ → Term
  | _, .eq x y => atom (s x) (s y)
  | _, .mem x (.var i) => atom (Formal.pointwise (slot i) (s x)) (Term.k ▹ .bottom)
  | _, .mem x (.name p) => formula p ◆ push (s x) Term.identity
  | _, .bot => atom (Term.k ▹ .bottom) (Term.k ▹ .top)
  | _, .meet p q => push (formula p) (formula q)
  | _, .imp p q => imp (formula p) (formula q)
  | _, .all t p => every (Spell.guard a t) (formula p)

def target (p : Pred Γ) := push (env a Γ) (formula a p)

local notation "V" => Bare (Syntax a)
local notation "Q" => Cell (Bare (Syntax a))
local notation "B" => Sequent.basis (Syntax a)
local notation "G" => zeroSorts a
local notation "L" => Sorts.lang G
local notation "T" => term a

theorem formula_eq {Γ : Ctx} : (p : Pred Γ) → T (formula a p) = erase ((L).translate p)
  | .eq x y => by
    rw [formula,Language.translate,Spell.atom_eq,LocalData.term_eq,LocalData.term_eq]
    rfl
  | .mem x (.var i) => by
    have u : T (Formal.pointwise (slot i) (s x)) = (B).sub (T (slot i)) (T (s x)) := rfl
    rw [formula,Language.translate,Spell.atom_eq,u,LocalData.term_eq,LocalData.slot_eq]
    rfl
  | .mem x (.name p) => by
    rw [formula,Language.translate]
    change (B).dot (T (formula a p)) ((B).plug (T (s x))) =
      erase (Cell.pull ((L).translate p) _)
    erw [erase_pull (U := Syntax a),formula_eq p,LocalData.term_eq]
    rfl
  | .bot => by rw [formula,Language.translate]; exact Spell.atom_eq a _ _
  | .meet p q => by
    rw [formula,Language.translate]
    change _ = erase (Cell.meet _ _)
    rw [erase_meet,← formula_eq p,← formula_eq q]
    rfl
  | .imp p q => by
    rw [formula,Language.translate]
    change _ = erase (arrow _ _)
    rw [erase_arrow,← formula_eq p,← formula_eq q]
    rfl
  | .all t p => by
    rw [formula,Language.translate]
    change _ = erase (bound ((G).guard t) ((L).translate p))
    rw [bound,erase_all,erase_arrow,← formula_eq p]
    erw [erase_pull (U := Syntax a),← Spell.guard_eq a .j]
    rfl

theorem target_eq (p : Pred Γ) :
    T (target a p) = (B).push (erase ((G).env Γ)) (erase ((L).translate p)) := by
  rw [env_eq,← Spell.env_eq,← formula_eq]
  rfl

end Annihilator.Literal

end Flat

end Hstar.Observation.Completion.Reflection
