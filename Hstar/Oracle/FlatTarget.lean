module

public import Hstar.Oracle.FlatSorts
public import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.FlatCollect
import Hstar.Oracle.LocalSpelling

/-! # An executable unranked target for source formulas
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Spell
open Reflection.Finite (Alphabet)
open LocalData (Syntax term)
open Power (Ctx Pred)
open Formal (first second push)
open Spelling (slot)
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app

def atom (f g : Term) := Term.k ◆ push f g
def deny (p : Term) := Term.k ◆ Term.k ◆ (Finite.unc ▹ p)
def neg (p : Term) := deny (p ◆ second)
def imp (p q : Term) := neg (push p (neg q))
def every (d p : Term) := deny (neg (imp (d ◆ first) p))
def top := atom (Term.k ▹ .bottom) (Term.k ▹ .bottom)
variable (a : Alphabet) (op : Term) {Γ : Ctx}

def guard : Power.Base → Term
  | .num => atom (Loop.stream a).observer (.app .c .identity)
  | .sets => top

def env : Ctx → Term
  | [] => top
  | t :: Γ => push (guard a t ◆ first) (env Γ ◆ second)

local notation "s" => Spelling.term a

def formula : {Γ : Ctx} → Pred Γ → Term
  | _, .eq x y => atom (s x) (s y)
  | _, .mem x (.var i) => atom (Finite.bin op (s x) (slot i)) (slot i)
  | _, .mem x (.name p) => formula p ◆ push (s x) Term.identity
  | _, .bot => atom (Term.k ▹ .bottom) (Term.k ▹ .top)
  | _, .meet p q => push (formula p) (formula q)
  | _, .imp p q => imp (formula p) (formula q)
  | _, .all t p => every (guard a t) (formula p)

def target (p : Pred Γ) := push (env a Γ) (formula a op p)

local notation "V" => Bare (Syntax a)
local notation "Q" => Cell (Bare (Syntax a))
local notation "B" => Sequent.basis (Syntax a)
local notation "G" => sorts a op
local notation "L" => Sorts.lang G
local notation "T" => term a

theorem atom_eq (x y : Term) :
    T (atom x y) = erase (Cell.eq (U := V) (T x) (T y)) :=
  (erase_eq (U := Syntax a) (T x) (T y)).symm

theorem guard_eq (t : Power.Base) : T (guard a t) = erase ((G).guard t) := by
  cases t <;> exact atom_eq a _ _

theorem env_eq (Γ : Ctx) : T (env a Γ) = erase ((G).env Γ) := by
  induction Γ with
  | nil => exact atom_eq a _ _
  | cons t Γ ih =>
    rw [env,Sorts.env,erase_meet]
    erw [erase_pull (U := Syntax a),erase_pull (U := Syntax a),← ih,← guard_eq]
    rfl

theorem formula_eq {Γ : Ctx} : (p : Pred Γ) → T (formula a op p) = erase ((L).translate p)
  | .eq x y => by
    rw [formula,Language.translate,atom_eq,LocalData.term_eq,LocalData.term_eq]
    rfl
  | .mem x (.var i) => by
    rw [formula,Language.translate,atom_eq,LocalData.bin_eq,LocalData.term_eq,LocalData.slot_eq]
    rfl
  | .mem x (.name p) => by
    rw [formula,Language.translate]
    change (B).dot (T (formula a op p)) ((B).plug (T (s x))) =
      erase (Cell.pull ((L).translate p) _)
    erw [erase_pull (U := Syntax a),formula_eq p,LocalData.term_eq]
    rfl
  | .bot => by rw [formula,Language.translate]; exact atom_eq a _ _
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
    erw [erase_pull (U := Syntax a),← guard_eq]
    rfl

theorem target_eq (p : Pred Γ) :
    T (target a op p) = (B).push (erase ((G).env Γ)) (erase ((L).translate p)) := by
  rw [← env_eq,← formula_eq]
  rfl

end Spell

end Flat

end Hstar.Observation.Completion.Reflection
