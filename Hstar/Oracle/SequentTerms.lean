module

public import Hstar.Oracle.BoardEntry

/-! # Executable spellings of cell operations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Spelling
open Shallow Sequent
open Reflection.Finite (Alphabet Program code)
open Formal (pointwise first second push)
open Power (Base Ctx Pred)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable (a : Alphabet)

structure Raw where
  rank : ℕ
  body : Term

def stage : ℕ → Term
  | 0 => Term.identity
  | n+1 => Term.k ▹ stage n

theorem stage_eq (n : ℕ) : code a (stage n) = Board.stage a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Finite.ap (code a .k) (code a (stage n)) = _
    rw [ih]
    rfl

namespace Raw

def cell (p : Raw) : Cell (Program a) := ⟨p.rank,code a p.body⟩
def key (p : Raw) := push (stage p.rank) p.body

def eq (x y : Term) : Raw := ⟨0,push x y⟩
def neg (p : Raw) : Raw := ⟨p.rank+1,Term.k ◆ p.body⟩
def all (p : Raw) : Raw := ⟨p.neg.rank+1,Finite.unc ▹ p.neg.body⟩
def pull (p : Raw) (t : Term) : Raw := ⟨p.rank,p.body ◆ t⟩
def meet (p q : Raw) : Raw :=
  ⟨max p.rank q.rank,Finite.bin (Merge.merge p.rank q.rank) p.body q.body⟩
def imp (p q : Raw) := (p.meet q.neg).neg
def every (d p : Raw) := ((d.pull first).imp p).all
def some (p : Raw) := p.neg.all.neg
def zeros (x p : Term) := eq (pointwise p x) (Term.k ▹ Term.bottom)
def unit := eq (Term.k ▹ Term.bottom) (Term.k ▹ Term.bottom)
def absurd := eq (Term.k ▹ Term.bottom) (Term.k ▹ Term.top)
def existentialData := some (eq (a.choose ◆ first) ((Term.c ▹ Term.identity) ◆ second))

def direct (p : Raw) : Raw := neg ⟨p.rank+1,Finite.unc ▹ p.body⟩

def dataAt : Finite.GuardStyle → Raw
  | .fold => eq (a.choose ◆ a.compareTerm) (Term.c ▹ Term.identity)
  | .fixed => eq (a.choose ◆ a.fixedTerm) (Term.c ▹ Term.identity)
  | .witness => existentialData a
  | .direct => direct (eq (a.choose ◆ first) ((Term.c ▹ Term.identity) ◆ second))

def data := dataAt a a.style

theorem key_eq (p : Raw) : code a p.key = (Board.send (cell a p)).key := by
  change Board.tuple (code a (stage p.rank)) (code a p.body) = _
  rw [stage_eq]
  rfl

theorem eq_eq (x y : Term) : cell a (eq x y) = Cell.eq (code a x) (code a y) := rfl
theorem pull_eq (p : Raw) (t : Term) :
    cell a (p.pull t) = (cell a p).pull (code a t) := rfl
theorem meet_eq (p q : Raw) :
    cell a (p.meet q) = (cell a p).meet (cell a q) := rfl
theorem imp_eq (p q : Raw) :
    cell a (p.imp q) = arrow (cell a p) (cell a q) := rfl
theorem every_eq (d p : Raw) :
    cell a (every d p) = bound (cell a d) (cell a p) := rfl
theorem zeros_eq (x p : Term) :
    cell a (zeros x p) = Sequent.zeros (code a x) (code a p) := rfl
theorem unit_eq : cell a unit = trivialQ (Program a) := rfl
theorem absurd_eq : cell a absurd = absurdQ (Program a) := rfl
theorem dataAt_eq (s : Finite.GuardStyle) :
    cell a (dataAt a s) = Finite.guardAt a s := by cases s <;> rfl
theorem data_eq : cell a (data a) = Finite.guardCell a := dataAt_eq a a.style

end Raw

end Hstar.Observation.Completion.Reflection.Spelling
