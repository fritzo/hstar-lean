module

public import Hstar.Oracle.UnaryHom
public import Hstar.Oracle.SequentTerms
public import Hstar.Oracle.UnaryTheory

/-! # Transport of entry operations and comprehension premises
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Board.Unary.Hom
open Reflection.Finite Sequent Spelling
open Formal (first second push)
local infixr:60 " ◆ " => Term.comp
variable {a b : Alphabet} (f : Hom a b)
local notation "B" => basis (Program a)
local notation "D" => basis (Program b)

theorem stage (n : ℕ) : f.run (Board.stage a n) = Board.stage b n := by
  rw [← stage_eq,← stage_eq,f.code]

theorem send (p : Cell (Program a)) :
    f.entry (Board.send p) = Board.send (f.cell p) := by
  simp only [entry,Board.send,cell,f.stage]

theorem raw (p : Raw) : f.cell (Raw.cell a p) = Raw.cell b p := by
  simp only [cell,Raw.cell,f.code]

theorem key (p : Entry a) : f.run p.key = (f.entry p).key :=
  f.pair _ _

theorem pairKey (p q : Cell (Program a)) :
    f.run (Unary.key p q) = Unary.key (f.cell p) (f.cell q) := by
  rw [Unary.key,f.pair,f.key,f.key,f.send,f.send]
  rfl

theorem neg (p : Entry a) : f.entry p.neg = (f.entry p).neg := by
  simp only [entry,Entry.neg,f.mark,f.dot,f.code]

theorem denial (p : Entry a) : f.entry (Board.denial p) = Board.denial (f.entry p) := by
  simp only [entry,Board.denial,f.mark,f.ap,f.code]

theorem all (p : Entry a) : f.entry p.all = (f.entry p).all := by
  change f.entry (Board.denial p.neg) = _
  rw [f.denial,f.neg]
  rfl

theorem pull (p : Entry a) (x : Program a) : f.entry (p.pull x) = (f.entry p).pull (f.run x) := by
  simp only [entry,Entry.pull,f.dot]

theorem hd : f.run (B).hd = (D).hd := f.code first
theorem tl : f.run (B).tl = (D).tl := f.code second

theorem imp {p q z : Entry a} (t : Imp tuple p q z) :
    Imp tuple (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨v,h,rfl⟩ := t
  have m := f.product h
  rw [f.neg] at m
  exact ⟨_,m,f.neg v⟩

theorem every {p q z : Entry a} (t : All tuple p q z) :
    All tuple (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨v,h,rfl⟩ := t
  have m := f.imp h
  rw [f.pull,f.hd] at m
  exact ⟨_,m,f.all v⟩

theorem check {p q z : Entry a} (t : Check tuple p q z) :
    Check tuple (f.entry p) (f.entry q) (f.entry z) := by
  obtain ⟨u,m,v,n,w,k,g⟩ := t
  have r := f.imp m
  have s := f.imp n
  have test : f.entry (Board.send (Sequent.test (B).hd)) =
      Board.send (Sequent.test (D).hd) :=
    (f.send _).trans (congrArg Board.send (f.raw (Raw.zeros first (first ◆ second))))
  have lift : f.run ((B).lift (B).tl) = (D).lift (D).tl :=
    f.code (push first (second ◆ second))
  rw [test,f.pull,lift] at r s
  exact ⟨_,r,_,s,_,f.product k,f.every g⟩

end Board.Unary.Hom

end Hstar.Observation.Completion.Reflection
