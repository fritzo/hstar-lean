module

public import Hstar.Oracle.UnaryGrid

/-! # Transport of alignment and products under program identification
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Board.Unary
open Reflection.Finite Sequent
variable {a b : Alphabet}

/-- A relation between two presentations of the same combinators. -/
structure Hom (a b : Alphabet) where
  run : Program a → Program b
  code (x : Term) : run (Finite.code a x) = Finite.code b x
  ap (x y : Program a) : run (Finite.ap x y) = Finite.ap (run x) (run y)

namespace Hom

def ofEq (h : ∀ x y : Term, Finite.code a x = Finite.code a y → Finite.code b x = Finite.code b y) :
    Hom a b where
  run := Quotient.lift (Finite.code b) fun x y e => h x y (Quotient.sound e)
  code _ := rfl
  ap x y := Quotient.inductionOn₂ x y fun _ _ => rfl

variable (f : Hom a b)

def entry (p : Entry a) : Entry b := ⟨f.run p.index,f.run p.body⟩

def cell (p : Cell (Program a)) : Cell (Program b) := ⟨p.rank,f.run p.body⟩

theorem dot (x y : Program a) : f.run (Finite.dot x y) = Finite.dot (f.run x) (f.run y) := by
  simp only [Finite.dot,f.ap,f.code]

theorem sub (x y : Program a) : f.run (Finite.sub x y) = Finite.sub (f.run x) (f.run y) := by
  simp only [Finite.sub,f.ap,f.code]

theorem pair (x y : Program a) : f.run (tuple x y) = tuple (f.run x) (f.run y) := by
  change f.run (Finite.sub (Finite.dot (Finite.code a .pair) x) y) = _
  rw [f.sub,f.dot,f.code]
  rfl

theorem mark (x : Program a) : f.run (Board.mark x) = Board.mark (f.run x) := by
  rw [Board.mark,f.ap,f.code]
  rfl

theorem lift (x : Program a) : f.run (Board.lift x) = Board.lift (f.run x) := by
  simp only [Board.lift,f.ap,f.code,f.sub,f.dot]

theorem row (p q r u s t : Program a) :
    f.run (Board.row p q r u s t) = Board.row (f.run p) (f.run q) (f.run r) (f.run u)
      (f.run s) (f.run t) := by
  simp only [Board.row,f.pair]

theorem ascend (x : Program a) : f.run (Board.ascend x) = Board.ascend (f.run x) := by
  rw [Board.ascend,f.ap,f.code]
  rfl

theorem grid {x : Program a} (d : Grid tuple x) : Grid tuple (f.run x) := by
  induction d with
  | start =>
    simp only [f.pair,f.row,origin,f.code]
    exact .start
  | both _ i =>
    simp only [f.pair,f.row,f.mark,origin,f.code,f.ascend,f.lift] at i ⊢
    exact .both i
  | first _ i =>
    simp only [f.pair,f.row,f.mark,origin,f.code,f.ascend,f.lift,f.dot] at i ⊢
    exact .first i
  | second _ i =>
    simp only [f.pair,f.row,f.mark,origin,f.code,f.ascend,f.lift,f.dot] at i ⊢
    exact .second i

theorem marked {x : Program a} (d : Marked tuple x) : Marked tuple (f.run x) := by
  obtain ⟨_,m⟩ := d
  have t := f.grid m
  rw [f.pair,f.pair] at t
  exact ⟨_,t⟩

theorem arrange (p q s : Program a) :
    f.run (Board.arrange p q s) = Board.arrange (f.run p) (f.run q) (f.run s) := by
  simp only [Board.arrange,f.ap,f.code,f.sub,f.dot]

theorem product {p q v : Entry a} (d : Product tuple p q v) :
    Product tuple (f.entry p) (f.entry q) (f.entry v) := by
  obtain ⟨_,_,_,_,_,m,e⟩ := d
  have t := f.grid m
  rw [f.pair,f.pair,f.row] at t
  refine ⟨_,_,_,_,_,t,?_⟩
  change f.run v.body = _
  rw [e]
  change f.run (Finite.sub (Finite.dot (Board.arrange _ _ _) p.body) q.body) = _
  rw [f.sub,f.dot,f.arrange]
  rfl

end Hom
end Board.Unary

end Hstar.Observation.Completion.Reflection
