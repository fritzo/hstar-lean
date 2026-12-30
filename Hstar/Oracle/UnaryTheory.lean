module

public import Hstar.Oracle.UnaryGrid
public import Hstar.Oracle.BoardExistence

/-! # Unary entailment with one explicit level check and closed identity
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)
local notation "F" => Entry.key (send (absurdQ (Program a)))
local notation "I" => Shallow.Basis.i (Sequent.basis (Program a))
local notation "P" => tuple (a := a)

/-- A data interface contributes a single guard and a finite list
of closed facts. The list is expanded once when choosing the theory. -/
structure Theory (a : Alphabet) (n : ℕ) where
  guard : Cell (Program a)
  facts : Fin n → Cell (Program a) × Cell (Program a)

def key (p q : Q) := tuple (send p).key (send q).key

variable {n : ℕ} (t : Theory a n)

/-- Twelve clauses plus one closed clause per data fact. Only
reflexivity requires an independent level check. -/
inductive Proved : U → Prop where
  | refl (p : Entry a) : Marked P p.index → Proved (tuple p.key p.key)
  | trans {x y z} : Proved (tuple x y) → Proved (tuple y z) → Proved (tuple x z)
  | pull {p q : Entry a} : Proved (tuple p.key q.key) → ∀ x,
      Proved (tuple (p.pull x).key (q.pull x).key)
  | left {p q v : Entry a} : Product P p q v → Proved (tuple v.key p.key)
  | right {p q v : Entry a} : Product P p q v → Proved (tuple v.key q.key)
  | pair {p q t' v : Entry a} : Product P q t' v →
      Proved (tuple p.key q.key) → Proved (tuple p.key t'.key) → Proved (tuple p.key v.key)
  | intro {p v : Entry a} {m x} : Product P (p.pull (B).tl) (demand m x) v →
      Proved (tuple v.key F) → Proved (tuple p.key (succKey m x))
  | elim {p v : Entry a} {m x} : Product P (p.pull (B).tl) (demand m x) v →
      Proved (tuple p.key (succKey m x)) → Proved (tuple v.key F)
  | equation (x : U) : Proved (key (Cell.neg (Cell.neg ⟨0,x⟩)) ⟨0,x⟩)
  | identity : Proved (key (absurdQ U).neg (Cell.eq I I))
  | replace {p v : Entry a} :
      Product P (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Proved (tuple v.key (p.pull (keep (Sequent.fst U))).key)
  | collect {q v : Entry a} : Check P (send t.guard) q v → Proved (tuple (denial v).key F)
  | given (i : Fin n) : Proved (key (t.facts i).1 (t.facts i).2)

def Consequence (p q : Q) := Proved t (key p q)

theorem mark_rank (a : Alphabet) (m : ℕ) : Marked tuple (stage a m) :=
  ⟨_,grid _ (diagonal a m)⟩

theorem product_of (p q : Q) : Product P (send p) (send q) (send (p.meet q)) :=
  ⟨_,_,_,_,_,grid _ (align a p.rank q.rank),rfl⟩

theorem check_of (d q : Q) : Check P (send d) (send q) (send (agreement d q)) := by
  let x := Sequent.test (B).hd
  let y := q.pull ((B).lift (B).tl)
  have i (p v : Q) : Imp P (send p) (send v) (send (arrow p v)) :=
    ⟨_,product_of p v.neg,rfl⟩
  exact ⟨_,i x y,_,i y x,_,product_of _ _,_,i (d.pull (B).hd) _,rfl⟩

theorem core : Core (Consequence t) where
  refl p := Proved.refl _ (mark_rank a p.rank)
  trans m n := Proved.trans m n
  pull {p q} d x := Proved.pull (p := send p) (q := send q) d x
  left p q := Proved.left (product_of p q)
  right p q := Proved.right (product_of p q)
  pair {p q u} i j := Proved.pair (p := send p) (product_of q u) i j
  fresh p m x := by
    have b := product_of (p.pull (B).tl) (challenge m x)
    exact ⟨fun h => Proved.elim (p := send p) (m := stage a m) (x := x) b h,
      fun h => Proved.intro (p := send p) (m := stage a m) (x := x) b h⟩
  equation x := Proved.equation x

theorem logic : Logic (Consequence t) where
  toCore := core t
  identity p x := by
    have h : Consequence t (absurdQ U).neg (Cell.eq I I) := Proved.identity
    have k := (core t).pull h x
    rw [neg_pull,fail_pull,Cell.eq_pull,(B).left] at k
    exact (core t).trans (((core t).negation _ _).mpr ((core t).right _ _)) k
  replace p := Proved.replace (p := send p) (product_of _ (p.pull (keep (Sequent.snd U))))

theorem collection : Collection (Consequence t) t.guard := by
  intro q
  exact ((logic t).existence_iff (agreement t.guard q)).mpr
    (Proved.collect (t := t) (q := send q) (v := send (agreement t.guard q))
      (check_of t.guard q))

end Hstar.Observation.Completion.Reflection.Board.Unary
