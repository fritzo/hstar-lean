module

public import Hstar.Oracle.BoardTable

/-! # Rank computation by one unary predicate

The parameter is an abbreviation for building a program by application.
The default instance is the existing pointwise pair.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "O" => origin a
local notation "B" => Sequent.basis (Program a)

def Faithful (put : U → U → U) :=
  ∀ x y u v, put x y = put u v → x = u ∧ y = v

theorem faithful (a : Alphabet) : Faithful (tuple (a := a)) :=
  fun _ _ _ _ => (tuple_eq ..).mp

variable (put : Program a → Program a → Program a)

def Image (r : U → U → Prop) (z : U) := ∃ x y, z = put x y ∧ r x y

theorem image {r : U → U → Prop} {x y : U} (d : r x y) : Image put r (put x y) :=
  ⟨x,y,rfl,d⟩

variable {put} in
theorem read (h : Faithful put) {r : U → U → Prop} {x y : U} (d : Image put r (put x y)) :
    r x y := by
  obtain ⟨u,v,e,m⟩ := d
  obtain ⟨rfl,rfl⟩ := h _ _ _ _ e
  exact m

inductive Grid : U → Prop where
  | start : Grid (put (tuple O O)
      (row O O O (code a Merge.promoteBase) (code a Merge.zero) (code a Merge.one)))
  | both {r b s t} : Grid (put (tuple r r) (row O O r b s t)) →
      Grid (put (tuple (mark r) (mark r)) (row O O (mark r) (ascend b) t (lift (lift s))))
  | first {x r q b s t} : Grid (put (tuple r x) (row O q r b s t)) →
      Grid (put (tuple (mark r) x) (row O (dot b q) (mark r) (ascend b) t (lift (lift s))))
  | second {x r p b s t} : Grid (put (tuple x r) (row p O r b s t)) →
      Grid (put (tuple x (mark r)) (row (dot b p) O (mark r) (ascend b) t (lift (lift s))))

theorem grid {x y : U} (d : Align x y) : Grid put (put x y) := by
  induction d with
  | start => exact .start
  | both _ i => exact .both i
  | first _ i => exact .first i
  | second _ i => exact .second i

variable {put} (h : Faithful put)
include h in
theorem Grid.unpack {z : U} (d : Grid put z) : Image put Align z := by
  induction d with
  | start => exact image _ .start
  | both _ i => exact image _ (.both (read h i))
  | first _ i => exact image _ (.first (read h i))
  | second _ i => exact image _ (.second (read h i))

include h in
theorem grid_iff (x y : U) : Grid put (put x y) ↔ Align x y :=
  ⟨fun d => read h (d.unpack h),grid put⟩

variable (put)
def Marked (x : U) := ∃ y, Grid put (put (tuple x x) y)

def Product (p q z : Entry a) :=
  ∃ u v b s t, Grid put (put (tuple p.index q.index) (row u v z.index b s t)) ∧
    z.body = (B).bin (arrange u v s) p.body q.body

def Imp (p q z : Entry a) := ∃ v, Product put p q.neg v ∧ z = v.neg
def All (g p z : Entry a) := ∃ v, Imp put (g.pull (B).hd) p v ∧ z = v.all

def Check (d q z : Entry a) :=
  let u := send (Sequent.test (B).hd)
  let v := q.pull ((B).lift (B).tl)
  ∃ l, Imp put u v l ∧ ∃ r, Imp put v u r ∧ ∃ w, Product put l r w ∧ All put d w z

variable {put}
include h

theorem marked_iff (x : U) : Marked put x ↔ Table.Marked x := by
  simp only [Marked,grid_iff h,Table.Marked]

theorem product_iff (p q z : Entry a) : Product put p q z ↔ Table.Product p q z := by
  simp only [Product,grid_iff h,Table.Product]

theorem all_iff (g p z : Entry a) : All put g p z ↔ Table.All g p z := by
  simp only [All,Imp,product_iff h,Table.All,Table.Imp]

theorem check_iff (d q z : Entry a) : Check put d q z ↔ Table.Check d q z := by
  simp only [Check,Imp,product_iff h,all_iff h,Table.Check,Table.Imp]

end Hstar.Observation.Completion.Reflection.Board.Unary
