module

public import Hstar.Oracle.BoardAlign
public import Hstar.Oracle.BoardEntry

/-! # Reading all the compound premises from one binary relation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Table
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)

/-- The witness occurs only in a premise and becomes a rule variable. -/
def Marked (x : U) := ∃ y, Align (tuple x x) y

def Product (p q z : Entry a) :=
  ∃ u v b s t, Align (tuple p.index q.index) (row u v z.index b s t) ∧
    z.body = (B).bin (arrange u v s) p.body q.body

def Imp (p q z : Entry a) := ∃ v, Product p q.neg v ∧ z = v.neg
def All (g p z : Entry a) := ∃ v, Imp (g.pull (B).hd) p v ∧ z = v.all

def Check (d q z : Entry a) :=
  let u := send (Sequent.test (B).hd)
  let v := q.pull ((B).lift (B).tl)
  ∃ l, Imp u v l ∧ ∃ r, Imp v u r ∧ ∃ w, Product l r w ∧ All d w z

theorem marked_iff (h : a.Valid) (x : U) : Marked x ↔ Level x := by
  constructor
  · rintro ⟨_,b⟩
    obtain ⟨m,n,e,_⟩ := b.read h
    exact ((tuple_eq ..).mp e).1.symm ▸ level a m
  intro g
  obtain ⟨m,rfl⟩ := g.read
  exact ⟨_,diagonal a m⟩

theorem project (h : a.Valid) {x y u v r b s t : U}
    (d : Align (tuple x y) (row u v r b s t)) :
    Blend (tuple x y) (tuple r (arrange u v s)) := by
  obtain ⟨m,n,i,j⟩ := d.read h
  obtain ⟨rfl,rfl⟩ := (tuple_eq ..).mp i
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (row_eq ..).mp j
  exact blend a m n

theorem product_iff (h : a.Valid) (p q z : Entry a) : Product p q z ↔ Conj p q z := by
  constructor
  · rintro ⟨u,v,b,s,t,d,e⟩
    exact ⟨_,project h d,e⟩
  rintro ⟨f,d,e⟩
  obtain ⟨m,n,l,k⟩ := d.read h
  have r := (tuple_eq ..).mp k
  unfold Product
  rw [l,r.1,e,r.2]
  exact ⟨_,_,_,_,_,align a m n,rfl⟩

theorem all_iff (h : a.Valid) (g p z : Entry a) : All g p z ↔ Bound g p z := by
  simp only [All,Imp,product_iff h,Bound,Arrow]

theorem check_iff (h : a.Valid) (d q z : Entry a) : Check d q z ↔ Agree d q z := by
  simp only [Check,Imp,product_iff h,all_iff h,Agree,Arrow]

end Hstar.Observation.Completion.Reflection.Board.Table
