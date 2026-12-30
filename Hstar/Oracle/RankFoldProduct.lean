module

public import Hstar.Oracle.RankFoldIndex
public import Hstar.Oracle.UnaryGrid

/-! # Reading the rule premises from individual ranks

The condition on an iterator can be any positive premise. The first
instance takes it to be the unary fact `Count` about a single numeral.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Reflection.Finite (Alphabet Program)
open Board Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)

variable (accept : Program a → Prop)

def Marked (x : U) := ∃ m, accept m ∧ x = index m

def Product (p q z : Entry a) :=
  ∃ m n, accept m ∧ accept n ∧ p.index = index m ∧ q.index = index n ∧
    z.index = index (higher m n) ∧ z.body = (B).bin (conjunction m n) p.body q.body

def Imp (p q z : Entry a) := ∃ v, Product accept p q.neg v ∧ z = v.neg
def All (g p z : Entry a) := ∃ v, Imp accept (g.pull (B).hd) p v ∧ z = v.all

def Check (d q z : Entry a) :=
  let u := send (Sequent.test (B).hd)
  let v := q.pull ((B).lift (B).tl)
  ∃ l, Imp accept u v l ∧ ∃ r, Imp accept v u r ∧ ∃ w, Product accept l r w ∧ All accept d w z

variable (h : Computes a) (g : a.Valid)
include h g

theorem marked_iff (x : U) : Marked Count x ↔ Unary.Marked tuple x := by
  rw [Unary.marked_iff (Unary.faithful a),Table.marked_iff g]
  constructor
  · rintro ⟨m,u,rfl⟩
    obtain ⟨i,rfl⟩ := u.read
    rw [index_at h]
    exact level a i
  intro u
  obtain ⟨i,rfl⟩ := u.read
  exact ⟨_,count a i,(index_at h i).symm⟩

theorem product_iff (p q z : Entry a) : Product Count p q z ↔ Unary.Product tuple p q z := by
  rw [Unary.product_iff (Unary.faithful a),Table.product_iff g]
  constructor
  · rintro ⟨m,n,u,v,i,j,k,e⟩
    obtain ⟨m,rfl⟩ := u.read
    obtain ⟨n,rfl⟩ := v.read
    rw [higher_at h,index_at h] at k
    rw [index_at h] at i j
    rw [conjunction_at h] at e
    exact ⟨_,by rw [i,j,k]; exact blend a m n,e⟩
  rintro ⟨f,b,e⟩
  obtain ⟨m,n,i,j⟩ := b.read g
  obtain ⟨l,r⟩ := (tuple_eq ..).mp i
  obtain ⟨k,w⟩ := (tuple_eq ..).mp j
  exact ⟨_,_,count a m,count a n,l.trans (index_at h _).symm,r.trans (index_at h _).symm,
    by rw [higher_at h,index_at h,k],by rw [conjunction_at h,e,w]⟩

theorem check_iff (d q z : Entry a) : Check Count d q z ↔ Unary.Check tuple d q z := by
  simp only [Check,All,Imp,product_iff h g,Unary.Check,Unary.All,Unary.Imp]

end Hstar.Observation.Completion.Reflection.RankFold
