module

public import Hstar.Oracle.BoardBlend

/-! # Compound premises over ordinary program variables
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open Shallow.Basis (concrete)
open DataTerms (value curry)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)


/-- Each variable of this type abbreviates two program variables. -/
structure Entry (a : Alphabet) where
  index : Program a
  body : Program a

def send (p : Q) : Entry a := ⟨stage a p.rank,p.body⟩

namespace Entry

def key (p : Entry a) := tuple p.index p.body
def Good (p : Entry a) := Level p.index
def neg (p : Entry a) : Entry a := ⟨mark p.index,dot (code a .k) p.body⟩
def all (p : Entry a) : Entry a :=
  ⟨mark p.neg.index,ap (code a unc) p.neg.body⟩
def pull (p : Entry a) (x : U) : Entry a := ⟨p.index,dot p.body x⟩

theorem read {p : Entry a} (d : p.Good) : ∃ q : Q, p = send q := by
  obtain ⟨n,t⟩ := Level.read d
  exact ⟨⟨n,p.body⟩,by rw [send,← t]⟩

end Entry

theorem good (p : Q) : (send p).Good := level a p.rank

theorem key_injective (h : a.Valid) :
    Function.Injective (fun p : Q => (send p).key) := by
  rintro ⟨m,x⟩ ⟨n,y⟩ e
  obtain ⟨i,rfl⟩ := (tuple_eq (stage a m) x (stage a n) y).mp e
  rw [stage_injective h i]

theorem send_neg (p : Q) : (send p).neg = send p.neg := rfl
theorem send_all (p : Q) : (send p).all = send p.all := rfl
theorem send_pull (p : Q) (t : U) : (send p).pull t = send (p.pull t) := rfl

/-- An abbreviation within a premise. The witness is a variable of
the expanded Horn clause. The equality may be inlined. -/
def Conj (p q z : Entry a) :=
  ∃ f, Blend (tuple p.index q.index) (tuple z.index f) ∧
    z.body = (B).bin f p.body q.body

def Arrow (p q z : Entry a) := ∃ v, Conj p q.neg v ∧ z = v.neg
def Bound (g p z : Entry a) := ∃ v, Arrow (g.pull (B).hd) p v ∧ z = v.all

def Agree (d q z : Entry a) :=
  let u := send (Sequent.test (B).hd)
  let v := q.pull ((B).lift (B).tl)
  ∃ l, Arrow u v l ∧ ∃ r, Arrow v u r ∧ ∃ w, Conj l r w ∧ Bound d w z

theorem conj_iff (h : a.Valid) (p q : Q) (z : Entry a) :
    Conj (send p) (send q) z ↔ z = send (p.meet q) := by
  simp only [Conj,send,blend_iff h,result,tuple_eq]
  constructor
  · rintro ⟨f,⟨i,rfl⟩,b⟩
    cases z
    simp only at i b
    subst_vars
    rfl
  rintro rfl
  exact ⟨_,⟨rfl,rfl⟩,rfl⟩

theorem arrow_iff (h : a.Valid) (p q : Q) (z : Entry a) :
    Arrow (send p) (send q) z ↔ z = send (arrow p q) := by
  simp only [Arrow,send_neg,conj_iff h,exists_eq_left,arrow]

theorem bound_iff (h : a.Valid) (d p : Q) (z : Entry a) :
    Bound (send d) (send p) z ↔ z = send (bound d p) := by
  simp only [Bound,send_pull,arrow_iff h,exists_eq_left,send_all,bound]

theorem agree_iff (h : a.Valid) (d p : Q) (z : Entry a) :
    Agree (send d) (send p) z ↔ z = send (agreement d p) := by
  simp only [Agree,send_pull,arrow_iff h,exists_eq_left,conj_iff h,bound_iff h]
  rfl

end Hstar.Observation.Completion.Reflection.Board
