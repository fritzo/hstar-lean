module

public import Hstar.Oracle.RankFoldClauses
public import Hstar.Oracle.RankFoldProof

/-! # Interpreting the clauses for iterators -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold.Clauses
open Reflection.Finite (Alphabet Program code ap)
open UnaryHorn (read)
open Reflection.Seeded (normal observe input)
open Seeded.Clauses (logic)
open LocalData (tags)
open Board

variable {P : Type} {b : Alphabet}

def Reader.active (holds : P → Program b → Prop) (x : Program b) : Reader P → Prop
  | .count k => holds k x
  | .data o _ => ap (code b o) x = ap (code b (.app .c .identity)) x

def Reader.decode (x : Program b) : Reader P → Program b
  | .count _ => x
  | .data _ r => ap (code b r) x

def combined (p q : Entry b) (m n : Program b) : Entry b :=
  ⟨RankFold.index (RankFold.higher m n),
    (Sequent.basis (Program b)).bin (RankFold.conjunction m n) p.body q.body⟩

private theorem product {accept : Program b → Prop} (p q : Entry b) {m n : Program b}
    (i : accept m) (j : accept n) (e : p.index = RankFold.index m)
    (f : q.index = RankFold.index n) : Product accept p q (combined p q m n) :=
  ⟨m,n,i,j,e,f,rfl,rfl⟩

variable {a : Alphabet} {holds : P → Program (tags a) → Prop}
  {accept : Program (tags a) → Prop}
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))

theorem closed (k : P) (g : Reader P) (e : holds k = Proof a accept)
    (valid : ∀ x, g.active holds x → accept (g.decode x)) :
    UnaryHorn.Closed (logic (byIteration k g) (observe a) (normal a)) holds := by
  intro c mem σ h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
  let p : Entry (tags a) := ⟨σ 0,σ 1⟩
  let q : Entry (tags a) := ⟨σ 2,σ 3⟩
  let y : Entry (tags a) := ⟨σ 4,σ 5⟩
  let val (i : ℕ) := read σ (g.value (.var i))
  have ok (i : ℕ) : (g.check (.var i)).Holds holds σ → accept (val i) := by
    cases g <;> exact valid (σ i)
  have get {x} : holds k x → Proof a accept x := e ▸ id
  have put {x} : Proof a accept x → holds k x := e ▸ id
  cases l <;> apply put
  case refl => exact .refl p ⟨_,ok 2 h.1,h.2⟩
  case trans => exact .trans (x := σ 0) (y := σ 1) (z := σ 2) (get h.1) (get h.2)
  case pull => exact .pull (p := p) (q := q) (get h) (σ 4)
  case left => exact .left (product p q (ok 4 h.1) (ok 5 h.2.1) h.2.2.1 h.2.2.2)
  case right => exact .right (product p q (ok 4 h.1) (ok 5 h.2.1) h.2.2.1 h.2.2.2)
  case pair =>
    obtain ⟨i,j,s,t,u,v⟩ := h
    exact .pair (p := p) (product q y (ok 6 i) (ok 7 j) s t) (get u) (get v)
  case intro =>
    obtain ⟨i,j,s,t,u⟩ := h
    exact .intro (p := p) (m := σ 2) (x := σ 3)
      (product (p.pull (B).tl) (demand (σ 2) (σ 3)) (ok 4 i) (ok 5 j) s t) (get u)
  case elim =>
    obtain ⟨i,j,s,t,u⟩ := h
    exact .elim (p := p) (m := σ 2) (x := σ 3)
      (product (p.pull (B).tl) (demand (σ 2) (σ 3)) (ok 4 i) (ok 5 j) s t) (get u)
  case equation => exact .equation (σ 0)
  case identity => exact .identity
  case replace =>
    obtain ⟨i,j,s,t⟩ := h
    exact .replace (p := p) (product (send (Sequent.Cell.eq (Sequent.fst U) (Sequent.snd U)))
      (p.pull (Sequent.keep (Sequent.snd U))) (ok 2 i) (ok 3 j) s t)
  case collect =>
    obtain ⟨i,j,s,t,u,v,f,m,o,r,b,d,w,z,l,n⟩ := h
    let x := send (Sequent.test (B).hd)
    let y := p.pull ((B).lift (B).tl)
    let left := (combined x y.neg (val 2) (val 3)).neg
    let right := (combined y x.neg (val 4) (val 5)).neg
    let both := combined left right (val 6) (val 7)
    let guard := (send (LocalData.guardQ a)).pull (B).hd
    let all := combined guard both.neg (val 8) (val 9)
    exact .collect (q := p) (v := all.neg.all)
      ⟨left,⟨_,product x y.neg (ok 2 i) (ok 3 j) s t,rfl⟩,
        right,⟨_,product y x.neg (ok 4 u) (ok 5 v) f m,rfl⟩,
        both,product left right (ok 6 o) (ok 7 r) b d,
        all.neg,⟨_,product guard both.neg (ok 8 w) (ok 9 z) l n,rfl⟩,rfl⟩
  case close =>
    obtain ⟨i,j,s,t,u,v⟩ := h
    exact .close (p := p) (f := σ 2) (g := σ 3) (u := σ 4)
      (product (p.pull (B).tl) (input a (σ 2)) (ok 5 i) (ok 6 j) s t) u (get v)

end Hstar.Observation.Completion.Reflection.RankFold.Clauses
