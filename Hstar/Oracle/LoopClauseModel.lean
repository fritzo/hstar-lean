module

public import Hstar.Oracle.LoopClauseSyntax
public import Hstar.Oracle.LoopProof
import Hstar.Oracle.RankFoldClauseModel

/-! # Soundness of the clauses for the inductive orbit rules -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Clauses
open Reflection.Finite (Alphabet Program ap)
open LocalData (tags term)
open RankFold.Clauses (combined)
open Board

variable (b : Base) (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))

def clauses (w : Term) := rules b (RankFold.reader a) w

def passes (x : U) := ap (term a b.observer) x = ap (term a (.app .c .identity)) x
def decode (x : U) := ap (term a (RankFold.reader a)) x

private theorem product (p q : Entry (tags a)) (x y : U)
    (i : passes b a x) (j : passes b a y) (e : p.index = RankFold.index (decode a x))
    (f : q.index = RankFold.index (decode a y)) :
    RankFold.Product (b.accept a) p q (combined p q (decode a x) (decode a y)) :=
  ⟨_,_,⟨x,i,rfl⟩,⟨y,j,rfl⟩,e,f,rfl,rfl⟩

theorem closed (w : Term) :
    UnaryHorn.Closed (clauses b a w) (fun _ => Proof b a w (b.accept a)) := by
  intro c mem σ h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
  let p : Entry (tags a) := ⟨σ 0,σ 1⟩
  let q : Entry (tags a) := ⟨σ 2,σ 3⟩
  let y : Entry (tags a) := ⟨σ 4,σ 5⟩
  let prod (n : ℕ) (u v : Entry (tags a)) := product b a u v (σ n) (σ (n + 1))
  cases l with
  | refl => exact .refl p ⟨_,⟨σ 2,h.1,rfl⟩,h.2⟩
  | trans => exact .trans (x := σ 0) (y := σ 1) (z := σ 2) h.1 h.2
  | pull => exact .pull (p := p) (q := q) h (σ 4)
  | left => exact .left (prod 4 p q h.1 h.2.1 h.2.2.1 h.2.2.2)
  | right => exact .right (prod 4 p q h.1 h.2.1 h.2.2.1 h.2.2.2)
  | pair =>
    obtain ⟨i,j,s,t,u,v⟩ := h
    exact .pair (p := p) (prod 6 q y i j s t) u v
  | intro =>
    obtain ⟨i,j,s,t,u⟩ := h
    exact .intro (p := p) (m := σ 2) (x := σ 3)
      (prod 4 (p.pull (B).tl) (demand (σ 2) (σ 3)) i j s t) u
  | elim =>
    obtain ⟨i,j,s,t,u⟩ := h
    exact .elim (p := p) (m := σ 2) (x := σ 3)
      (prod 4 (p.pull (B).tl) (demand (σ 2) (σ 3)) i j s t) u
  | equation => exact .equation (σ 0)
  | identity => exact .identity
  | replace =>
    obtain ⟨i,j,s,t⟩ := h
    exact .replace (p := p) (prod 2 (send (Sequent.Cell.eq (Sequent.fst U) (Sequent.snd U)))
      (p.pull (Sequent.keep (Sequent.snd U))) i j s t)
  | collect =>
    obtain ⟨i,j,s,t,u,v,f,m,o,r,k,d,l,z,n,e⟩ := h
    let x := send (Sequent.Cell.mk 0 (term a w) : Sequent.Cell U)
    let y := p.pull ((B).lift (B).tl)
    let val (i : ℕ) := decode a (σ i)
    let left := (combined x y.neg (val 2) (val 3)).neg
    let right := (combined y x.neg (val 4) (val 5)).neg
    let both := combined left right (val 6) (val 7)
    let guard := (send (b.guard a)).pull (B).hd
    let all := combined guard both.neg (val 8) (val 9)
    exact .collect (q := p) (v := all.neg.all)
      ⟨left,⟨_,prod 2 x y.neg i j s t,rfl⟩,right,⟨_,prod 4 y x.neg u v f m,rfl⟩,
        both,prod 6 left right o r k d,all.neg,⟨_,prod 8 guard both.neg l z n e,rfl⟩,rfl⟩
  | close =>
    obtain ⟨i,j,s,t,x,y,z⟩ := h
    exact .loop (p := p) (q := q) (z := σ 4) (s := σ 5) (u := σ 6) (v := σ 7)
      (prod 8 (p.pull (B).tl) q i j s t) x y z

end Hstar.Observation.Completion.Reflection.Loop.Clauses
