module

public import Hstar.Oracle.SeededClauseGrid
public import Hstar.Oracle.SeededFused

/-! # The grid and fused proofs satisfy the seventeen clauses -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Clauses
open Reflection.Finite (Alphabet Program)
open Sequent LocalData Board Board.Unary
variable (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "P" => tuple (a := tags a)

def library := rules (observe a) (normal a)

def model : Predicate → U → Prop
  | .grid => Grid P
  | .proof => Fused.Proof a

variable {a} (ρ : ℕ → Program (tags a))

private def atPair (n : ℕ) : Entry (tags a) := ⟨ρ n,ρ (n + 1)⟩

private def combined (n : ℕ) (p q : Entry (tags a)) : Entry (tags a) :=
  ⟨ρ (n + 2),(B).bin (Board.arrange (ρ n) (ρ (n + 1)) (ρ (n + 4))) p.body q.body⟩

private theorem product (n : ℕ) (p q : Entry (tags a))
    (h : Grid P (tuple (tuple p.index q.index)
      (Board.row (ρ n) (ρ (n + 1)) (ρ (n + 2)) (ρ (n + 3)) (ρ (n + 4)) (ρ (n + 5))))) :
    Product P p q (combined ρ n p q) := ⟨_,_,_,_,_,h,rfl⟩

variable (a) in
theorem closed : UnaryHorn.Closed (library a) (model a) := by
  intro c mem σ h
  simp only [library,rules,List.cons_append,List.nil_append,List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|rfl|mem
  · exact Grid.start
  · exact Grid.both (r := σ 0) (b := σ 1) (s := σ 2) (t := σ 3) h
  · exact Grid.first (r := σ 0) (x := σ 1) (q := σ 2) (b := σ 3) (s := σ 4) (t := σ 5) h
  · exact Grid.second (r := σ 0) (x := σ 1) (p := σ 2) (b := σ 3) (s := σ 4) (t := σ 5) h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
  have d := Fused.closed a
  let p := atPair σ 0
  let q := atPair σ 2
  let u := atPair σ 4
  cases l with
  | refl => exact d.refl p ⟨σ 2,h⟩
  | trans => exact d.trans (x := σ 0) (y := σ 1) (z := σ 2) h.1 h.2
  | pull => exact d.pull (p := p) (q := q) h (σ 4)
  | left => exact d.left (product σ 4 p q h)
  | right => exact d.right (product σ 4 p q h)
  | pair => exact d.pair (p := p) (product σ 6 q u h.1) h.2.1 h.2.2
  | intro =>
    exact d.intro (p := p) (m := σ 2) (x := σ 3)
      (product σ 4 (p.pull (B).tl) (demand (σ 2) (σ 3)) h.1) h.2
  | elim =>
    exact d.elim (p := p) (m := σ 2) (x := σ 3)
      (product σ 4 (p.pull (B).tl) (demand (σ 2) (σ 3)) h.1) h.2
  | equation => exact d.equation (σ 0)
  | identity => exact d.identity
  | replace =>
    exact d.replace (p := p) (product σ 2 (send (Cell.eq (Sequent.fst U) (Sequent.snd U)))
      (p.pull (keep (Sequent.snd U))) h)
  | collect =>
    let x := send (Sequent.test (B).hd)
    let y := p.pull ((B).lift (B).tl)
    let l := (combined σ 2 x y.neg).neg
    let r := (combined σ 8 y x.neg).neg
    let w := combined σ 14 l r
    let z := combined σ 20 ((send (guardQ a)).pull (B).hd) w.neg
    exact d.collect (q := p) (v := z.neg.all)
      ⟨l,⟨_,product σ 2 x y.neg h.1,rfl⟩,r,⟨_,product σ 8 y x.neg h.2.1,rfl⟩,
        w,product σ 14 l r h.2.2.1,z.neg,⟨z,product σ 20 ((send (guardQ a)).pull (B).hd) w.neg h.2.2.2,rfl⟩,rfl⟩
  | close =>
    exact Fused.Proof.close (p := p) (f := σ 2) (g := σ 3) (u := σ 4)
      (product σ 5 (p.pull (B).tl) (input a (σ 2)) h.1) h.2.1 h.2.2

end Hstar.Observation.Completion.Reflection.Seeded.Clauses
