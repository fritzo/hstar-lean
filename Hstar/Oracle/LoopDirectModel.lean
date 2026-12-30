module

public import Hstar.Oracle.LoopDirectRead
import Hstar.Oracle.LoopReplay

/-! # Reading the direct clauses when every accepted iterator is canonical -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open Reflection.Finite (Alphabet Program)
open RankFold (Count Computes numeral)
open LocalData (tags)
open Clauses (passes decode)
open Board
variable {b : Base} {a : Alphabet} {r : Program (tags a) → Prop}
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))

def labelled (m x : U) : Entry (tags a) := ⟨RankFold.index m,x⟩
def combined (m n x y : U) : Entry (tags a) :=
  labelled (RankFold.higher m n) ((B).bin (RankFold.conjunction m n) x y)

variable (u : ∀ {m}, Count m → r m)
include u

private theorem product {m n : U} (x y : U) (i : Count m) (j : Count n) :
    RankFold.Product r (labelled m x) (labelled n y) (combined m n x y) :=
  ⟨_,_,u i,u j,rfl,rfl,rfl,rfl⟩

variable (c : Computes (tags a)) (v : ∀ {m}, b.accept a m → Count m)
include c v

private theorem comprehension (w : Term) (σ : ℕ → U) (h : passes b a (σ 0)) :
    Proof b a w r (tuple
      (UnaryHorn.read σ (key (rejection b w (input (RankFold.reader a) 0))))
      (send (Sequent.absurdQ U)).key) := by
  obtain ⟨n,e⟩ := (v (m := decode a (σ 0)) ⟨σ 0,h,rfl⟩).read
  rw [rejection_key c b w σ n e]
  exact .collect (Replay.check (b := b) w c u ⟨n,σ 1⟩)

theorem closed (w : Term) :
    UnaryHorn.Closed (clauses b a w) (fun _ => Proof b a w r) := by
  intro t mem σ h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
  let val (i : ℕ) := decode a (σ i)
  let x := labelled (val 0) (σ 1)
  let y := labelled (val 2) (σ 3)
  let p : Entry (tags a) := ⟨σ 0,σ 1⟩
  let q : Entry (tags a) := ⟨σ 2,σ 3⟩
  have ok (i : ℕ) (e : passes b a (σ i)) : Count (val i) := v ⟨σ i,e,rfl⟩
  cases l with
  | refl => exact .refl x ⟨_,u (ok 0 h),rfl⟩
  | trans => exact .trans (x := σ 0) (y := σ 1) (z := σ 2) h.1 h.2
  | pull => exact .pull (p := p) (q := q) h (σ 4)
  | left => exact .left (product u (σ 1) (σ 3) (ok 0 h.1) (ok 2 h.2))
  | right => exact .right (product u (σ 1) (σ 3) (ok 0 h.1) (ok 2 h.2))
  | pair =>
    obtain ⟨i,j,d,e⟩ := h
    exact .pair (p := p) (product u (σ 3) (σ 5) (ok 2 i) (ok 4 j)) d e
  | intro =>
    obtain ⟨i,j,d⟩ := h
    exact .intro (p := x) (m := y.index) (x := σ 3)
      (product u (x.pull (B).tl).body (demand y.index (σ 3)).body (ok 0 i) (ok 2 j)) d
  | elim =>
    obtain ⟨i,j,d⟩ := h
    exact .elim (p := x) (m := y.index) (x := σ 3)
      (product u (x.pull (B).tl).body (demand y.index (σ 3)).body (ok 0 i) (ok 2 j)) d
  | equation => exact .equation (σ 0)
  | identity => exact .identity
  | replace =>
    let z := send (Sequent.Cell.eq (Sequent.fst U) (Sequent.snd U))
    have e := product u z.body (x.pull (Sequent.keep (Sequent.snd U))).body
      (RankFold.count _ 0) (ok 0 h)
    have j : labelled (numeral (tags a) 0) z.body = z := by
      rw [labelled,RankFold.index_at c]
      rfl
    rw [j] at e
    exact .replace (p := x) e
  | collect => exact comprehension u c v w σ h
  | close =>
    obtain ⟨i,j,d,e,f⟩ := h
    exact .loop (p := x) (q := y) (z := σ 4) (s := σ 5) (u := σ 6) (v := σ 7)
      (product u (x.pull (B).tl).body y.body (ok 0 i) (ok 2 j)) d e f

end Hstar.Observation.Completion.Reflection.Loop.Direct
