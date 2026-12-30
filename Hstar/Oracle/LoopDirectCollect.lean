module

public import Hstar.Oracle.LoopDirectRead

/-! # Replaying comprehension from its canonical input rank -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open Reflection.Finite (Alphabet Program)
open LocalData (tags term)
open RankFold (Count Computes Product)
open Board
open Seeded.Clauses (Label labels)
variable {b : Base} {a : Alphabet} {w : Term}
local notation "U" => Program (tags a)
local notation "Q" => Sequent.Cell (Program (tags a))
local notation "B" => Sequent.basis (Program (tags a))

def assign (xs : List U) (i : ℕ) := xs[i]?.getD (origin (tags a))

variable {holds : Unit → Program (tags a) → Prop} (d : UnaryHorn.Closed (clauses b a w) holds)
include d in
theorem fire (l : Label) (xs : List U) :
    (rule b (RankFold.reader a) w l).Step holds (assign xs) :=
  d _ (List.mem_map_of_mem (show l ∈ labels by cases l <;> decide)) _

variable (c : Computes (tags a)) (v : (tags a).Valid)
include c v

private theorem result {x y : Q} {t : Entry (tags a)}
    (h : Product Count (send x) (send y) t) : t = send (x.meet y) :=
  Unary.productRead v ((RankFold.product_iff c v ..).mp h)

private theorem recover {q t : Entry (tags a)} (e : Check b a w Count q t) :
    ∃ x : Q, t = send (matchSet b a w x) := by
  obtain ⟨_,⟨_,l,rfl⟩,_,⟨_,r,rfl⟩,_,j,_,⟨_,k,rfl⟩,rfl⟩ := e
  have g : q.Good := (Unary.inputs v ((RankFold.product_iff c v ..).mp r)).1
  obtain ⟨z,rfl⟩ := Entry.read g
  let x : Q := ⟨0,term a w⟩
  let y := z.pull ((B).lift (B).tl)
  obtain rfl := result c v (x := x) (y := y.neg) l
  obtain rfl := result c v (x := y) (y := x.neg) r
  obtain rfl := result c v (x := Sequent.arrow x y) (y := Sequent.arrow y x) j
  obtain rfl := result c v (x := (b.guard a).pull (B).hd) (y := (Sequent.iffQuery x y).neg) k
  exact ⟨z,rfl⟩

include d in
theorem replay_collect (u : ∀ {m}, Count m → b.accept a m)
    {q t : Entry (tags a)} (e : Check b a w Count q t) :
    holds () (tuple (denial t).key (send (Sequent.absurdQ U)).key) := by
  obtain ⟨p,rfl⟩ := recover c v e
  obtain ⟨x,h,k⟩ := u (RankFold.count _ p.rank)
  let σ := assign (a := a) [x,p.body]
  have l : UnaryHorn.read σ (key (rejection b w (input (RankFold.reader a) 0))) =
      (denial (send (matchSet b a w p))).key := rejection_key c b w σ p.rank k.symm
  rw [← l]
  exact fire d .collect [x,p.body] h

end Hstar.Observation.Completion.Reflection.Loop.Direct
