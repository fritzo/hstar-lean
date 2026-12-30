module

public import Hstar.Oracle.LoopDirect
public import Hstar.Oracle.LoopClauseModel

/-! # Reading the result of the comprehension clause

Negation and rejection increment the iterator. Conjunction computes
the maximum and uses its inputs to align the two bodies.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open Reflection.Finite (Alphabet Program)
open UnaryHorn (read)
open RankFold (Computes numeral)
open Board (send denial)
open Sequent (Cell)
open LocalData (tags term)
variable {a : Alphabet}
local notation "U" => Program (tags a)
local notation "Q" => Cell (Program (tags a))
local notation "B" => Sequent.basis (Program (tags a))
local notation "E" => Expr ℕ
local notation "Z" => Expr.const (α := ℕ) RankFold.start

def clauses (b : Base) (a : Alphabet) (w : Term) := rules b (RankFold.reader a) w

private def Spells (σ : ℕ → U) (p : E × E) (x : Q) :=
  read σ p.1 = numeral (tags a) x.rank ∧ read σ p.2 = x.body

variable {σ : ℕ → Program (tags a)} {p q : E × E} {x y : Cell (Program (tags a))} (c : Computes (tags a))

private theorem negative (i : Spells σ p x) : Spells σ (neg p) x.neg := by
  change Finite.ap _ (read σ p.1) = _ ∧ Finite.dot _ (read σ p.2) = _
  rw [i.1,i.2]
  exact ⟨rfl,rfl⟩

private theorem denialRead (i : Spells σ p x) :
    Spells σ (deny p) (Sequent.reject x) := by
  change Finite.ap _ (read σ p.1) = _ ∧ Finite.ap _ (read σ p.2) = _
  rw [i.1,i.2]
  exact ⟨rfl,rfl⟩

include c

private theorem together (i : Spells σ p x) (j : Spells σ q y) :
    Spells σ (meet p q) (x.meet y) := by
  change RankFold.higher (read σ p.1) (read σ q.1) = _ ∧
    (B).bin (RankFold.conjunction (read σ p.1) (read σ q.1)) (read σ p.2) (read σ q.2) = _
  rw [i.1,i.2,j.1,j.2,RankFold.higher_at c,RankFold.conjunction_at c]
  exact ⟨rfl,rfl⟩

private theorem arrow (i : Spells σ p x) (j : Spells σ q y) :
    Spells σ (imp p q) (Sequent.arrow x y) :=
  negative (together c i (negative j))

private theorem spelling (h : Spells σ p x) : read σ (key p) = (send x).key := by
  change Board.tuple (RankFold.index (read σ p.1)) (read σ p.2) = _
  rw [h.1,h.2,RankFold.index_at c]
  rfl

theorem rejection_key (b : Base) (w : Term) (σ : ℕ → U) (n : ℕ)
    (e : Clauses.decode a (σ 0) = numeral (tags a) n) :
    read σ (key (rejection b w (input (RankFold.reader a) 0))) =
      (denial (send (matchSet b a w ⟨n,σ 1⟩))).key := by
  let q : Q := ⟨n,σ 1⟩
  let test : Q := ⟨0,term a w⟩
  have i : Spells σ (Z,.const w) test := ⟨rfl,rfl⟩
  have j : Spells σ (pull (input (RankFold.reader a) 0)
      (Seeded.Clauses.put (.const Formal.first)
        (Seeded.Clauses.dot (.const Formal.second) (.const Formal.second))))
      (q.pull ((B).lift (B).tl)) := ⟨e,rfl⟩
  have g : Spells σ (pull (Z,(Seeded.Clauses.domain b.observer).2) (.const Formal.first))
      ((b.guard a).pull (B).hd) := ⟨rfl,rfl⟩
  have m := together c (arrow c i j) (arrow c j i)
  have h : Spells σ (rejection b w (input (RankFold.reader a) 0))
      (Sequent.reject (matchSet b a w q)) :=
    denialRead (denialRead (negative (arrow c g m)))
  exact spelling c h

end Hstar.Observation.Completion.Reflection.Loop.Direct
