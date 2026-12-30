module

public import Hstar.Oracle.LoopRule
public import Hstar.Oracle.RankFoldReader

/-! # A unary theory with a rank-zero membership test and an orbit rule
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open RankFold Sequent LocalData Board
open Board.Unary (key)
open Reflection.Finite (Alphabet Program)
def Base.accept (b : Base) (a : Alphabet) (n : Program (tags a)) :=
  ∃ x, Finite.ap (term a b.observer) x = Finite.ap (term a (.app .c .identity)) x ∧
    n = Finite.ap (term a (RankFold.reader a)) x

variable (b : Base) (a : Alphabet) (w : Term)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "F" => Entry.key (send (absurdQ (Program (tags a))))
local notation "I" => Shallow.Basis.i (Sequent.basis (Program (tags a)))
variable (accept : Program (tags a) → Prop)

def Check (q z : Entry (tags a)) :=
  let u := send (Cell.mk 0 (term a w) : Cell U)
  let v := q.pull ((B).lift (B).tl)
  ∃ l, Imp accept u v l ∧ ∃ r, Imp accept v u r ∧
    ∃ t, RankFold.Product accept l r t ∧ All accept (send (b.guard a)) t z

inductive Proof : U → Prop where
  | refl (p : Entry (tags a)) : Marked accept p.index → Proof (tuple p.key p.key)
  | trans {x y z} : Proof (tuple x y) → Proof (tuple y z) → Proof (tuple x z)
  | pull {p q : Entry (tags a)} : Proof (tuple p.key q.key) → ∀ x,
      Proof (tuple (p.pull x).key (q.pull x).key)
  | left {p q v : Entry (tags a)} : RankFold.Product accept p q v → Proof (tuple v.key p.key)
  | right {p q v : Entry (tags a)} : RankFold.Product accept p q v → Proof (tuple v.key q.key)
  | pair {p q u w : Entry (tags a)} : RankFold.Product accept q u w →
      Proof (tuple p.key q.key) → Proof (tuple p.key u.key) → Proof (tuple p.key w.key)
  | intro {p w : Entry (tags a)} {m x} : RankFold.Product accept (p.pull (B).tl) (demand m x) w →
      Proof (tuple w.key F) → Proof (tuple p.key (succKey m x))
  | elim {p w : Entry (tags a)} {m x} : RankFold.Product accept (p.pull (B).tl) (demand m x) w →
      Proof (tuple p.key (succKey m x)) → Proof (tuple w.key F)
  | equation (x : U) : Proof (key (Cell.neg (Cell.neg ⟨0,x⟩)) ⟨0,x⟩)
  | identity : Proof (key (absurdQ U).neg (Cell.eq I I))
  | replace {p v : Entry (tags a)} :
      RankFold.Product accept (send (Cell.eq (Sequent.fst U) (Sequent.snd U))) (p.pull (keep (Sequent.snd U))) v →
      Proof (tuple v.key (p.pull (keep (Sequent.fst U))).key)
  | collect {q v : Entry (tags a)} : Check b a w accept q v → Proof (tuple (denial v).key F)
  | loop {p q t : Entry (tags a)} {z s u v : U} :
      RankFold.Product accept (p.pull (B).tl) q t →
      Proof (tuple p.key (q.pull (beginAt a z)).key) →
      Proof (tuple t.key (q.pull (forward a s)).key) →
      Proof (tuple t.key (send (Cell.eq (call a u) (call a v))).key) →
      Proof (tuple p.key (send (Cell.eq (b.observe a z s u) (b.observe a z s v))).key)

def Derives (p q : Cell U) := Proof b a w (b.accept a) (key p q)

end Loop

end Hstar.Observation.Completion.Reflection
