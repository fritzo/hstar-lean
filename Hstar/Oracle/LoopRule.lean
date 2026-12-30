module

public import Hstar.Oracle.LocalSyntax

/-! # An invariant rule for comparing callbacks along an orbit
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Sequent LocalData
open Reflection.Finite (Alphabet Program)
structure Base where
  observer : Term
  scan : Term

variable (b : Base)
variable (a : Alphabet)
local notation "U" => Program (tags a)
local notation "B" => Sequent.basis (Program (tags a))
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "Q" => Cell (Program (tags a))

def beginAt (z : U) := (B).plug ((B).ap (B).k z)
def forward (s : U) := (B).push ((B).dot s hd) tl
def call (u : U) := (B).sub ((B).dot u tl) hd
def Base.reader (b : Base) (a : Alphabet) (z s : Program (tags a)) :=
  Finite.ap (Finite.ap (term a b.scan) z) s

def Base.observe (b : Base) (a : Alphabet) (z s u : Program (tags a)) :=
  Finite.dot (b.reader a z s) u

def Base.guard (b : Base) (a : Alphabet) :=
  Cell.eq (term a b.observer : Program (tags a)) (term a (.app .c .identity))

def Invariant (r : Q → Q → Prop) := ∀ (p q : Q) (z s u v : U),
  let h := (p.pull tl).meet q
  r p (q.pull (beginAt a z)) →
  r h (q.pull (forward a s)) →
  r h (Cell.eq (call a u) (call a v)) →
  r p (Cell.eq (b.observe a z s u) (b.observe a z s v))

def matchSet (w : Term) (q : Q) :=
  let test : Q := ⟨0,term a w⟩
  bound (b.guard a) (iffQuery test (q.pull ((B).lift tl)))

def Collects (w : Term) (r : Q → Q → Prop) := ∀ q, Covers r (matchSet b a w q)

end Loop

end Hstar.Observation.Completion.Reflection
