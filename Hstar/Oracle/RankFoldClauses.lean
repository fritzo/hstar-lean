module

public import Hstar.Oracle.SeededClauses
public import Hstar.Oracle.RankFoldPrograms

/-! # Horn clauses with rank computations by iteration

One list uses two clauses for an auxiliary unary predicate. The other
uses a program equation and a finite reader, leaving one predicate.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold.Clauses
open UnaryHorn (Clause Premise)
open Seeded.Clauses (Builder arrange bin logic)
open Formal (first second)

local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app

def index (x : E) := x ▹ c .k ▹ c .identity
def minus (x y : E) := y ▹ c prior ▹ x
def higher (x y : E) := minus x y ▹ c next ▹ y
def combine (x : E) := c first ▹ (x ▹ c advance ▹ c adjacent)

def pad (x k : E) :=
  let b := x ▹ c .b ▹ c Merge.promoteBase
  c second ▹ (k ▹ c raise ▹ (c .pair ▹ b ▹ c .identity))

def conjunction (x y : E) :=
  arrange (pad x (minus y x)) (pad y (minus x y)) (combine (higher x y))

inductive Reader (P : Type) where
  | count (predicate : P)
  | data (observer reader : Term)

variable {P : Type}

def Reader.check (x : E) : Reader P → Premise P
  | .count k => .fact k x
  | .data o _ => .eq (c o ▹ x) (c (.app .c .identity) ▹ x)

def Reader.value (x : E) : Reader P → E
  | .count _ => x
  | .data _ r => c r ▹ x

/-- One ordinary program variable supplies each iterator. -/
def byIteration (proof : P) (g : Reader P) : Builder P where
  proof := proof
  check x := [g.check (v 2),.eq x (index (g.value (v 2)))]
  width := 2
  combine i p q :=
    let x := v i
    let y := v (i + 1)
    let m := g.value x
    let n := g.value y
    ([g.check x,g.check y,.eq p.1 (index m),.eq q.1 (index n)],
      (index (higher m n),bin (conjunction m n) p.2 q.2))

inductive Predicate where
  | count | proof
  deriving Repr, DecidableEq

def counted (observer normalizer : Term) : List (Clause Predicate) :=
  [⟨[],.count,c start⟩, ⟨[.fact .count (v 0)],.count,c next ▹ v 0⟩] ++
    logic (byIteration .proof (.count .count)) observer normalizer

def guarded (observer normalizer reader : Term) : List (Clause Unit) :=
  logic (byIteration () (.data observer reader)) observer normalizer

theorem lengths (o n r : Term) :
    (counted o n).length = 15 ∧ (guarded o n r).length = 13 := ⟨rfl,rfl⟩

end Hstar.Observation.Completion.Reflection.RankFold.Clauses
