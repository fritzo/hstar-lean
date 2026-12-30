module

public import Hstar.Oracle.SeededClauses

/-! # Four grid clauses and thirteen proof clauses -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Clauses
open UnaryHorn (Clause)
open Formal (first second pointwise)
open DataTerms (curry)

inductive Predicate where
  | grid | proof
  deriving Repr, DecidableEq

local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app
local infixr:60 " ◆ " => Term.comp
local notation "O" => c Term.identity

def ascend (x : E) := c .b ▹ x

def lift (f : E) :=
  let x := c (pointwise (first ◆ first) (first ◆ second))
  let y := c (pointwise (second ◆ first) (second ◆ second))
  c curry ▹ (c curry ▹ bin f x y)

def row (x y u w r b s t : E) :=
  put (put x y) (put u (put w (put r (put b (put s t)))))

def start : Clause Predicate :=
  ⟨[],.grid,row O O O O O (c Merge.promoteBase) (c Merge.zero) (c Merge.one)⟩

def both : Clause Predicate :=
  ⟨[.fact .grid (row (v 0) (v 0) O O (v 0) (v 1) (v 2) (v 3))],.grid,
    row (mark (v 0)) (mark (v 0)) O O (mark (v 0)) (ascend (v 1)) (v 3) (lift (lift (v 2)))⟩

def left : Clause Predicate :=
  ⟨[.fact .grid (row (v 0) (v 1) O (v 2) (v 0) (v 3) (v 4) (v 5))],.grid,
    row (mark (v 0)) (v 1) O (dot (v 3) (v 2)) (mark (v 0))
      (ascend (v 3)) (v 5) (lift (lift (v 4)))⟩

def right : Clause Predicate :=
  ⟨[.fact .grid (row (v 1) (v 0) (v 2) O (v 0) (v 3) (v 4) (v 5))],.grid,
    row (v 1) (mark (v 0)) (dot (v 3) (v 2)) O (mark (v 0))
      (ascend (v 3)) (v 5) (lift (lift (v 4)))⟩

def byGrid : Builder Predicate where
  proof := .proof
  check x := [.fact .grid (put (put x x) (v 2))]
  width := 6
  combine n p q :=
    let g := row p.1 q.1 (v n) (v (n + 1)) (v (n + 2)) (v (n + 3)) (v (n + 4)) (v (n + 5))
    let f := arrange (v n) (v (n + 1)) (v (n + 4))
    ([.fact .grid g],(v (n + 2),bin f p.2 q.2))

def rules (observer normalizer : Term) :=
  [start,both,left,right] ++ logic byGrid observer normalizer

theorem length (o n : Term) : (rules o n).length = 17 := rfl

end Hstar.Observation.Completion.Reflection.Seeded.Clauses
