module

public import Hstar.Oracle.LoopRule
public import Hstar.Oracle.RankFoldClauses

/-! # Thirteen unary clauses with an orbit invariant

The first eleven clauses are shared with the iterator presentation.
Comprehension takes a closed membership test. The last clause compares
two callbacks under a common invariant.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Clauses
open UnaryHorn (Clause)
open Seeded.Clauses (Label labels key entry put dot sub mark neg deny pull eqn domain seq conclude)
open Formal (first second)

local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local infixl:70 " ▹ " => Expr.app

variable (b : Base) (reader w : Term)

def builder := RankFold.Clauses.byIteration () (.data b.observer reader)

def collect : Clause Unit :=
  let d := builder b reader
  let x := (c .identity,c w)
  let y := pull (entry 0) (put H (dot T T))
  let (g,l) := d.combine 2 x (neg y)
  let (h,r) := d.combine 4 y (neg x)
  let (i,t) := d.combine 6 (neg l) (neg r)
  let (j,u) := d.combine 8 (pull (domain b.observer) H) (neg t)
  let z := deny (neg (neg u))
  conclude d (g ++ h ++ i ++ j) (key (deny z)) (key Seeded.Clauses.absurd)

/-- Variables 0 to 3 supply the context and invariant. Variables 4 to
7 are the seed, step and callbacks. Variables 8 and 9 supply the two
iterators for the conjunction used by both inductive premises. -/
def loop : Clause Unit :=
  let d := builder b reader
  let p := entry 0
  let q := entry 2
  let (g,t) := d.combine 8 (pull p T) q
  let init := put (mark (v 4)) (c .identity)
  let step := put (dot (v 5) H) T
  let call (u : E) := sub (dot u T) H
  let scan := c b.scan ▹ v 4 ▹ v 5
  conclude d (g ++ [
    seq d (key p) (key (pull q init)),
    seq d (key t) (key (pull q step)),
    seq d (key t) (key (eqn (call (v 6)) (call (v 7))))])
    (key p) (key (eqn (dot scan (v 6)) (dot scan (v 7))))

def rule : Label → Clause Unit
  | .collect => collect b reader w
  | .close => loop b reader
  | l => Seeded.Clauses.rule (builder b reader) b.observer w l

def rules := labels.map (rule b reader w)

theorem length : (rules b reader w).length = 13 := rfl

theorem shared (normalizer : Term) :
    (rules b reader w).take 11 =
      (RankFold.Clauses.guarded b.observer normalizer reader).take 11 := rfl

end Hstar.Observation.Completion.Reflection.Loop.Clauses
