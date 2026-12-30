module

public import Hstar.Oracle.UniformClauses
public import Hstar.Oracle.FlatBounds
public import Hstar.Oracle.PointBasis

/-! # Range-restricted rules on at most three variables
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Pairs
open Raw (Label labels restricted seq conclude atom deny neg)
open UnaryHorn (Clause)
open Seeded.Clauses (dot put sub)
open Formal (first second)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local infixl:70 " ▹ " => Expr.app

def fixed : Clause Unit :=
  let l := dot H H
  let r := dot T H
  let call (x : Expr ℕ) := sub T (dot x H)
  let q := neg (atom (call l) (call r))
  let t := deny (put (dot (v 0) H) q)
  let y := c .leastFixedPoint ▹ v 1
  conclude [seq t (dot t (v 1))] (v 0) (atom (dot y l) (dot y r))

def pull : Clause Unit :=
  let check := seq (deny Raw.failure) (put (atom (v 1) (v 1)) (atom (v 2) (v 2)))
  let t := v 1 ▹ v 2 ▹ c PointBasis.seed
  ⟨[.fact () (v 0),check],(),dot (v 0) t⟩

def rule : Label → Clause Unit
  | .pull => pull
  | .fixed => fixed
  | l => Uniform.rule l

def rules := labels.map rule

theorem same {l : Label} (e : l ≠ .pull) (f : l ≠ .fixed) :
    rule l = Uniform.rule l := by cases l <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim

theorem profile :
    List.Forall₂ Clause.profile rules
      [(0,0),(3,0),(3,0),(2,0),(2,0),(3,0),(2,0),(2,0),(1,0),(1,0),(0,0),(1,0),(1,0),(2,0)] := by
  iterate 14 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i
end Pairs

end Flat

end Hstar.Observation.Completion.Reflection
