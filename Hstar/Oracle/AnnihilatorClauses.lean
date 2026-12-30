module

public import Hstar.Oracle.PolarClauses

/-! # A unary comprehension clause with membership by a single application
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open Raw (Label restricted ok conclude atom deny imp neg)
open Rejection (labels)
open UnaryHorn (Clause)
open Seeded.Clauses (dot put bin sub)
open Formal (first second)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local infixl:70 " ▹ " => Expr.app

def request (q : Expr ℕ) :=
  let x := dot H T
  let y := dot q (put H (dot (dot T T) T))
  let all (u : Expr ℕ) := deny (neg u)
  let zero := atom (sub x H) (c .k ▹ c .bottom)
  let p := all (imp y zero)
  deny (all (put (imp zero p) (imp p zero)))

def collectRule : Clause Unit :=
  conclude [ok (v 0)] (request (v 0)) Raw.failure

def rule : Label → Clause Unit
  | .collect => collectRule
  | l => Rejection.rule l

def rules := Double.separation :: labels.map rule

theorem same {l : Label} (e : l ≠ .collect) : rule l = Rejection.rule l :=
  by cases l <;> first | rfl | exact (e rfl).elim

theorem length : rules.length = 14 := rfl

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
