module

public import Hstar.Oracle.CounitClauses
public import Hstar.Oracle.DiagonalPrinciple

/-! # The separation law and the double orthogonal of every query
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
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
  let m := atom (bin (c boxed) H x) x
  let y := dot q (put H (dot (dot T (dot T T)) T))
  let all (u : Expr ℕ) := deny (neg u)
  let zero u w := atom (sub u w) (c .k ▹ c .bottom)
  let p := all (imp (all (imp y (zero x H))) (zero H x))
  deny (all (put (imp m p) (imp p m)))

def separation : Clause Unit :=
  let x := dot H T
  let y := dot T T
  let look u := bin (c .b) H (dot (c .box) u)
  conclude [] (put (atom (look x) (look y)) (neg (atom x y)))
    (atom (sub H (c .k ▹ c .top)) (sub H (c .k ▹ c .bottom)))

def collectRule : Clause Unit :=
  conclude [ok (v 0)] (request (v 0)) Raw.failure

def rule : Label → Clause Unit
  | .collect => collectRule
  | l => Rejection.rule l

def rules := separation :: labels.map rule

theorem same {l : Label} (e : l ≠ .collect) : rule l = Rejection.rule l :=
  by cases l <;> first | rfl | exact (e rfl).elim

theorem length : rules.length = 14 := rfl

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

end Double

end Flat

end Hstar.Observation.Completion.Reflection
