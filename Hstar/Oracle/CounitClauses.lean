module

public import Hstar.Oracle.TripleClauses

/-! # Thirteen positive clauses with rejection by contradiction
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Rejection
open Raw (Label seq ok conclude deny restricted)
open UnaryHorn (Clause)
open Seeded.Clauses (dot put)
open Formal (first second)
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)

def counit : Clause Unit :=
  let q := v 0
  let l := dot (deny q) (c second)
  let k := dot q (put (c first) (c second))
  conclude [ok q] (put l k) Raw.failure

def rule : Label → Clause Unit
  | .elim => counit
  | l => Pairs.rule l

def labels : List Label := Raw.labels.erase .form
def rules := labels.map rule

theorem same {l : Label} (e : l ≠ .elim) : rule l = Pairs.rule l :=
  by cases l <;> first | rfl | exact (e rfl).elim

theorem listed {l : Label} (e : l ≠ .form) : l ∈ labels :=
  by cases l <;> first | decide | exact (e rfl).elim

theorem length : rules.length = 13 := rfl

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 3 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 3 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

end Rejection

end Flat

end Hstar.Observation.Completion.Reflection
