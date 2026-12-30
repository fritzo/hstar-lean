module

public import Hstar.Oracle.FlatClauses
public import Hstar.Oracle.LoopDirectBounds

/-! # Exact parameter counts and the exceptional role of substitution
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
namespace Raw
open UnaryHorn (Clause)
open Reflection.Finite (Alphabet)
variable (a : Alphabet) (op : Term)

theorem profiles :
    List.Forall₂ Clause.profile (rules a op)
      [(0,0),(3,0),(3,0),(2,0),(2,0),(3,0),(2,0),(2,0),(1,0),(1,0),(0,0),(1,0),(1,0),(4,0)] := by
  iterate 14 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

theorem bounds {c : Clause Unit} (h : c ∈ rules a op) :
    c.boundedBy 4 = true ∧ c.equations = 0 ∧ c.inputs.length ≤ 2 := by
  have m : (rules a op).all (fun x => x.boundedBy 4 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m c h

def occurs (l : List (UnaryHorn.Premise Unit)) (i : ℕ) :=
  l.any fun
    | .fact _ p => !UnaryHorn.everyVar (· != i) p
    | .eq x y => !(UnaryHorn.everyVar (· != i) x && UnaryHorn.everyVar (· != i) y)

/-- Every variable of the conclusion occurs in a premise. -/
def restricted (c : Clause Unit) := UnaryHorn.everyVar (occurs c.inputs) c.output

theorem restricted_iff (l : Label) :
    restricted (rule (Loop.stream a).observer op l) = true ↔ l ≠ .pull := by
  cases l <;> first | exact ⟨fun _ h => (by cases h),fun _ => rfl⟩
                    | exact ⟨fun h => (by cases h),fun h => (h rfl).elim⟩

end Raw

end Flat

end Hstar.Observation.Completion.Reflection
