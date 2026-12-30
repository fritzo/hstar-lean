module

public import Hstar.Oracle.LoopDirect

/-! # Variable and equation counts for the direct clauses -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace UnaryHorn
variable {P : Type}

def everyVar (p : ℕ → Bool) : Expr ℕ → Bool
  | .var i => p i
  | .const _ => true
  | .app f x => everyVar p f && everyVar p x

def Clause.allVars (c : Clause P) (p : ℕ → Bool) : Bool :=
  everyVar p c.output && c.inputs.all (fun
    | .fact _ x => everyVar p x
    | .eq x y => everyVar p x && everyVar p y)

/-- Check that each variable index is less than `n`. -/
def Clause.boundedBy (c : Clause P) (n : ℕ) := c.allVars (· < n)

def Clause.equations (c : Clause P) : ℕ := c.inputs.countP (fun
  | .fact _ _ => false
  | .eq _ _ => true)

/-- The variable indices are exactly those below the first number.
The second number counts equation premises. -/
def Clause.profile (c : Clause P) (p : ℕ × ℕ) : Prop :=
  c.boundedBy p.1 = true ∧
    (List.range p.1).all (fun i => !c.allVars (· != i)) = true ∧ c.equations = p.2

end UnaryHorn

namespace Loop.Direct
open UnaryHorn (Clause)

variable (b : Base) (reader w : Term)

theorem profile_rules :
    List.Forall₂ Clause.profile (rules b reader w)
      [(2,1),(3,0),(5,0),(4,2),(4,2),(6,2),(4,2),(4,2),(1,0),(0,0),(2,1),(2,1),(8,2)] := by
  iterate 13 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

theorem collect_profile :
    (Clauses.collect b reader w).profile (10,16) ∧ (collect b reader w).profile (2,1) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem bounds {c : Clause Unit} (h : c ∈ rules b reader w) :
    c.boundedBy 8 = true ∧ c.equations ≤ 2 := by
  have m : (rules b reader w).all (fun x => x.boundedBy 8 && decide (x.equations ≤ 2)) :=
    rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m c h

end Loop.Direct
end Hstar.Observation.Completion.Reflection
