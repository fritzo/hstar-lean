module

public import Hstar.Oracle.FixRespectClause
public import Hstar.Oracle.LoopDirectBounds
public import Hstar.Oracle.LoopStream
public import Hstar.Oracle.RankFoldReader

/-! # Replacing the thirteenth clause by a single fixed point premise
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Seeded.Clauses (Label labels)
open Reflection.Finite (Alphabet)
variable (observer reader w : Term)

def rule : Label → UnaryHorn.Clause Unit
  | .close => clause 2
  | l => Loop.Direct.rule ⟨observer,.identity⟩ reader w l

def rules := labels.map (rule observer reader w)

theorem shared (b : Loop.Base) :
    rules b.observer reader w = (Loop.Direct.rules b reader w).take 12 ++ [clause 2] := rfl

theorem length : (rules observer reader w).length = 13 := rfl

theorem single (n : ℕ) :
    (clause n).inputs.length = 1 ∧ (clause n).profile (4,0) := ⟨rfl,rfl,rfl,rfl⟩

theorem profile :
    List.Forall₂ UnaryHorn.Clause.profile (rules observer reader w)
      [(2,1),(3,0),(5,0),(4,2),(4,2),(6,2),(4,2),(4,2),(1,0),(0,0),(2,1),(2,1),(4,0)] := by
  iterate 13 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

theorem bounds {c : UnaryHorn.Clause Unit} (h : c ∈ rules observer reader w) :
    c.boundedBy 6 = true ∧ c.equations ≤ 2 := by
  have m : (rules observer reader w).all (fun x => x.boundedBy 6 && decide (x.equations ≤ 2)) :=
    rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m c h

def clauses (a : Alphabet) (w : Term) :=
  rules (Loop.stream a).observer (RankFold.reader a) w

end Hstar.Observation.Completion.Reflection.FixRespect
