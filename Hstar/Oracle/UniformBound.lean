module

public import Hstar.Oracle.BoundUniversal
public import Hstar.Oracle.UniformGround
import Hstar.Oracle.UniformRead

/-! # Range-restricted rules for parametric comprehension
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform.Bound
open Raw (Label labels restricted)
open UnaryHorn (Clause Closed)
open RankFold (Computes)
open LocalData (tags)
open Reflection.Finite (Alphabet Program)
open PointBasis (fork)
open Universal.Bound (pull seeds_of pullback)
variable {a : Alphabet} {h : Unit → Program (tags a) → Prop}

def rule : Label → Clause Unit
  | .pull => pull
  | l => Uniform.rule l

def rules := labels.map rule

theorem bounds {k : Clause Unit} (i : k ∈ rules) :
    restricted k = true ∧ k.boundedBy 4 = true ∧ k.equations = 0 ∧ k.inputs.length ≤ 2 := by
  have m : (rules).all (fun x => restricted x && (x.boundedBy 4 &&
    (decide (x.equations = 0) && decide (x.inputs.length ≤ 2)))) := rfl
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp m k i

theorem same {l : Label} (e : l ≠ .pull) :
    rule l = Uniform.rule l := by cases l <;> first | rfl | exact (e rfl).elim


theorem closed_iff (b : Computes (tags a)) : Closed rules h ↔ Closed Uniform.rules h := by
  constructor
  · intro i k e ρ
    obtain ⟨l,t,rfl⟩ := List.mem_map.mp e
    by_cases m : l = .pull
    · subst l
      exact fun j => pullback b (seeds_of rule rfl rfl rfl i) (p := ρ 0) (q := ρ 1) j (ρ 2)
    rw [← same m]
    exact i _ (List.mem_map_of_mem t) _
  intro i k e ρ
  obtain ⟨l,t,rfl⟩ := List.mem_map.mp e
  by_cases m : l = .pull
  · subst l
    exact fun j => (Uniform.closed_iff.mp i).pull (p := ρ 0) (q := ρ 1) j.1 (fork (ρ 2) (ρ 3))
  rw [same m]
  exact i _ (List.mem_map_of_mem t) _

open Power (Ctx Env)
open Loop.Ground (scott scott_decoder conversion equations)
open Delta (alphabet red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem length : theory.equalities.length = 8 ∧ theory.clauses.length = 14 :=
  ⟨rfl,rfl⟩

theorem all_keys (x : Term) :
    theory.Derives () x ↔ Uniform.theory.Derives () x := by
  let t := UnaryHorn.proof_iff (P := Unit) (a := LocalData.tags alphabet) (conversion scott_decoder)
  refine (t rules () x).trans (Iff.trans ?_ (Uniform.meaning x).symm)
  unfold UnaryHorn.Least
  exact forall_congr' fun _ => imp_congr_left (closed_iff red.computes)

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := theory.Derives () (Spell.target scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [all_keys]
  exact Uniform.arithmetic p


end Uniform.Bound

end Flat

end Hstar.Observation.Completion.Reflection
