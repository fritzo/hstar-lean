module

public import Hstar.Oracle.BoundUniversal
public import Hstar.Oracle.UniversalGround

/-! # Range restriction preserves every ground theorem of the universal rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal.Bound
open Power (Ctx Env)
open Loop.Ground (scott scott_decoder conversion equations)
open Delta (alphabet red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem length : theory.equalities.length = 8 ∧ theory.clauses.length = 14 :=
  ⟨rfl,rfl⟩

theorem all_keys (x : Term) :
    theory.Derives () x ↔ Universal.theory.Derives () x := by
  let t := UnaryHorn.proof_iff (P := Unit) (a := LocalData.tags alphabet) (conversion scott_decoder)
  refine (t rules () x).trans (Iff.trans ?_ (Universal.meaning x).symm)
  unfold UnaryHorn.Least
  exact forall_congr' fun _ => imp_congr_left (closed_iff red.computes)

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := theory.Derives () (Spell.target scott boxed p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [all_keys]
  exact Universal.arithmetic p

end Universal.Bound

end Flat

end Hstar.Observation.Completion.Reflection
