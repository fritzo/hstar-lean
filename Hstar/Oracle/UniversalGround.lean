module

import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.UniversalClauses
import Hstar.Oracle.FlatGround
import Hstar.Oracle.FlatTruth
import Hstar.Oracle.UniversalRead

/-! # Full source arithmetic from fourteen carrier-independent unary rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal
open Power (Ctx Env)
open Loop.Ground (scott scott_valid scott_decoder setup conversion equations)
open Delta (alphabet code red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem length : theory.equalities.length = 8 ∧ theory.clauses.length = 14 :=
  ⟨rfl,rfl⟩

theorem meaning (x : Term) : theory.Derives () x ↔
    UnaryHorn.Least rules () (a := LocalData.tags alphabet) (code x) :=
  UnaryHorn.proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) rules () x

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := theory.Derives () (Spell.target scott boxed p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [Ground.target_setup (d := []),meaning]
  have k := Spell.target_eq (a := alphabet) (op := boxed) p.encode
  have j : code (Spell.target (setup scott []) boxed p.encode) = _ := k
  rw [j,least_iff]
  have h := Loop.Ground.valid scott_valid scott_decoder
  have v : Loop.Represents alphabet boxed := Loop.boxed h
  exact ⟨fun i _ c => (recover c).compile red i.compile,
    fun i => source_truth h v p (i _ (model h))⟩

end Universal

end Flat

end Hstar.Observation.Completion.Reflection
