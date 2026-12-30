module

import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.AnnihilatorTarget
public import Hstar.Oracle.AnnihilatorClauses
import Hstar.Oracle.AnnihilatorReplay

/-! # Ground derivations for arithmetic by universal vanishing
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open Power (Ctx)
open Loop.Ground (scott scott_decoder setup conversion equations)
open Delta (alphabet code red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem source {p : Power.Source.Formula Γ} (i : Power.Source.Proof [] p) :
    theory.Derives () (Literal.target Delta.alphabet p.encode) := by
  apply (UnaryHorn.proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) rules () _).mpr
  have j : code (Literal.target alphabet p.encode) = _ :=
    Literal.target_eq alphabet p.encode
  change UnaryHorn.Least rules () (code _)
  rw [j]
  intro h d
  exact compile (read d red.computes) i.compile

end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
