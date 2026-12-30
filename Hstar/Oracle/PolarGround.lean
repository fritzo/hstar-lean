module

import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.PolarClauses
import Hstar.Oracle.FlatGround
import Hstar.Oracle.PolarReplay

/-! # Ground derivations for arithmetic by biorthogonal closure
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
open Power (Ctx)
open Loop.Ground (scott scott_decoder setup conversion equations)
open Delta (alphabet code red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem source {p : Power.Source.Formula Γ} (i : Power.Source.Proof [] p) :
    theory.Derives () (Spell.target scott boxed p.encode) := by
  rw [Ground.target_setup (d := [])]
  apply (UnaryHorn.proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) rules () _).mpr
  have j : code (Spell.target (setup scott []) boxed p.encode) = _ :=
    Spell.target_eq (a := alphabet) (op := boxed) p.encode
  change UnaryHorn.Least rules () (code _)
  rw [j]
  intro h d
  exact compile (read d red.computes) i.compile

end Double

end Flat

end Hstar.Observation.Completion.Reflection
