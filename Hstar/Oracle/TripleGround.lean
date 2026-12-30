module

import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.LoopArithmetic
public import Hstar.Oracle.TripleClauses
import Hstar.Oracle.FlatGround
import Hstar.Oracle.TripleReplay

/-! # Ground derivations for arithmetic with at most three variables per clause
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Pairs
open Power (Ctx)
open Loop.Ground (scott scott_decoder setup conversion equations)
open Delta (alphabet code red)
variable {Γ : Ctx}

def theory : UnaryHorn.Library Unit := ⟨equations [],rules⟩

theorem source {p : Power.Source.Formula Γ} (i : Power.Source.Proof [] p) :
    theory.Derives () (Spell.target scott .j p.encode) := by
  rw [Ground.target_setup (d := [])]
  apply (UnaryHorn.proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) rules () _).mpr
  have j : code (Spell.target (setup scott []) .j p.encode) = _ :=
    Spell.target_eq (a := alphabet) (op := .j) p.encode
  change UnaryHorn.Least rules () (code _)
  rw [j]
  intro h d
  exact compile (read d red.computes) i.compile

end Pairs

end Flat

end Hstar.Observation.Completion.Reflection
