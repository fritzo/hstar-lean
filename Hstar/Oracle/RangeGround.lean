module

public import Hstar.Oracle.RangeRules
public import Hstar.Oracle.FlatGround

/-! # Range-restricted substitution preserves every ground theorem
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Range
open Reflection.Finite (Alphabet)
open Loop.Ground (Pairs Decoder scott scott_decoder setup conversion reduction equations)
open LocalData (tags term)
open Power (Ctx Env)

def theory (a : Alphabet) (op : Term) (d : Pairs) : UnaryHorn.Library Unit :=
  ⟨equations d,rules a op⟩

variable {a : Alphabet} {op : Term} {d : Pairs} {Γ : Ctx}

theorem all_keys (u : Decoder a d) (x : Term) :
    (theory a op d).Derives () x ↔ (Ground.theory a op d).Derives () x := by
  let z := setup a d
  have t := UnaryHorn.proof_iff (P := Unit) (a := tags z) (conversion u)
  refine (t (rules z op) () x).trans (Iff.trans ?_ (t (Raw.rules z op) () x).symm)
  unfold UnaryHorn.Least
  exact forall_congr' fun _ => imp_congr_left (closed_iff (reduction u).computes)

def standard := theory scott .j []

theorem length : standard.equalities.length = 8 ∧ standard.clauses.length = 14 :=
  ⟨rfl,rfl⟩

theorem standard_iff (x : Term) :
    standard.Derives () x ↔ Ground.standard.Derives () x :=
  all_keys scott_decoder x

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := standard.Derives () (Spell.target scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [standard_iff]
  exact Ground.arithmetic p

end Range

end Flat

end Hstar.Observation.Completion.Reflection
