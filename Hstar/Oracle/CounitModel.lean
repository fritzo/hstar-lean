module

public import Hstar.Oracle.CounitClauses
public import Hstar.Oracle.MixedNative
import Hstar.Oracle.TripleModel

/-! # Soundness of rejection by contradiction on every completed environment
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Rejection
open LocalData (evaluate tags)
open Exchange (meaning validOrbit reads)
open UnaryHorn (Closed)
open Delta (alphabet)
local notation "ev" => evaluate validOrbit
local notation "h" => fun (_ : Unit) z => meaning (ev z)

theorem model : Closed rules (h) := by
  intro c i ρ
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp i
  by_cases e : l = .elim
  · subst l
    have m : Rules (Raw.relation (a := alphabet) (h)) := by
      rw [reads]
      exact sound_rules validOrbit
    exact fun j => (m.fresh _ (ρ 0)).mp (m.form j)
  rw [same e]
  exact Pairs.model _ (List.mem_map_of_mem (Raw.listed l)) ρ

end Rejection

end Flat

end Hstar.Observation.Completion.Reflection
