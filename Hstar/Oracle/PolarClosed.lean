module

public import Hstar.Oracle.PolarClauses
public import Hstar.Oracle.MixedNative
import Hstar.Oracle.CounitModel
import Hstar.Oracle.PolarModel
import Hstar.Oracle.PolarReplay

/-! # Model of the fourteen clauses with orthogonality
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
open LocalData (evaluate)
open Exchange (meaning validOrbit reads)
open UnaryHorn (Closed)
open Delta (alphabet)
local notation "ev" => evaluate validOrbit
local notation "h" => fun (_ : Unit) z => meaning (ev z)

theorem closed : Closed rules (h) := by
  intro c i ρ
  rcases List.mem_cons.mp i with rfl | i
  · rw [separation_step,reads]
    exact apart validOrbit
  obtain ⟨l,u,rfl⟩ := List.mem_map.mp i
  by_cases e : l = .collect
  · subst l
    have m : Sets alphabet (Raw.relation (a := alphabet) (h)) := by
      rw [reads]
      exact sets validOrbit
    change collectRule.Step (h) ρ
    rw [step]
    exact m (ρ 0)
  rw [same e]
  exact Rejection.model _ (List.mem_map_of_mem u) ρ

end Double

end Flat

end Hstar.Observation.Completion.Reflection
