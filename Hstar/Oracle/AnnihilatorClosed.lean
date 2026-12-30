module

public import Hstar.Oracle.AnnihilatorClauses
public import Hstar.Oracle.MixedNative
import Hstar.Oracle.CounitModel
import Hstar.Oracle.PolarReplay
import Hstar.Oracle.AnnihilatorModel
import Hstar.Oracle.AnnihilatorReplay
import Hstar.Oracle.PolarModel

/-! # Model of the fourteen clauses with zero tests
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open LocalData (evaluate)
open Exchange (meaning validOrbit reads)
open UnaryHorn (Closed)
open Delta (alphabet)
local notation "ev" => evaluate validOrbit
local notation "h" => fun (_ : Unit) z => meaning (ev z)

theorem closed : Closed rules (h) := by
  intro c i ρ
  rcases List.mem_cons.mp i with rfl | i
  · rw [Double.separation_step,reads]
    exact Double.apart validOrbit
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

end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
