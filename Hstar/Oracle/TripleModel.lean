module

public import Hstar.Oracle.MixedNative
import Hstar.Oracle.ParametricModel
import Hstar.Oracle.UniformRead
public import Hstar.Oracle.TripleClauses
import Hstar.Oracle.PairInduction

/-! # Interpretation of substitution on the whole proof key
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Pairs
open LocalData (evaluate evaluateDot tags)
open Exchange (meaning validOrbit reads)
open Loop.Ground (conversion scott_decoder)
open Delta (alphabet code)
open Shallow.Basis (concrete)
open UnaryHorn (Closed)
open PointBasis (fork)
local notation "ev" => evaluate validOrbit
local notation "h" => fun (_ : Unit) z => meaning (ev z)
local notation "comp" => Shallow.Basis.dot (basis (LocalData.Syntax alphabet))

theorem pull_sound (x y : Delta.Program) (i : meaning (ev x)) :
    meaning (ev (comp x y)) := by
  obtain ⟨p,q,e,j⟩ := i
  rw [evaluateDot,e]
  change meaning (concrete.dot (concrete.push p q) (ev y))
  rw [concrete.push_dot]
  exact ⟨_,_,rfl,j.pull _⟩

theorem model : Closed rules (h) := by
  have m : Uniform.Core alphabet (Raw.relation (h)) := by
    rw [reads]
    exact Uniform.model validOrbit
  intro c i ρ
  obtain ⟨l,u,rfl⟩ := List.mem_map.mp i
  by_cases e : l = .pull
  · subst l
    exact fun j => pull_sound (ρ 0) (fork (ρ 1) (ρ 2)) j.1
  by_cases f : l = .fixed
  · subst l
    exact of_plain m.fixed (ρ 0) (ρ 1)
  rw [same e f]
  exact (Uniform.closed_iff.mpr m) _ (List.mem_map_of_mem u) _

end Pairs

end Flat

end Hstar.Observation.Completion.Reflection
