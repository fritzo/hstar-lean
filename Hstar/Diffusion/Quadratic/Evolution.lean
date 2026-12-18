module

public import Hstar.Diffusion.Quadratic.Operator
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalized finite-time evolution
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X Y : Type}

def evolve (G : Grammar A B) (M : Algebra A B X) : ℕ → Law X
  | 0 => reset G M
  | n + 1 => step G M (evolve G M n)

/-- Total mass is one at every finite time. -/
theorem evolve_total (G : Grammar A B) (M : Algebra A B X) (n : ℕ) :
    HasSum (evolve G M n).mass 1 := by
  obtain ⟨s, hs⟩ := (evolve G M n).total
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2
    ⟨s, fun t ht => (hs t ht).symm⟩)

end Hstar.Diffusion.Quadratic
