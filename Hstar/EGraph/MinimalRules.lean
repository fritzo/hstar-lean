module

public import Hstar.EGraph.LibraryCost
public import Hstar.EGraph.StorageExample

/-!
# Exact rule requirements for two application workloads
-/

@[expose] public section
namespace Hstar.EGraph.Horn.Example

open Compression

theorem full_core {rs : Library} (sub : rs ⊆ base ∪ etaRules) :
    Fits 3 children full rs ↔ etaRules ⊆ rs := by
  have ok : Fits 3 children full etaRules := by
    unfold Fits
    rw [full_optimal]
    decide +kernel
  apply least_core (Finset.Subset.refl full) eta_sound ok _ sub
  intro r hr
  simp only [etaRules, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> decide +kernel

theorem sparse_empty : Fits 3 children sparse ∅ := by
  unfold Fits
  rw [sparse_optimal]
  decide +kernel

theorem minimum_cost (price : Rule → Nat) {rs : Library}
    (sub : rs ⊆ base ∪ etaRules) (ok : Fits 3 children full rs) :
    Horn.cost price etaRules ≤ Horn.cost price rs :=
  cost_mono price ((full_core sub).mp ok)

end Hstar.EGraph.Horn.Example
