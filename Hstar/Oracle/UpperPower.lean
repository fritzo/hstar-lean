module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.MaskSingleton
import Hstar.Oracle.MaskOrbit
import Hstar.Oracle.OrbitData
import Hstar.Oracle.UpperBoxes

/-! # A test for when order suffices for a power sort
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Upper
open Generation Shallow DataTerms

variable {ι : Type} {f : ι → Completion}

def Realizes (f : ι → Completion) :=
  ∀ s : Set ι, ∃ p, ∀ i, f i ≤ p ↔ i ∈ s

def span (f : ι → Completion) (s : Set ι) := ⨆ i : s, f i

theorem span_le (f : ι → Completion) (s : Set ι) (p : Completion) :
    span f s ≤ p ↔ ∀ i, i ∈ s → f i ≤ p :=
  ⟨fun h i u => (le_iSup (fun j : s => f j) ⟨i,u⟩).trans h,
    fun h => iSup_le fun i => h _ i.property⟩

theorem span_exact (h : Realizes f) (s : Set ι) (i : ι) :
    f i ≤ span f s ↔ i ∈ s := by
  obtain ⟨p,u⟩ := h s
  have k := (span_le f s p).mpr fun j => (u j).mpr
  exact ⟨fun a => (u i).mp (a.trans k), (span_le f s _).mp le_rfl i⟩

/-- Removing one point at a time suffices. -/
theorem realizes_iff :
    Realizes f ↔ ∀ i, ¬ f i ≤ span f {j | j ≠ i} := by
  refine ⟨fun h i a => (span_exact h _ i).mp a rfl,fun h s => ⟨span f s,fun i => ?_⟩⟩
  refine ⟨fun a => ?_,(span_le f s _).mp le_rfl i⟩
  by_contra k
  exact h i (a.trans ((span_le f s _).mpr fun j d =>
    (span_le f {j | j ≠ i} _).mp le_rfl j fun e => k (e ▸ d)))

theorem boxed (h : Isolated (fun x => ∃ i, f i = x)) (u : Function.Injective f) :
    Realizes (fun i => app box (f i)) := by
  intro s
  obtain ⟨p,e⟩ := full_iff.mpr h (fun x => ∃ i ∈ s, f i = x)
  exact ⟨p,fun i => (e _ ⟨i,rfl⟩).trans
    ⟨by rintro ⟨j,hj,k⟩; exact u k ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩⟩

def Sufficient (z s m : Completion) := Realizes fun i => app m (run z s i)

theorem orbit_power {z s k : Completion} (h : OrbitSplit z s k) :
    Sufficient z s box := boxed h.selectable.isolated h.injective

theorem direct_power : Sufficient (value MaskStream.seed) (value MaskStream.next)
    (value Term.identity) := by
  refine fun s => ⟨MaskStream.region s,fun i => ?_⟩
  dsimp only
  rw [MaskStream.orbit_point,show value .identity = embed (Algebra.denote Term.identity) from rfl,
    identity_apply,MaskStream.number_mem]

end Upper

end Hstar.Observation.Completion.Reflection
