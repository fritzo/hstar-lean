module

import Hstar.Oracle.StreamComparison
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamNames
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Polish

/-! # Countable combinations of signed program comparisons remain Borel -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp

open StreamOrder

/-- Borel dependence on pairs of streams, uniformly after any program.
The arbitrary parameters in the observer may include completed oracles. -/
def Local (Q : Completion → Prop) : Prop :=
  ∀ (a : ℕ × ℕ → Completion) (q : Completion),
    MeasurableSet {u | Q (q •ₐ table a u)}

variable {Q R : Completion → Prop}

theorem compare (f g : Completion) : Local (fun x => f •ₐ x ≤ g •ₐ x) := by
  intro a q
  simpa only [comp_apply] using (comparison_isGδ (a := a) (f ○ q) (g ○ q)).measurableSet

theorem Local.pre (h : Local Q) (f : Completion) : Local (fun x => Q (f •ₐ x)) := by
  intro a q
  simpa only [comp_apply] using h a (f ○ q)

theorem Local.neg (h : Local Q) : Local (fun x => ¬ Q x) :=
  fun a q => (h a q).compl

theorem Local.and (h : Local Q) (k : Local R) : Local (fun x => Q x ∧ R x) :=
  fun a q => (h a q).inter (k a q)

theorem equal (f g : Completion) : Local (fun x => f •ₐ x = g •ₐ x) := by
  simp only [le_antisymm_iff]
  exact (compare f g).and (compare g f)

theorem search {ι : Type} [Countable ι] {C : ι → Completion → Prop}
    (h : ∀ i, Local (C i)) : Local (fun x => ∃ i, C i x) := by
  intro a q
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion fun i => h i a q

theorem check {ι : Type} [Countable ι] {C : ι → Completion → Prop}
    (h : ∀ i, Local (C i)) : Local (fun x => ∀ i, C i x) := by
  intro a q
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun i => h i a q

end Hstar.Observation.Completion.Discovery
