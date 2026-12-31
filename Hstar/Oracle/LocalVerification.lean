module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.WitnessNormal
public import Hstar.Oracle.ReflectionLevels
public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.CanonicalStreams
import Hstar.Oracle.PositiveReflection

/-! # Two-sided verification is exactly Borel dependence on stream observations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp

open StreamOrder MeasureTheory
open Cut.OpenModel (hd tl hd_pair tl_pair push push_at)
variable {D : Completion → Prop}

theorem Positive.analytic (h : Positive D) {α : Type} [TopologicalSpace α]
    [DiscreteTopology α] [PolishSpace α] (a : α → Completion) (q : Completion) :
    AnalyticSet {u | D (q •ₐ table a u)} := by
  obtain ⟨f,g,v⟩ := normal.mp h
  let u := push (q ○ canonical ○ hd) tl
  apply Solvable.analytic (a := a)
  refine ⟨f ○ u, g ○ u, fun s x hx => ?_⟩
  simp only [Set.mem_ofPred_eq,u,comp_apply,push_at,hd_pair,tl_pair,canonical_at hx,v]

/-- Suslin's theorem removes the witnesses if both signs are verified.
This conclusion concerns Borel sets, with no assertion of computability. -/
theorem both : Local D ↔ Positive D ∧ Positive (fun x => ¬ D x) := by
  refine ⟨fun h => ⟨h.positive,h.neg.positive⟩,?_⟩
  rintro ⟨i,j⟩ a q
  exact (i.analytic a q).measurableSet_of_compl (j.analytic a q)

theorem local_iff : Local D ↔
    Reflection.Defines 1 D ∧ Reflection.Defines 1 (fun x => ¬ D x) := by
  rw [both,← universal,← universal]
  simp only [not_not,and_comm]

end Hstar.Observation.Completion.Discovery
