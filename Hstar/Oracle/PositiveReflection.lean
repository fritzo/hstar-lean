module

public import Hstar.Oracle.ReflectionLevels
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.WitnessNormal

/-! # First reflection is exactly the exclusion of positive verification -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "S" => embed (Algebra.denote Term.s)

open Reflection
open Shallow.Basis (concrete hd_pair tl_pair push_at)
variable {D : Completion → Prop}

/-- The existential form needs no codes for formulas. -/
theorem universal :
    Positive (fun x => ¬ D x) ↔ Defines 1 D := by
  rw [normal]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨Horn.curryConsumer •ₐ concrete.push f g, fun x => ?_⟩
    simpa only [not_not,not_exists,holds_one,NoRoot,Horn.curry_at,
      push_at,hd_pair,tl_pair] using not_congr (h x)
  rintro ⟨q,h⟩
  let u := S •ₐ (q ○ concrete.hd) •ₐ concrete.tl
  refine ⟨concrete.hd ○ u,concrete.tl ○ u,fun x => ?_⟩
  simp only [h,holds_one,NoRoot,not_forall,not_not,ne_eq,u,comp_apply,
    subs_apply,hd_pair,tl_pair]

theorem root : Positive D ↔ ∃ e, ∀ x, D x ↔ ¬ NoRoot (e •ₐ x) := by
  have a := universal (D := fun x => ¬ D x)
  simp only [not_not] at a
  rw [a,Defines]
  exact exists_congr fun e => forall_congr' fun x => by
    rw [holds_one,not_iff_comm]
    exact iff_comm

/-- Complements of all positive verifiers can be observed by the same predicate. -/
theorem refutation (Q : Completion → Prop) (h : Positive Q) :
    Defines 1 (fun x => ¬ Q x) := by
  apply universal.mp
  simpa only [not_not] using h

end Hstar.Observation.Completion.Discovery
