module

public import Hstar.Oracle.WitnessKey
public import Hstar.Oracle.WorkComputation
public import Hstar.Oracle.WorkCoverTransfer
import Hstar.Oracle.WorkDirectTransfer
import Hstar.Oracle.WorkDirectRead
import Hstar.Oracle.AnnihilatorReplay
public import Hstar.Oracle.WorkConservation

/-! # The two-variable witness rule is conservative over the compact foundation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Witness
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app

open Signed Flat

theorem compact {s : Bundle} {b : Bool} {a : Direct.Plan} (h : Direct.fragment b a ⊆ s) :
    Supports s :=
  ⟨Direct.basic (Direct.back h),
    (Annihilator.read (Direct.original h) Delta.red.computes).toSteps⟩

theorem eliminates {s : Bundle} (a c : Term)
    (h : ∀ (t : Bundle) (f w : Term), Proves (s ++ t) (.eq (a ▹ f ▹ w) (c ▹ w)) → Proves (s ++ t) (has a c f)) :
    Eliminates s [row a c] := by
  intro r k σ l p d
  obtain rfl := List.mem_singleton.mp k
  cases d with
  | forward =>
    exact h _ (σ 0) (σ 1) (given _ (.head _))
  | reverse i _ u =>
    obtain rfl := List.mem_singleton.mp u
    cases i

theorem conservative (b flip : Bool) (a c : Term) :
    Conservative (Cover.theory b flip) [row a c] := by
  apply iff_local.mpr
  apply eliminates
  intro t f w i
  rw [← Cover.exact] at i ⊢
  exact instance_at (compact (List.Subset.trans (Direct.included b (Direct.small flip))
    (fun _ j => List.mem_append_left _ j))) i

end Hstar.Observation.Completion.Reflection.Work.Witness
